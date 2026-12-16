"""
Iterative Verified RTLIL Optimization Workflow (`rtlil-verified-opt`).

Run via Antigravity `run_workflow(ScriptPath=..., Args={...})`.

Given a Verilog RTL design (or pre-ingested RTLIL JSON), this workflow runs a
closed-loop iterative optimization pipeline:

  Phase 0: Baseline ingestion, single-clock/health check, structural inspection,
           and Yosys+ABC (standard + aggressive `share -aggressive`) PPA baseline.
  Phase 1..K (repeat up to `max_iters` until convergence):
    - Parallel multi-angle opportunity scouting (cross-stage algebraic/state,
      resource-sharing/datapath, timing/pipeline/strength reduction) using
      `references/optimization-catalog.md`.
    - Parallel candidate prototyping & empirical gating in isolated `share`
      workspaces (Yosys `check -assert`, `cmos2` PPA vs current best &
      aggressive Yosys, cycle-exact 2-state simulation, Yosys `equiv_induct`).
    - Persistent multi-turn Lean 4 formalization & proof engineer:
      implements executable `pass_k : YosysModule → YosysModule`, materializes
      `mod_step_k := yosys_eval% (...)`, proves `≃_sync` against `mod_step_{k-1}`
      following `references/lean-proof-playbook.md` and `AGENTS.md`, runs
      `lake build`, exports verified JSON, checks `#print axioms`, and re-verifies
      PPA + `sim` + `equiv` on the Lean-exported netlist (with repair loop).
  Final Phase: Composes `optimizeTop := pass_K ∘ ... ∘ pass_1` via
           `syncEquiv_trans`, optionally closes `TimedJson` STA certification,
           exports final `<top>_opt.{json,v}`, and returns the full report.

Required `args` keys:
  - top (str): Top-level Verilog module name.
  - work_dir (str): Output directory for JSON/Verilog artifacts.
  - lean_module (str): Lean module name (e.g. "Graphiti.Projects.RTLIL.MyOpt").
  - verilog_files (list[str]) OR base_json (str): Input RTL.

Optional `args` keys:
  - include_dirs (list[str]): Extra `-I` include directories for Yosys.
  - goal (str): "balanced" (default) | "area" | "delay" | "ff".
  - max_iters (int): Max outer optimization iterations (default 3).
  - max_candidates_per_iter (int): Candidates empirically gated per iter (default 3).
  - max_proof_repairs (int): Max Lean proof repair turns per candidate (default 3).
  - with_sta (bool): Close `TimedJson` STA certificate on final netlist (default True).
  - equiv_seq (int): Induction depth for Yosys `equiv_induct -seq` (default 8).
  - sim_cycles (int): Cycle count for `rtlil_bench.py sim` (default 1000).
  - reset_port (str | None): Optional reset port name for simulation (e.g. "rst_n").
  - reset_active (int): Active logic level of reset_port (default 0).
  - reset_cycles (int): Initial cycles to hold reset in sim (default 3).
  - equiv_precondition (str): Optional input domain precondition (default "" = unconditional).
  - model (str | None): Optional model override for subagents (default None = inherit).
"""

import json
import os
from pathlib import Path

# ---------------------------------------------------------------------------
# Paths & Configuration
# ---------------------------------------------------------------------------

def _locate_repo_roots():
    ws_paths = [Path(w).resolve() for w in WORKSPACES]
    repo_root = ws_paths[0]
    for p in ws_paths:
        for cand in [p, *p.parents]:
            if (cand / "lakefile.toml").is_file() or (cand / "lakefile.lean").is_file():
                repo_root = cand
                break
    skill_dir = repo_root / ".agents" / "skills" / "rtlil-verified-opt"
    return repo_root, repo_root, skill_dir


REPO_ROOT, GRAPHITI_ROOT, SKILL_DIR = _locate_repo_roots()
BENCH_SCRIPT = str(SKILL_DIR / "scripts" / "rtlil_bench.py")
OPT_CATALOG = str(SKILL_DIR / "references" / "optimization-catalog.md")
PROOF_PLAYBOOK = str(SKILL_DIR / "references" / "lean-proof-playbook.md")
AGENTS_RULES = str(REPO_ROOT / "AGENTS.md")

TOP = args["top"]
WORK_DIR = str(Path(args["work_dir"]).resolve())
LEAN_MODULE = args["lean_module"]
LEAN_FILE = str(GRAPHITI_ROOT / (LEAN_MODULE.replace(".", "/") + ".lean"))
VERILOG_FILES = [str(Path(p).resolve()) for p in args.get("verilog_files", [])]
BASE_JSON_ARG = str(Path(args["base_json"]).resolve()) if args.get("base_json") else None
INCLUDE_DIRS = [str(Path(p).resolve()) for p in args.get("include_dirs", [])]
GOAL = args.get("goal", "balanced")
MAX_ITERS = int(args.get("max_iters", 3))
MAX_CANDS = int(args.get("max_candidates_per_iter", 3))
MAX_REPAIRS = int(args.get("max_proof_repairs", 3))
WITH_STA = bool(args.get("with_sta", True))
EQUIV_SEQ = int(args.get("equiv_seq", 8))
SIM_CYCLES = int(args.get("sim_cycles", 1000))
RESET_PORT = args.get("reset_port")
RESET_ACTIVE = int(args.get("reset_active", 0))
RESET_CYCLES = int(args.get("reset_cycles", 3))
EQUIV_PRECOND = args.get("equiv_precondition", "")
MODEL = args.get("model")

if not VERILOG_FILES and not BASE_JSON_ARG:
    raise ValueError("Provide either `verilog_files` or `base_json` in workflow args.")

# ---------------------------------------------------------------------------
# JSON Schemas for Structured Agent Outputs
# ---------------------------------------------------------------------------

PPA_SCHEMA = {
    "type": "object",
    "properties": {
        "ffs": {"type": "integer"},
        "comb_gates": {"type": "integer"},
        "total_cells": {"type": "integer"},
        "ltp": {"type": "integer"},
    },
    "required": ["ffs", "comb_gates", "total_cells", "ltp"],
}

BASELINE_SCHEMA = {
    "type": "object",
    "properties": {
        "base_json": {"type": "string"},
        "single_clock_domain": {"type": "boolean"},
        "unknown_cell_types": {"type": "array", "items": {"type": "string"}},
        "has_xz": {"type": "boolean"},
        "num_cells": {"type": "integer"},
        "next_free_bit_id": {"type": "integer"},
        "ppa_std": PPA_SCHEMA,
        "ppa_agg": PPA_SCHEMA,
        "inspect_json_path": {"type": "string"},
        "summary": {"type": "string"},
    },
    "required": [
        "base_json",
        "single_clock_domain",
        "unknown_cell_types",
        "has_xz",
        "num_cells",
        "next_free_bit_id",
        "ppa_std",
        "ppa_agg",
        "inspect_json_path",
        "summary",
    ],
}

SCOUT_SCHEMA = {
    "type": "object",
    "properties": {
        "angle": {"type": "string"},
        "candidates": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "id": {"type": "string"},
                    "title": {"type": "string"},
                    "category": {"type": "string"},
                    "target_cells": {"type": "array", "items": {"type": "integer"}},
                    "rationale": {"type": "string"},
                    "transform_plan": {"type": "string"},
                    "proof_strategy": {"type": "string"},
                    "expected_impact": {"type": "string"},
                    "priority": {"type": "integer"},
                },
                "required": [
                    "id",
                    "title",
                    "category",
                    "target_cells",
                    "rationale",
                    "transform_plan",
                    "proof_strategy",
                    "expected_impact",
                    "priority",
                ],
            },
        },
    },
    "required": ["angle", "candidates"],
}

GATE_SCHEMA = {
    "type": "object",
    "properties": {
        "candidate_id": {"type": "string"},
        "title": {"type": "string"},
        "passed_check": {"type": "boolean"},
        "passed_sim": {"type": "boolean"},
        "equiv_status": {
            "type": "string",
            "enum": ["PROVEN", "INCONCLUSIVE", "ERROR", "SKIPPED"],
        },
        "ppa_std": PPA_SCHEMA,
        "transform_py": {"type": "string"},
        "notes": {"type": "string"},
    },
    "required": [
        "candidate_id",
        "title",
        "passed_check",
        "passed_sim",
        "equiv_status",
        "ppa_std",
        "transform_py",
        "notes",
    ],
}

PROOF_SCHEMA = {
    "type": "object",
    "properties": {
        "success": {"type": "boolean"},
        "pass_fn_name": {"type": "string"},
        "step_mod_name": {"type": "string"},
        "equiv_thm_name": {"type": "string"},
        "exported_json": {"type": "string"},
        "ppa_std": PPA_SCHEMA,
        "sim_passed": {"type": "boolean"},
        "equiv_status": {"type": "string"},
        "axioms_clean": {"type": "boolean"},
        "zero_sorry_exact_bvdecide": {"type": "boolean"},
        "error_summary": {"type": "string"},
    },
    "required": [
        "success",
        "pass_fn_name",
        "step_mod_name",
        "equiv_thm_name",
        "exported_json",
        "ppa_std",
        "sim_passed",
        "equiv_status",
        "axioms_clean",
        "zero_sorry_exact_bvdecide",
        "error_summary",
    ],
}

FINAL_SCHEMA = {
    "type": "object",
    "properties": {
        "success": {"type": "boolean"},
        "lean_file": {"type": "string"},
        "opt_json": {"type": "string"},
        "opt_verilog": {"type": "string"},
        "final_ppa_std": PPA_SCHEMA,
        "final_equiv_status": {"type": "string"},
        "final_sim_passed": {"type": "boolean"},
        "sta_closed": {"type": "boolean"},
        "axioms_clean": {"type": "boolean"},
        "summary": {"type": "string"},
    },
    "required": [
        "success",
        "lean_file",
        "opt_json",
        "opt_verilog",
        "final_ppa_std",
        "final_equiv_status",
        "final_sim_passed",
        "sta_closed",
        "axioms_clean",
        "summary",
    ],
}

# ---------------------------------------------------------------------------
# Deterministic Scoring & Helper Formatting
# ---------------------------------------------------------------------------

def _sim_flags():
    flags = f"--cycles {SIM_CYCLES}"
    if RESET_PORT:
        flags += f" --reset-port {RESET_PORT} --reset-active {RESET_ACTIVE} --reset-cycles {RESET_CYCLES}"
    return flags


def _include_flags():
    return " ".join(f"-I {d}" for d in INCLUDE_DIRS)


def score_candidate(prev_ppa: dict, cand: dict, goal: str) -> tuple[bool, float, str]:
    """Deterministic empirical PPA & soundness acceptance gate."""
    if not cand.get("passed_check"):
        return False, -1e9, "failed Yosys check -assert"
    if not cand.get("passed_sim"):
        return False, -1e9, "failed cycle-exact RTLIL simulation"
    if cand.get("equiv_status") == "ERROR":
        return False, -1e9, "Yosys equiv reported ERROR"

    p = cand["ppa_std"]
    d_ff = prev_ppa["ffs"] - p["ffs"]
    d_cells = prev_ppa["total_cells"] - p["total_cells"]
    d_ltp = prev_ppa["ltp"] - p["ltp"]

    if goal == "area":
        improved = (d_cells > 0) or (d_cells == 0 and d_ff > 0)
        score = 3.0 * d_ff + 1.0 * d_cells + 5.0 * d_ltp
    elif goal == "delay":
        improved = (d_ltp > 0) or (d_ltp == 0 and (d_cells > 0 or d_ff > 0))
        score = 100.0 * d_ltp + 1.0 * d_cells + 3.0 * d_ff
    elif goal == "ff":
        improved = (d_ltp >= 0) and ((d_ff > 0) or (d_ff == 0 and d_cells > 0))
        score = 50.0 * d_ff + 1.0 * d_cells + 10.0 * d_ltp
    else:  # "balanced"
        no_regress = (d_ltp >= 0) and (d_ff >= 0) and (d_cells >= 0)
        strict_gain = (d_cells > 0) or (d_ff > 0) or (d_ltp > 0)
        delay_tradeoff = (d_ltp > 0) and (p["total_cells"] <= int(prev_ppa["total_cells"] * 1.03))
        improved = (no_regress and strict_gain) or delay_tradeoff
        score = 5.0 * d_ff + 1.0 * d_cells + 25.0 * d_ltp

    summary = (
        f"dFF={-d_ff:+d} ({prev_ppa['ffs']}->{p['ffs']}), "
        f"dCells={-d_cells:+d} ({prev_ppa['total_cells']}->{p['total_cells']}), "
        f"dLTP={-d_ltp:+d} ({prev_ppa['ltp']}->{p['ltp']}), "
        f"equiv={cand.get('equiv_status')}"
    )
    return improved, score, summary


def ppa_beats_aggressive(ppa: dict, baseline_agg: dict, goal: str) -> bool:
    if goal == "delay":
        return ppa["ltp"] < baseline_agg["ltp"] or (
            ppa["ltp"] == baseline_agg["ltp"] and ppa["total_cells"] < baseline_agg["total_cells"]
        )
    if goal == "ff":
        return ppa["ffs"] < baseline_agg["ffs"]
    return (
        ppa["total_cells"] < baseline_agg["total_cells"]
        and ppa["ltp"] <= baseline_agg["ltp"]
        and ppa["ffs"] <= baseline_agg["ffs"]
    ) or (
        ppa["ffs"] < baseline_agg["ffs"]
        and ppa["total_cells"] <= baseline_agg["total_cells"]
        and ppa["ltp"] <= baseline_agg["ltp"]
    )


# ---------------------------------------------------------------------------
# Main Iterative Optimization Pipeline
# ---------------------------------------------------------------------------

async def run_opt_loop():
    log(
        f"Starting rtlil-verified-opt for top='{TOP}', goal='{GOAL}', "
        f"max_iters={MAX_ITERS}, lean_module='{LEAN_MODULE}'"
    )

    # =========================================================================
    # PHASE 0: Baseline Ingestion, Health Check & PPA
    # =========================================================================
    phase("Baseline Ingestion & PPA")

    base_json_target = BASE_JSON_ARG or str(Path(WORK_DIR) / f"{TOP}_base.json")
    inspect_json_path = str(Path(WORK_DIR) / f"{TOP}_base_inspect.json")

    baseline_prompt = f"""
You are the Baseline Ingestion & Benchmarking Engineer for `rtlil-verified-opt`.

Goal: Prepare the clean single-clock RTLIL JSON baseline for module `{TOP}` and
measure its standard and aggressive Yosys+ABC `cmos2` PPA baselines.

Inputs:
- `top`: `{TOP}`
- `work_dir`: `{WORK_DIR}`
- `base_json_target`: `{base_json_target}`
- `verilog_files`: {json.dumps(VERILOG_FILES)}
- `include_dirs`: {json.dumps(INCLUDE_DIRS)}
- Benchmark CLI: `{BENCH_SCRIPT}`

Steps:
1. Ensure `{WORK_DIR}` exists.
2. If `{BASE_JSON_ARG is None}` (starting from Verilog), run:
   `python3 {BENCH_SCRIPT} ingest --top {TOP} --out {base_json_target} {_include_flags()} {' '.join(VERILOG_FILES)} --json`
   Otherwise, reuse `{base_json_target}` directly.
3. Run structural inspection and save JSON output to `{inspect_json_path}`:
   `python3 {BENCH_SCRIPT} inspect --top {TOP} --json {base_json_target} > {inspect_json_path}`
   Also inspect the human-readable output to understand the datapath, wide arithmetic,
   pipeline registers, and mux sharing hints.
4. Measure BOTH standard and aggressive Yosys+ABC `cmos2` PPA baselines:
   `python3 {BENCH_SCRIPT} bench --top {TOP} --aggressive --json {base_json_target}`
5. Return the exact parsed metrics in your structured JSON response.
   If `single_clock_domain` is false or `unknown_cell_types` is non-empty, report them accurately.
"""

    baseline = await agent(
        baseline_prompt,
        schema=BASELINE_SCHEMA,
        role="Baseline Benchmark Engineer",
        model=MODEL,
    )

    log(
        f"Baseline '{TOP}': cells={baseline['num_cells']}, "
        f"single_clock={baseline['single_clock_domain']}, "
        f"unknown={baseline['unknown_cell_types']}, "
        f"std={baseline['ppa_std']}, agg={baseline['ppa_agg']}"
    )

    if not baseline["single_clock_domain"] or baseline["unknown_cell_types"]:
        log("WARNING: Baseline design has unsupported RTLIL features; stopping early.")
        return {
            "status": "blocked_unsupported_rtlil",
            "baseline": baseline,
            "accepted_passes": [],
        }

    current_json = baseline["base_json"]
    current_inspect = baseline["inspect_json_path"]
    current_ppa = baseline["ppa_std"]
    current_step_mod = f"{TOP}_base"
    accepted_passes = []
    tried_history = []

    SCOUT_ANGLES = [
        (
            "cross_stage_algebraic",
            "Cross-stage algebraic & sequential state reduction (e.g., collapsing "
            "redundant wide pipeline registers via carry/MSB-only propagation, "
            "Montgomery/Barrett carry-only reduction, common subexpression hoisting "
            "across pipeline stages, dead/constant bit pruning across registers).",
        ),
        (
            "resource_sharing_datapath",
            "Targeted mux-hoisted resource sharing & datapath fusion (e.g., merging "
            "mutually exclusive adders/subtractors/modular units behind mode/control "
            "muxes WITHOUT lengthening the critical path, eliminating redundant "
            "comparators/subtractors by reusing carry/borrow bits).",
        ),
        (
            "timing_pipeline_strength",
            "Critical-path & arithmetic strength reduction (e.g., CSD/shift-add "
            "constant multiplication, adder-tree balancing, bitwidth/range tightening, "
            "mux-tree restructuring, control/valid-gating simplification).",
        ),
    ]

    # =========================================================================
    # PHASE 1..K: Closed-Loop Iterative Optimization
    # =========================================================================
    for it in range(1, MAX_ITERS + 1):
        phase(f"Iter {it}: Parallel Opportunity Scouting")

        history_json = json.dumps(tried_history, indent=2)
        accepted_json = json.dumps(accepted_passes, indent=2)

        async def run_scout(angle_pair):
            angle_id, angle_desc = angle_pair
            scout_prompt = f"""
You are an RTLIL Hardware Optimization Scout specializing in `{angle_id}`.

Focus area: {angle_desc}

Read:
1. `{OPT_CATALOG}` — concrete RTLIL optimization patterns that beat Yosys+ABC, and anti-patterns to avoid.
2. `{current_inspect}` — structural inspection JSON of the current best netlist `{current_json}` (including `hv.cellAt` indices, ports, wide arithmetic hotspots, mux sharing hints, and all cell connections).
3. Source Verilog files (if available) for domain/algorithmic intent: {json.dumps(VERILOG_FILES)}

Current state (iteration {it} of {MAX_ITERS}):
- Module: `{TOP}`
- Optimization goal: `{GOAL}`
- Current best PPA (standard cmos2): {json.dumps(current_ppa)}
- Baseline aggressive Yosys+ABC PPA to beat: {json.dumps(baseline['ppa_agg'])}
- Equivalence precondition: `{EQUIV_PRECOND or 'UNCONDITIONAL (must hold for ALL bit-patterns at all cycles t >= 0)'}`
- Previously accepted passes: {accepted_json}
- Previously tried/rejected ideas (DO NOT repeat these): {history_json}

Task:
Propose 1 to 3 concrete, high-impact, formally provable RTLIL graph rewrites in your
specialty angle that are expected to improve `{GOAL}` on `{current_json}` and beat
Yosys+ABC (not merely duplicate `opt`/`abc` local gate cleanup).

For every candidate:
- Cite exact cell indices (`hv.cellAt`) and net bit ranges from `{current_inspect}`.
- Specify the exact cell removals, new/modified cells, and bit-wiring changes (`transform_plan`).
- Sketch why the rewrite is cycle-for-cycle equivalent (and how `t = 0` power-on state maps if registers change) (`proof_strategy`).
- Assign integer `priority` (1 = highest impact/confidence, 5 = speculative).
- If no genuine improvement exists in your angle, return an empty `candidates` list.
"""
            return await agent(
                scout_prompt,
                schema=SCOUT_SCHEMA,
                role=f"Scout ({angle_id})",
                model=MODEL,
            )

        scout_results = await parallel(SCOUT_ANGLES, run_scout)

        raw_candidates = []
        seen_titles = set()
        for sr in scout_results:
            for c in sr.get("candidates", []):
                key = c["title"].strip().lower()
                if key not in seen_titles:
                    seen_titles.add(key)
                    c["scout_angle"] = sr["angle"]
                    raw_candidates.append(c)

        raw_candidates.sort(key=lambda c: (c.get("priority", 5), c["id"]))
        selected_candidates = raw_candidates[:MAX_CANDS]

        if not selected_candidates:
            log(f"Iter {it}: Scouts found no further optimization candidates. Converged!")
            break

        log(
            f"Iter {it}: Prototyping {len(selected_candidates)} candidate(s): "
            + ", ".join(f"{c['id']} ({c['title']})" for c in selected_candidates)
        )

        # ---------------------------------------------------------------------
        # Empirical Gate (Parallel in isolated `share` workspaces)
        # ---------------------------------------------------------------------
        phase(f"Iter {it}: Empirical PPA & Equivalence Gate")

        async def run_gate(cand):
            gate_prompt = f"""
You are an RTLIL Prototype & Empirical Gate Engineer working in an isolated workspace.

Candidate to prototype and gate:
{json.dumps(cand, indent=2)}

Current best RTLIL JSON: `{current_json}`
Module top: `{TOP}`
Benchmark CLI: `{BENCH_SCRIPT}`
Equivalence precondition: `{EQUIV_PRECOND or 'UNCONDITIONAL (all bit patterns)'}`

Steps:
1. Write a clean, self-contained Python 3 script (in `/tmp/proto_{cand['id']}.py`) that
   loads `{current_json}`, applies ONLY the exact RTLIL JSON transformation described
   in `transform_plan` (preserving port names/widths/bit IDs and allocating any fresh
   bit IDs strictly above `next_free_bit_id`), and writes `/tmp/proto_{cand['id']}.json`.
2. Run `python3 /tmp/proto_{cand['id']}.py` to generate the candidate JSON.
3. Run Yosys `check -assert` + standard `cmos2` PPA benchmark:
   `python3 {BENCH_SCRIPT} bench --top {TOP} --json /tmp/proto_{cand['id']}.json`
   (If `bench` fails, set `passed_check=false` and explain why in `notes`.)
4. Run cycle-exact 2-state simulation against `{current_json}`:
   `python3 {BENCH_SCRIPT} sim --top {TOP} --gold {current_json} --gate /tmp/proto_{cand['id']}.json {_sim_flags()} --json`
   (Also run a second check with `--seed 1337` if reset/corner cases matter.)
5. Run Yosys sequential equivalence checking:
   `python3 {BENCH_SCRIPT} equiv --top {TOP} --gold {current_json} --gate /tmp/proto_{cand['id']}.json --seq {EQUIV_SEQ} --json`
   Note: `INCONCLUSIVE` is acceptable for deep arithmetic/carry rewrites that Yosys SAT
   cannot close (Lean will prove them!), as long as `sim` passes 100%.
6. Return the exact parsed results AND the full source code of your Python transform
   script in `transform_py` so the Lean Prover can mirror the exact cell/wire rewrite.
"""
            return await agent(
                gate_prompt,
                schema=GATE_SCHEMA,
                role=f"Gate ({cand['id']})",
                workspace="share",
                model=MODEL,
            )

        gate_results = await parallel(selected_candidates, run_gate)

        passing = []
        for cand, gr in zip(selected_candidates, gate_results):
            improved, score, summary = score_candidate(current_ppa, gr, GOAL)
            log(f"Iter {it} Gate [{cand['id']}] {cand['title']}: improved={improved} | {summary}")
            if improved:
                passing.append((score, cand, gr, summary))
            else:
                tried_history.append({
                    "iter": it,
                    "id": cand["id"],
                    "title": cand["title"],
                    "status": "rejected_empirical_gate",
                    "reason": summary,
                })

        if not passing:
            log(f"Iter {it}: No candidate improved goal '{GOAL}' past empirical gate. Converged!")
            break

        passing.sort(key=lambda x: x[0], reverse=True)

        # ---------------------------------------------------------------------
        # Lean 4 Formalization & Proof (with persistent repair loop)
        # ---------------------------------------------------------------------
        phase(f"Iter {it}: Lean 4 Formalization & Proof")

        iter_succeeded = False
        for _, cand, gr, gate_summary in passing:
            pass_fn = f"pass_{len(accepted_passes) + 1}"
            step_idx = len(accepted_passes) + 1
            step_mod_name = f"{TOP}_step_{step_idx}"
            equiv_thm_name = f"{TOP}_step_{step_idx}_syncEquiv"
            step_json_out = str(Path(WORK_DIR) / f"{TOP}_step_{step_idx}.json")

            prover_standing = f"""
You are the Graphiti Lean 4 RTLIL Formalization & Proof Engineer.

CRITICAL REPO RULES — READ FIRST AND OBEY STRICTLY:
1. Read `{AGENTS_RULES}`:
   - NEVER remove or modify `#print axioms` statements, and ALWAYS ensure they pass.
   - Use `grind` and `simp` as much as possible.
   - Stay away from more manual tactics like `exact` (zero `exact` occurrences!).
   - Zero `sorry`, zero `axiom`, zero `bv_decide`.
   - Every `#print axioms` MUST report strictly `[propext, Classical.choice, Quot.sound]`
     (or subset thereof — NEVER `Lean.ofReduceBool` or `Lean.trustCompiler`).
2. Read `{PROOF_PLAYBOOK}` COMPLETELY before writing any Lean code! Follow all
   performance rules: `hv.cellAt i`, Boolean-mask partitioning (`filterMask` /
   `cell_mem_mask_partition`), structural validity constructors (`valid_bin_eq` /
   `valid_mux_eq` / `valid_dff_eq`), opaque `∃ e : NetEnv` witness abstraction,
   separate Dir 1 / Dir 2 private theorems, and `yosys_eval%` materialization.

Workspace & Build Info:
- Graphiti Lean root: `{GRAPHITI_ROOT}`
- Target Lean file: `{LEAN_FILE}` (module `{LEAN_MODULE}`)
- Benchmark CLI: `{BENCH_SCRIPT}`
- Note: run `lake build {LEAN_MODULE}` inside `{GRAPHITI_ROOT}` (use `BypassSandbox: true`
  for `lake` if `lake` is not in sandbox PATH, keeping all other steps sandboxed).
"""

            prover = agent(
                prover_standing,
                role=f"Lean Prover (iter {it}: {cand['id']})",
                workspace="inherit",
                model=MODEL,
            )

            first_turn = f"""
Implement and formally prove optimization step {step_idx} in `{LEAN_FILE}`.

Previous verified state:
- Previous step module def: `{current_step_mod}` (backed by `{current_json}`)
- Base JSON: `{baseline['base_json']}`
- Accepted passes so far: {json.dumps(accepted_passes, indent=2)}

Winning empirically-gated candidate:
- Title: {cand['title']}
- Gate summary: {gate_summary}
- Transform plan: {cand['transform_plan']}
- Proof strategy: {cand['proof_strategy']}
- Equivalence precondition: `{EQUIV_PRECOND or 'UNCONDITIONAL (prove m_prev.toStreamModule ≃_sync m_next.toStreamModule)'}`
- Prototype Python script that achieved the gated metrics:
```python
{gr['transform_py']}
```

Requirements for this step:
1. If `{LEAN_FILE}` does not yet exist, create it importing `Graphiti.Projects.RTLIL.JsonSemantics`,
   `Graphiti.Projects.RTLIL.JsonExport`, and `Graphiti.Projects.RTLIL.TimedJson` (if needed),
   loading `def {TOP}_base : YosysModule := yosys_json_file% "..." "{TOP}"` using the path
   relative to `{GRAPHITI_ROOT}` (and `#guard {TOP}_base.isSingleClockDomain == true`,
   `#guard {TOP}_base.hasNoUnknownCells == true`).
2. Implement the executable RTLIL pass `def {pass_fn} (m : YosysModule) : YosysModule`
   mirroring the gated prototype cleanly in Lean.
3. Materialize the optimized module via:
   `def {step_mod_name} : YosysModule := yosys_eval% ({pass_fn} {current_step_mod})`
   `theorem {step_mod_name}_eq : {step_mod_name} = {pass_fn} {current_step_mod} := by rfl`
   and verify JSON round-trip:
   `#guard parseYosysModule {step_mod_name}.toJsonString "{TOP}" == .ok {step_mod_name}`
4. Prove the equivalence theorem `{equiv_thm_name}` between `{current_step_mod}.toStreamModule`
   and `{step_mod_name}.toStreamModule` (split into Dir 1 `⊑_sync` and Dir 2 `⊑_sync`
   private theorems for fast parallel elaboration), plus `#print axioms {equiv_thm_name}`.
5. Run `lake build {LEAN_MODULE}` and verify 0 errors, 0 warnings, 0 `sorry`/`exact`/`bv_decide`,
   and strictly standard axioms on `{equiv_thm_name}`.
6. Export `{step_mod_name}.toJsonString` from Lean (e.g., via `lake env lean` on a tiny
   scratch script or temporary `#eval IO.FS.writeFile`) to `{step_json_out}`, then run:
   - `python3 {BENCH_SCRIPT} bench --top {TOP} --json {step_json_out}`
   - `python3 {BENCH_SCRIPT} sim --top {TOP} --gold {current_json} --gate {step_json_out} {_sim_flags()} --json`
   - `python3 {BENCH_SCRIPT} equiv --top {TOP} --gold {current_json} --gate {step_json_out} --seq {EQUIV_SEQ} --json`
   Confirm the Lean-exported netlist matches the gated PPA improvement!
"""

            proof_res = await prover(first_turn, schema=PROOF_SCHEMA)

            repair_round = 0
            while (
                not (
                    proof_res["success"]
                    and proof_res["axioms_clean"]
                    and proof_res["zero_sorry_exact_bvdecide"]
                    and proof_res["sim_passed"]
                )
                and repair_round < MAX_REPAIRS
            ):
                repair_round += 1
                log(
                    f"Iter {it} [{cand['id']}]: Proof/verification incomplete "
                    f"(repair {repair_round}/{MAX_REPAIRS}): {proof_res['error_summary']}"
                )
                repair_turn = f"""
Repair attempt {repair_round}/{MAX_REPAIRS} for `{equiv_thm_name}` in `{LEAN_FILE}`.

Current failure summary:
{proof_res['error_summary']}

Diagnose the root cause using `{PROOF_PLAYBOOK}`:
- If heartbeat/timeout: isolate the offending `have` with `set_option maxHeartbeats 200000 in`,
  replace `hv.cell` with `hv.cellAt i`, replace `change evalBitsW ... = ... + ...` with
  structural `valid_bin_eq`/`valid_mux_eq`/`valid_dff_eq`, or abstract `e : NetEnv` via `∃ e'`.
- If `exact` or `bv_decide` slipped in, replace with `simp` / `grind` / `omega` / `rfl`.
- If `Lean.ofReduceBool` / `Lean.trustCompiler` appeared in `#print axioms`, replace
  `native_decide` with `decide` (on O(N) mask lemmas) or `rfl`.
- If the Lean-exported JSON differs from the gated PPA, fix `{pass_fn}` so bit wiring
  matches `transform_py` exactly, rebuild, re-export `{step_json_out}`, and re-run
  `bench`, `sim`, and `equiv`.
"""
                proof_res = await prover(repair_turn, schema=PROOF_SCHEMA)

            if (
                proof_res["success"]
                and proof_res["axioms_clean"]
                and proof_res["zero_sorry_exact_bvdecide"]
                and proof_res["sim_passed"]
            ):
                # Re-score the actual Lean-exported netlist PPA!
                lean_improved, _, lean_summary = score_candidate(
                    current_ppa,
                    {
                        "passed_check": True,
                        "passed_sim": proof_res["sim_passed"],
                        "equiv_status": proof_res["equiv_status"],
                        "ppa_std": proof_res["ppa_std"],
                    },
                    GOAL,
                )
                if lean_improved:
                    log(f"Iter {it} ACCEPTED [{cand['id']}] ({equiv_thm_name}): {lean_summary}")
                    accepted_passes.append({
                        "iter": it,
                        "candidate_id": cand["id"],
                        "title": cand["title"],
                        "pass_fn": proof_res["pass_fn_name"],
                        "step_mod": proof_res["step_mod_name"],
                        "equiv_thm": proof_res["equiv_thm_name"],
                        "exported_json": proof_res["exported_json"],
                        "ppa_before": current_ppa,
                        "ppa_after": proof_res["ppa_std"],
                        "delta_summary": lean_summary,
                    })
                    tried_history.append({
                        "iter": it,
                        "id": cand["id"],
                        "title": cand["title"],
                        "status": "accepted_proven",
                        "summary": lean_summary,
                    })
                    current_json = proof_res["exported_json"]
                    current_ppa = proof_res["ppa_std"]
                    current_step_mod = proof_res["step_mod_name"]

                    # Refresh structural inspection JSON for the next iteration
                    current_inspect = str(Path(WORK_DIR) / f"{TOP}_step_{step_idx}_inspect.json")
                    await prover(
                        f"Run `python3 {BENCH_SCRIPT} inspect --top {TOP} --json {current_json} > {current_inspect}` "
                        f"so the next iteration has fresh `hv.cellAt` indices.",
                        schema={"type": "object", "properties": {"done": {"type": "boolean"}}, "required": ["done"]},
                    )
                    del prover
                    iter_succeeded = True
                    break
                else:
                    log(
                        f"Iter {it} [{cand['id']}]: Lean proof succeeded but Lean-exported PPA "
                        f"did not improve ({lean_summary}); reverting step."
                    )

            # Revert failed candidate changes in `{LEAN_FILE}` before trying next candidate
            await prover(
                f"Candidate `{cand['id']}` did not complete cleanly. Revert ONLY the uncommitted "
                f"additions for step {step_idx} in `{LEAN_FILE}` so `{LEAN_FILE}` still builds "
                f"cleanly at `{current_step_mod}`, and delete `{step_json_out}` if created.",
                schema={"type": "object", "properties": {"reverted": {"type": "boolean"}}, "required": ["reverted"]},
            )
            del prover
            tried_history.append({
                "iter": it,
                "id": cand["id"],
                "title": cand["title"],
                "status": "failed_lean_proof",
                "reason": proof_res["error_summary"],
            })

        if not iter_succeeded:
            log(f"Iter {it}: No passing candidate closed Lean verification. Stopping loop.")
            break

    # =========================================================================
    # FINAL PHASE: Composition (`syncEquiv_trans`), Optional STA & Export
    # =========================================================================
    phase("Final Composition, STA & Export")

    if not accepted_passes:
        log("No passes were accepted; baseline remains optimal.")
        return {
            "status": "no_improvement_found",
            "top": TOP,
            "baseline": baseline,
            "accepted_passes": [],
            "tried_history": tried_history,
        }

    final_opt_json = str(Path(WORK_DIR) / f"{TOP}_opt.json")
    final_opt_v = str(Path(WORK_DIR) / f"{TOP}_opt.v")

    final_prompt = f"""
You are the Final Composition, STA & Release Engineer for `rtlil-verified-opt`.

Accepted proven passes for `{TOP}` in `{LEAN_FILE}`:
{json.dumps(accepted_passes, indent=2)}

Baseline:
- `{TOP}_base` JSON: `{baseline['base_json']}`
- Baseline standard cmos2 PPA: {json.dumps(baseline['ppa_std'])}
- Baseline aggressive share+cmos2 PPA: {json.dumps(baseline['ppa_agg'])}
- Target final JSON: `{final_opt_json}`
- Target final Verilog: `{final_opt_v}`
- Close `TimedJson` STA certificate: `{WITH_STA}`
- Read `{PROOF_PLAYBOOK}` and `{AGENTS_RULES}` (strictly zero `sorry`/`exact`/`bv_decide`,
  strictly standard `#print axioms`).

Steps:
1. In `{LEAN_FILE}`, define the composed pass:
   `def optimize_{TOP} (m : YosysModule) : YosysModule := ...` (chaining all accepted `pass_k` in order)
   and the final materialized module:
   `def {TOP}_opt : YosysModule := {current_step_mod}` (or `yosys_eval% (optimize_{TOP} {TOP}_base)` with `rfl` proof).
2. Prove the end-to-end equivalence theorem:
   `theorem {TOP}_opt_syncEquiv : {TOP}_base.toStreamModule ≃_sync {TOP}_opt.toStreamModule`
   by chaining the per-step theorems with `syncEquiv_trans` (or `syncRefines_trans` if precondition-gated),
   and include `#print axioms {TOP}_opt_syncEquiv`.
3. If `{WITH_STA}` is True:
   - Add `def {TOP}_opt_staCert := sta_cert_eval% (computeSTA {TOP}_opt ...)` (using unit-delay or
     configured cell delays and an explicit clock period strictly above max combinational depth).
   - Prove `checkSTA` via `checkSTA_of_fastCheckSTA` and close the Layer-2 -> Layer-1 bridge
     `toPrefixTimedModule_refines_layer1PrefixSpec` on `{TOP}_opt`, with `#print axioms`.
4. Run `lake build {LEAN_MODULE}` and verify 0 errors, 0 warnings, zero `sorry`/`exact`/`bv_decide`,
   and strictly `[propext, Classical.choice, Quot.sound]` on ALL `#print axioms`.
5. Export `{TOP}_opt.toJsonString` to `{final_opt_json}` and run:
   - `python3 {BENCH_SCRIPT} bench --top {TOP} --write-verilog {final_opt_v} --json {final_opt_json}`
   - `python3 {BENCH_SCRIPT} sim --top {TOP} --gold {baseline['base_json']} --gate {final_opt_json} {_sim_flags()} --json`
   - `python3 {BENCH_SCRIPT} equiv --top {TOP} --gold {baseline['base_json']} --gate {final_opt_json} --seq {EQUIV_SEQ} --json`
6. Clean up any temporary scratch export scripts (keep `{final_opt_json}` and `{final_opt_v}`).
7. Return the final structured summary.
"""

    final_res = await agent(
        final_prompt,
        schema=FINAL_SCHEMA,
        role="Final Composition & STA Engineer",
        workspace="inherit",
        model=MODEL,
    )

    beats_agg = ppa_beats_aggressive(final_res["final_ppa_std"], baseline["ppa_agg"], GOAL)
    log(
        f"COMPLETE '{TOP}': base_std={baseline['ppa_std']} | base_agg={baseline['ppa_agg']} | "
        f"verified_opt={final_res['final_ppa_std']} | beats_aggressive_yosys={beats_agg}"
    )

    return {
        "status": "success" if final_res["success"] else "partial",
        "top": TOP,
        "goal": GOAL,
        "baseline_std_ppa": baseline["ppa_std"],
        "baseline_agg_ppa": baseline["ppa_agg"],
        "final_verified_ppa": final_res["final_ppa_std"],
        "beats_aggressive_yosys": beats_agg,
        "accepted_passes": accepted_passes,
        "tried_history": tried_history,
        "artifacts": {
            "lean_file": final_res["lean_file"],
            "base_json": baseline["base_json"],
            "opt_json": final_res["opt_json"],
            "opt_verilog": final_res["opt_verilog"],
        },
        "verification": {
            "axioms_clean": final_res["axioms_clean"],
            "sta_closed": final_res["sta_closed"],
            "yosys_equiv": final_res["final_equiv_status"],
            "rtlil_sim_passed": final_res["final_sim_passed"],
        },
        "summary": final_res["summary"],
    }


await run_opt_loop()
