#!/usr/bin/env python3
"""
EPFL Combinational Benchmark Suite — Harness-Agnostic Verified Logic Synthesis Evaluator.

Works across `agy`, `claude`, `codex`, `opencode`, and custom CLI harnesses.

Subcommands:
  - list      : Print supported EPFL benchmarks and detected agent harnesses.
  - fetch     : Sparse-checkout missing EPFL `.v` benchmarks from `lsils/benchmarks`.
  - baseline  : Ingest EPFL `.v` -> RTLIL JSON and measure Yosys+ABC standard &
                aggressive (`resyn2 + dch + if -K 6 + mfs2 + lutpack`, `resyn2 + aig`,
                `cmos2`) baselines across LUT-6, AIG, and CMOS2.
  - run       : Dispatch selected EPFL benchmarks to any chosen agent harness
                (`agy`, `claude`, `codex`, `opencode`, `custom`) using self-contained
                harness-agnostic prompts, then grade Lean 4 proofs + exported RTLIL PPA.
  - score     : Independently grade existing Lean modules and exported `_opt.json`
                netlists against Yosys+ABC standard & aggressive baselines (zero LLM calls).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
SKILL_DIR = SCRIPT_DIR.parent
BENCH_SCRIPT = SCRIPT_DIR / "rtlil_bench.py"

sys.path.insert(0, str(SCRIPT_DIR))
import harness_adapters  # noqa: E402
import rtlil_bench  # noqa: E402

# Official EPFL Combinational Benchmark Suite metadata (lsils/benchmarks) + 2026 Leaderboard WRs
EPFL_BENCHMARKS: dict[str, dict[str, Any]] = {
    # Random / Control (10)
    "ctrl":       {"category": "random_control", "top": "top",      "inputs": 7,    "outputs": 26,   "ref_lut6": 29,    "ref_levels": 2,    "wr_size": (25, 2),       "wr_depth": (25, 2),       "bundled": True},
    "int2float":  {"category": "random_control", "top": "top",      "inputs": 11,   "outputs": 7,    "ref_lut6": 49,    "ref_levels": 3,    "wr_size": (17, 4),       "wr_depth": (23, 2),       "bundled": True},
    "router":     {"category": "random_control", "top": "top",      "inputs": 60,   "outputs": 30,   "ref_lut6": 89,    "ref_levels": 7,    "wr_size": (18, 8),       "wr_depth": (25, 3),       "bundled": True},
    "dec":        {"category": "random_control", "top": "dec",      "inputs": 8,    "outputs": 256,  "ref_lut6": 287,   "ref_levels": 2,    "wr_size": (264, 2),      "wr_depth": (264, 2),      "bundled": True},
    "cavlc":      {"category": "random_control", "top": "top",      "inputs": 10,   "outputs": 11,   "ref_lut6": 122,   "ref_levels": 4,    "wr_size": (46, 6),       "wr_depth": (54, 3),       "bundled": True},
    "priority":   {"category": "random_control", "top": "top",      "inputs": 128,  "outputs": 8,    "ref_lut6": 210,   "ref_levels": 31,   "wr_size": (86, 40),      "wr_depth": (119, 4),      "bundled": True},
    "i2c":        {"category": "random_control", "top": "i2c",      "inputs": 147,  "outputs": 142,  "ref_lut6": 365,   "ref_levels": 4,    "wr_size": (173, 8),      "wr_depth": (192, 3),      "bundled": True},
    "arbiter":    {"category": "random_control", "top": "top",      "inputs": 256,  "outputs": 129,  "ref_lut6": 2722,  "ref_levels": 18,   "wr_size": (259, 93),     "wr_depth": (369, 5),      "bundled": False},
    "voter":      {"category": "random_control", "top": "top",      "inputs": 1001, "outputs": 1,    "ref_lut6": 2691,  "ref_levels": 16,   "wr_size": (1145, 33),    "wr_depth": (1325, 11),    "bundled": False},
    "mem_ctrl":   {"category": "random_control", "top": "mem_ctrl", "inputs": 1204, "outputs": 1231, "ref_lut6": 12096, "ref_levels": 25,   "wr_size": (1669, 27),    "wr_depth": (1716, 5),     "bundled": False},
    # Arithmetic (10)
    "adder":      {"category": "arithmetic",     "top": "top",      "inputs": 256,  "outputs": 129,  "ref_lut6": 254,   "ref_levels": 51,   "wr_size": (129, 126),    "wr_depth": (339, 5),      "bundled": True},
    "bar":        {"category": "arithmetic",     "top": "top",      "inputs": 135,  "outputs": 128,  "ref_lut6": 512,   "ref_levels": 4,    "wr_size": (512, 4),      "wr_depth": (512, 4),      "bundled": True},
    "max":        {"category": "arithmetic",     "top": "top",      "inputs": 512,  "outputs": 130,  "ref_lut6": 842,   "ref_levels": 56,   "wr_size": (511, 134),    "wr_depth": (1006, 6),     "bundled": True},
    "sin":        {"category": "arithmetic",     "top": "top",      "inputs": 24,   "outputs": 25,   "ref_lut6": 1458,  "ref_levels": 42,   "wr_size": (994, 115),    "wr_depth": (666529, 10),  "bundled": False},
    "square":     {"category": "arithmetic",     "top": "top",      "inputs": 64,   "outputs": 128,  "ref_lut6": 3985,  "ref_levels": 50,   "wr_size": (2894, 192),   "wr_depth": (3690, 10),    "bundled": False},
    "sqrt":       {"category": "arithmetic",     "top": "top",      "inputs": 128,  "outputs": 64,   "ref_lut6": 5720,  "ref_levels": 1033, "wr_size": (2958, 1440),  "wr_depth": (45934, 150),  "bundled": False},
    "multiplier": {"category": "arithmetic",     "top": "top",      "inputs": 128,  "outputs": 128,  "ref_lut6": 5913,  "ref_levels": 53,   "wr_size": (4282, 229),   "wr_depth": (6381, 25),    "bundled": False},
    "log2":       {"category": "arithmetic",     "top": "top",      "inputs": 32,   "outputs": 32,   "ref_lut6": 8008,  "ref_levels": 77,   "wr_size": (5986, 300),   "wr_depth": (9391, 51),    "bundled": False},
    "div":        {"category": "arithmetic",     "top": "top",      "inputs": 128,  "outputs": 128,  "ref_lut6": 9311,  "ref_levels": 867,  "wr_size": (3082, 1528),  "wr_depth": (30849, 170),  "bundled": False},
    "hyp":        {"category": "arithmetic",     "top": "top",      "inputs": 256,  "outputs": 128,  "ref_lut6": 44635, "ref_levels": 4194, "wr_size": (36451, 4899), "wr_depth": (176274, 458), "bundled": False},
}

OPT_MODES = ("balanced", "size", "depth")


def mode_artifact_names(name: str, mode: str) -> tuple[str, str, str]:
    """Return (opt_json_filename, opt_v_filename, default_lean_module) for a given mode."""
    cap = name.capitalize()
    if mode == "size":
        return f"{name}_size_opt.json", f"{name}_size_opt.v", f"Graphiti.Projects.RTLIL.Epfl{cap}SizeOpt"
    if mode == "depth":
        return f"{name}_depth_opt.json", f"{name}_depth_opt.v", f"Graphiti.Projects.RTLIL.Epfl{cap}DepthOpt"
    return f"{name}_opt.json", f"{name}_opt.v", f"Graphiti.Projects.RTLIL.Epfl{cap}Opt"

DEFAULT_COMPACT_SUITE = [
    "ctrl", "int2float", "router", "dec", "cavlc",
    "priority", "i2c", "adder", "bar", "max",
]


def find_repo_root() -> Path:
    cur = SCRIPT_DIR
    for parent in [cur, *cur.parents]:
        if (parent / "lakefile.toml").exists() or (parent / "lakefile.lean").exists():
            return parent
    return Path.cwd().resolve()


def default_epfl_dir(repo_root: Path) -> Path:
    return repo_root / "Graphiti" / "Projects" / "RTLIL" / "Verilog" / "epfl"


def parse_bench_list(spec: str | None) -> list[str]:
    if not spec or spec == "compact":
        return list(DEFAULT_COMPACT_SUITE)
    if spec == "all":
        return list(EPFL_BENCHMARKS.keys())
    if spec == "random_control":
        return [k for k, v in EPFL_BENCHMARKS.items() if v["category"] == "random_control"]
    if spec == "arithmetic":
        return [k for k, v in EPFL_BENCHMARKS.items() if v["category"] == "arithmetic"]
    names = [s.strip() for s in spec.split(",") if s.strip()]
    for n in names:
        if n not in EPFL_BENCHMARKS:
            raise ValueError(f"Unknown EPFL benchmark '{n}'. Valid: {sorted(EPFL_BENCHMARKS.keys())}")
    return names


def run_bench_cli(argv: list[str]) -> tuple[int, dict[str, Any] | None, str]:
    proc = subprocess.run(
        [sys.executable, str(BENCH_SCRIPT), *argv],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if proc.returncode == 0:
        try:
            return 0, json.loads(proc.stdout), proc.stderr
        except json.JSONDecodeError:
            return 0, None, proc.stdout + proc.stderr
    # Some commands like `equiv` emit valid JSON even on rc != 0
    try:
        return proc.returncode, json.loads(proc.stdout), proc.stderr
    except json.JSONDecodeError:
        return proc.returncode, None, proc.stdout + proc.stderr


def check_lean_module(repo_root: Path, lean_module: str) -> dict[str, Any]:
    lean_file = repo_root / (lean_module.replace(".", "/") + ".lean")
    if not lean_file.exists():
        return {"exists": False, "build_ok": False, "error": f"Missing {lean_file}"}

    src = lean_file.read_text()
    # Strip line/block comments before scanning for forbidden tactics
    no_comments = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    no_comments = re.sub(r"--[^\n]*", "", no_comments)
    forbidden = {
        "sorry": bool(re.search(r"\bsorry\b", no_comments)),
        "exact": bool(re.search(r"\bexact\b", no_comments)),
        "bv_decide": bool(re.search(r"\bbv_decide\b", no_comments)),
        "native_decide": bool(re.search(r"\bnative_decide\b", no_comments)),
        "axiom": bool(re.search(r"^\s*axiom\b", no_comments, flags=re.MULTILINE)),
    }
    has_print_axioms = "#print axioms" in no_comments

    lake_bin = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    if not Path(lake_bin).exists():
        return {
            "exists": True,
            "build_ok": None,
            "forbidden": forbidden,
            "has_print_axioms": has_print_axioms,
            "error": "lake binary not found on PATH",
        }

    proc = subprocess.run(
        [lake_bin, "build", lean_module],
        cwd=str(repo_root),
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    out = proc.stdout
    bad_axioms = any(tok in out for tok in ("Lean.ofReduceBool", "Lean.trustCompiler", "sorryAx"))
    axiom_lines = [ln.strip() for ln in out.splitlines() if "depends on axioms:" in ln]
    return {
        "exists": True,
        "lean_file": str(lean_file),
        "build_ok": proc.returncode == 0,
        "axioms_clean": (proc.returncode == 0) and has_print_axioms and (not bad_axioms),
        "axiom_lines": axiom_lines,
        "forbidden": forbidden,
        "zero_forbidden": not any(forbidden.values()),
        "has_print_axioms": has_print_axioms,
        "tail_output": "\n".join(out.splitlines()[-20:]) if proc.returncode != 0 else "",
    }


# ---------------------------------------------------------------------------
# Subcommand: list
# ---------------------------------------------------------------------------

def cmd_list(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    epfl_dir = Path(args.epfl_dir).resolve() if args.epfl_dir else default_epfl_dir(repo)
    print("=== Detected Agent Harnesses ===")
    for name, path in harness_adapters.detect_harnesses().items():
        status = path if path else "NOT FOUND on PATH"
        print(f"  {name:10s}: {status}")
    print(f"\n=== EPFL Combinational Benchmark Suite ({epfl_dir}) ===")
    print(f"  {'Name':12s} {'Category':15s} {'Top':9s} {'In':>5s} {'Out':>5s} {'RefLUT6':>8s} {'RefLvl':>7s} {'Local .v':>9s}")
    for name, meta in EPFL_BENCHMARKS.items():
        present = "yes" if (epfl_dir / f"{name}.v").exists() else "no"
        print(
            f"  {name:12s} {meta['category']:15s} {meta['top']:9s} "
            f"{meta['inputs']:5d} {meta['outputs']:5d} {meta['ref_lut6']:8d} {meta['ref_levels']:7d} {present:>9s}"
        )
    return 0


# ---------------------------------------------------------------------------
# Subcommand: fetch
# ---------------------------------------------------------------------------

def cmd_fetch(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    epfl_dir = Path(args.epfl_dir).resolve() if args.epfl_dir else default_epfl_dir(repo)
    epfl_dir.mkdir(parents=True, exist_ok=True)
    benches = parse_bench_list(args.benchmarks)
    missing = [b for b in benches if not (epfl_dir / f"{b}.v").exists()]
    if not missing:
        print(f"All requested benchmarks already present in {epfl_dir}.")
        return 0
    print(f"Fetching {len(missing)} benchmark(s) from https://github.com/lsils/benchmarks ...")
    with tempfile.TemporaryDirectory(prefix="epfl_fetch_") as td:
        subprocess.run(
            ["git", "clone", "--depth", "1", "--filter=blob:none", "--sparse",
             "https://github.com/lsils/benchmarks.git", td],
            check=True,
        )
        cats = sorted({EPFL_BENCHMARKS[b]["category"] for b in missing})
        subprocess.run(["git", "-C", td, "sparse-checkout", "set", *cats], check=True)
        for b in missing:
            src = Path(td) / EPFL_BENCHMARKS[b]["category"] / f"{b}.v"
            shutil.copy2(src, epfl_dir / f"{b}.v")
            print(f"  copied {b}.v")
        lic = Path(td) / "LICENSE"
        if lic.exists() and not (epfl_dir / "LICENSE").exists():
            shutil.copy2(lic, epfl_dir / "LICENSE")
    return 0


# ---------------------------------------------------------------------------
# Subcommand: baseline
# ---------------------------------------------------------------------------

def format_baseline_markdown(rows: list[dict[str, Any]]) -> str:
    lines = [
        "| Benchmark | Cat | In/Out | RTLIL Cells | LUT-6 `if -K 6` (Area/Lvl) | LUT-6 Std (Area/Lvl) | LUT-6 Agg `resyn2` (Area/Lvl) | Direct AIG (AND/LTP) | AIG Std (AND/LTP) | AIG Agg `resyn2` (AND/LTP) | CMOS2 Std (Cells/LTP) |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in rows:
        l_dir = r["bench"].get("direct_lut6", {})
        l_std = r["bench"].get("standard_lut6", {})
        l_agg = r["bench"].get("aggressive_lut6", {})
        a_dir = r["bench"].get("direct_aig", {})
        a_std = r["bench"].get("standard_aig", {})
        a_agg = r["bench"].get("aggressive_aig", {})
        c_std = r["bench"].get("standard_cmos2", {})
        lines.append(
            f"| `{r['name']}` | {r['category'][:4]} | {r['inputs']}/{r['outputs']} | {r['rtlil_cells']} "
            f"| {l_dir.get('luts', '-')} / {l_dir.get('ltp', '-')} "
            f"| {l_std.get('luts', '-')} / {l_std.get('ltp', '-')} "
            f"| {l_agg.get('luts', '-')} / {l_agg.get('ltp', '-')} "
            f"| {a_dir.get('and_gates', '-')} / {a_dir.get('ltp', '-')} "
            f"| {a_std.get('and_gates', '-')} / {a_std.get('ltp', '-')} "
            f"| {a_agg.get('and_gates', '-')} / {a_agg.get('ltp', '-')} "
            f"| {c_std.get('total_cells', '-')} / {c_std.get('ltp', '-')} |"
        )
    return "\n".join(lines)


def cmd_baseline(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    epfl_dir = Path(args.epfl_dir).resolve() if args.epfl_dir else default_epfl_dir(repo)
    out_dir = Path(args.out_dir).resolve() if args.out_dir else (epfl_dir / "results")
    out_dir.mkdir(parents=True, exist_ok=True)
    benches = parse_bench_list(args.benchmarks)

    rows = []
    for name in benches:
        meta = EPFL_BENCHMARKS[name]
        v_path = epfl_dir / f"{name}.v"
        if not v_path.exists():
            sys.stderr.write(f"Skipping '{name}': {v_path} not found (run `epfl_eval.py fetch --benchmarks {name}`).\n")
            continue
        base_json = epfl_dir / f"{name}_base.json"
        top = meta["top"]

        rc_i, ing_res, ing_err = run_bench_cli([
            "ingest", "--top", top, "--out", str(base_json), str(v_path), "--json"
        ])
        if rc_i != 0 or ing_res is None:
            sys.stderr.write(f"Ingest failed for {name}: {ing_err}\n")
            continue

        bench_argv = ["bench", "--top", top, "--target", args.target, "--json"]
        if args.aggressive:
            bench_argv.append("--aggressive")
        bench_argv.append(str(base_json))
        rc_b, b_res, b_err = run_bench_cli(bench_argv)
        if rc_b != 0 or b_res is None:
            sys.stderr.write(f"Bench failed for {name}: {b_err}\n")
            continue

        row = {
            "name": name,
            "category": meta["category"],
            "top": top,
            "inputs": meta["inputs"],
            "outputs": meta["outputs"],
            "base_verilog": str(v_path),
            "base_json": str(base_json),
            "rtlil_cells": ing_res["num_cells"],
            "single_clock_domain": ing_res["single_clock_domain"],
            "unknown_cell_types": ing_res["unknown_cell_types"],
            "has_xz": ing_res["has_xz"],
            "bench": b_res,
        }
        rows.append(row)
        l_std = b_res.get("standard_lut6", {})
        l_agg = b_res.get("aggressive_lut6", {})
        c_std = b_res.get("standard_cmos2", {})
        print(
            f"[baseline] {name:10s} cells={ing_res['num_cells']:4d} | "
            f"LUT6 std={l_std.get('luts','-')}/{l_std.get('ltp','-')} "
            f"agg={l_agg.get('luts','-')}/{l_agg.get('ltp','-')} | "
            f"CMOS2={c_std.get('total_cells','-')}/{c_std.get('ltp','-')}",
            flush=True,
        )

    summary = {"benchmarks": rows}
    (out_dir / "baseline.json").write_text(json.dumps(summary, indent=2) + "\n")
    md = format_baseline_markdown(rows)
    (out_dir / "baseline.md").write_text(md + "\n")
    print("\n" + md)
    print(f"\nSaved baseline to {out_dir / 'baseline.json'} and {out_dir / 'baseline.md'}")
    return 0


# ---------------------------------------------------------------------------
# Prompt Builder (100% Harness-Agnostic)
# ---------------------------------------------------------------------------

def build_epfl_task_prompt(
    name: str,
    meta: dict[str, Any],
    repo_root: Path,
    epfl_dir: Path,
    lean_module: str,
    goal: str,
    max_iters: int,
    baseline_row: dict[str, Any] | None,
    mode: str = "balanced",
) -> str:
    top = meta["top"]
    base_v = os.path.relpath(epfl_dir / f"{name}.v", repo_root)
    base_json = os.path.relpath(epfl_dir / f"{name}_base.json", repo_root)
    opt_j_name, opt_v_name, _ = mode_artifact_names(name, mode)
    opt_json = os.path.relpath(epfl_dir / opt_j_name, repo_root)
    opt_v = os.path.relpath(epfl_dir / opt_v_name, repo_root)
    lean_rel = lean_module.replace(".", "/") + ".lean"
    bench_rel = ".agents/skills/rtlil-verified-opt/scripts/rtlil_bench.py"
    skill_rel = ".agents/skills/rtlil-verified-opt/SKILL.md"
    cat_rel = ".agents/skills/rtlil-verified-opt/references/optimization-catalog.md"
    pb_rel = ".agents/skills/rtlil-verified-opt/references/lean-proof-playbook.md"
    wr_s, wr_d = meta["wr_size"], meta["wr_depth"]
    mode_guidance = {
        "balanced": (
            "Mode `balanced`: co-optimize LUT-6 (`if -K 6` and `synth`+ABC), AIG, and CMOS2 "
            "using standard gate-level RTLIL cells (`$and`/`$or`/`$xor`/`$not`/`$mux`)."
        ),
        "size": (
            f"Mode `size` (Official EPFL LUT-6 Size target; 2026 WR = {wr_s[0]} LUT-6 / {wr_s[1]} lvls): "
            "minimize total <=6-input LUT count (tie-break by fewer levels). Native Yosys `$lut` cells "
            "(`CellSpec.lut w mask a y`, `w <= 6`) are first-class and directly measured by `native_lut6` — "
            "exploit output-recoverable carries, 6:3 LUT-6 popcount/adder compressors, and exact K<=6 cone packing!"
        ),
        "depth": (
            f"Mode `depth` (Official EPFL LUT-6 Depth target; 2026 WR = {wr_d[0]} LUT-6 / {wr_d[1]} lvls): "
            "minimize maximum <=6-input LUT logic levels (tie-break by fewer LUT-6s). Native Yosys `$lut` cells "
            "(`w <= 6`) are first-class — exploit radix-6/4 parallel prefix trees, radix-4 Booth/restoring, "
            "6:3 single-level compressors, and Shannon/carry-select balancing!"
        ),
    }[mode]

    baseline_txt = (
        json.dumps(baseline_row["bench"], indent=2)
        if baseline_row
        else "(run `rtlil_bench.py bench --top <top> --target all --aggressive` first)"
    )

    return f"""# Verified Logic Synthesis Task — EPFL Benchmark `{name}` (Mode: `{mode}`)

Follow the **`rtlil-verified-opt`** skill ([{skill_rel}]({skill_rel})), optimization catalog
([{cat_rel}]({cat_rel})), Lean 4 proof playbook ([{pb_rel}]({pb_rel})), and repository rules
(`AGENTS.md`).

## Target Benchmark
- Benchmark: `{name}` (EPFL `{meta['category']}`, {meta['inputs']} inputs, {meta['outputs']} outputs)
- Top module name: `{top}`
- Source Verilog: `{base_v}`
- Baseline RTLIL JSON: `{base_json}`
- Optimization mode: `{mode}` (goal: `{goal}`)
- {mode_guidance}
- Maximum outer optimization iterations: `{max_iters}`

## Current Yosys+ABC Baseline Metrics
```json
{baseline_txt}
```

## Required Deliverables
1. **Iterative Discovery & Empirical Gating:**
   - Inspect `{base_json}` using `python3 {bench_rel} inspect --top {top} {base_json}`.
   - Prototype structural / algorithmic / algebraic RTLIL rewrites (e.g., parallel-prefix
     restructuring for deep chains like adders/comparators/priority encoders, optimal
     pre-decoding, Shannon/BDD/SOP multi-output factoring, cone substitution, CSE/DCE).
   - Gate every candidate BEFORE proving via:
     - `python3 {bench_rel} bench --top {top} --target all /tmp/cand_{name}.json`
     - `python3 {bench_rel} sim --top {top} --gold {base_json} --gate /tmp/cand_{name}.json {'--exhaustive' if meta['inputs'] <= 12 else '--cycles 2000'}`
     - `python3 {bench_rel} equiv --top {top} --gold {base_json} --gate /tmp/cand_{name}.json --seq 0`
2. **Formal Lean 4 Proof (`{lean_rel}` / module `{lean_module}`):**
   - Load `{base_json}` with `yosys_json_file%` (or compose cleanly using `Graphiti.Projects.RTLIL.CombLogicOpt`).
   - Implement executable optimization pass `optimize_{name} : YosysModule -> YosysModule`,
     materialize `{name}_opt := yosys_eval% (...)`, verify `#guard` health + JSON round-trip.
   - Formally prove `{name}_base.toStreamModule ≃_sync {name}_opt.toStreamModule` (unconditional!).
   - Include `#print axioms` on the main equivalence theorem.
   - STRICT `AGENTS.md` compliance: ZERO `sorry`, ZERO `exact`, ZERO `bv_decide`, ZERO `native_decide`;
     use `grind`, `simp`, `omega`, `rfl`, `decide`; axioms MUST be strictly subset of
     `[propext, Classical.choice, Quot.sound]`.
   - Confirm `lake build {lean_module}` exits 0 with 0 warnings from the repository root.
3. **Export & Independent Verification:**
   - Export `{name}_opt.toJsonString` from Lean to `{opt_json}`.
   - Run `python3 {bench_rel} bench --top {top} --target all --write-verilog {opt_v} {opt_json}`
   - Run `python3 {bench_rel} sim` and `python3 {bench_rel} equiv --seq 0` between `{base_json}` and `{opt_json}`.
   - Summarize final LUT-6, AIG, and CMOS2 PPA vs Yosys+ABC standard & aggressive baselines.
"""


# ---------------------------------------------------------------------------
# Scoring / Grading Logic (Zero-LLM Deterministic Verifier)
# ---------------------------------------------------------------------------

def grade_benchmark(
    name: str,
    repo_root: Path,
    epfl_dir: Path,
    lean_module: str | None = None,
    opt_json_override: Path | None = None,
    mode: str = "balanced",
) -> dict[str, Any]:
    meta = EPFL_BENCHMARKS[name]
    top = meta["top"]
    base_json = epfl_dir / f"{name}_base.json"
    opt_j_name, _, _ = mode_artifact_names(name, mode)
    opt_json = opt_json_override or (epfl_dir / opt_j_name)

    if not base_json.exists():
        v_path = epfl_dir / f"{name}.v"
        run_bench_cli(["ingest", "--top", top, "--out", str(base_json), str(v_path), "--json"])

    _, base_bench, _ = run_bench_cli([
        "bench", "--top", top, "--target", "all", "--aggressive", "--json", str(base_json)
    ])

    result: dict[str, Any] = {
        "name": name,
        "category": meta["category"],
        "top": top,
        "inputs": meta["inputs"],
        "outputs": meta["outputs"],
        "base_bench": base_bench,
        "opt_exists": opt_json.exists(),
    }

    if opt_json.exists():
        rc_b, opt_bench, b_err = run_bench_cli([
            "bench", "--top", top, "--target", "all", "--aggressive", "--json", str(opt_json)
        ])
        sim_args = ["sim", "--top", top, "--gold", str(base_json), "--gate", str(opt_json), "--json"]
        if meta["inputs"] <= 12:
            sim_args.append("--exhaustive")
        else:
            sim_args += ["--cycles", "2000"]
        rc_s, sim_res, _ = run_bench_cli(sim_args)
        rc_e, eq_res, _ = run_bench_cli([
            "equiv", "--top", top, "--gold", str(base_json), "--gate", str(opt_json), "--seq", "0", "--json"
        ])
        result.update({
            "opt_json": str(opt_json),
            "opt_bench_ok": rc_b == 0,
            "opt_bench": opt_bench,
            "opt_bench_error": "" if rc_b == 0 else b_err[-500:],
            "sim": sim_res,
            "equiv": eq_res,
        })

    if lean_module:
        result["lean"] = check_lean_module(repo_root, lean_module)

    return result


def format_score_markdown(grades: list[dict[str, Any]], mode: str = "balanced") -> str:
    if mode in ("size", "depth"):
        wr_key = "wr_size" if mode == "size" else "wr_depth"
        wr_lbl = "2026 Size WR" if mode == "size" else "2026 Depth WR"
        lines = [
            f"| Benchmark | Base LUT-6 (`if -K 6`) | Native `<=6`-LUT (`_{mode}_opt`) | {wr_lbl} | Equiv / Sim | Lean Proof |",
            "|---|---:|---:|---:|:---:|:---:|",
        ]
        for g in grades:
            bb = g.get("base_bench") or {}
            ob = g.get("opt_bench") or {}
            bl_d = bb.get("direct_lut6", {})
            ol_n = ob.get("native_lut6") or ob.get("direct_lut6", {})
            wr = EPFL_BENCHMARKS.get(g["name"], {}).get(wr_key, ("-", "-"))
            eq_status = (g.get("equiv") or {}).get("status", "-")
            sim_ok = (g.get("sim") or {}).get("passed")
            eq_col = f"{eq_status} / {'sim✓' if sim_ok else 'sim✗'}" if g.get("opt_exists") else "—"
            lean = g.get("lean") or {}
            if not lean:
                lean_col = "—"
            elif lean.get("build_ok") and lean.get("axioms_clean") and lean.get("zero_forbidden"):
                lean_col = "PASS (std axioms)"
            else:
                lean_col = "FAIL"
            base_col = f"{bl_d.get('luts','-')}/{bl_d.get('ltp','-')}"
            opt_col = f"{ol_n.get('luts','-')}/{ol_n.get('ltp','-')}" if (g.get("opt_exists") and ob) else "—"
            lines.append(f"| `{g['name']}` | {base_col} | {opt_col} | {wr[0]}/{wr[1]} | {eq_col} | {lean_col} |")
        return "\n".join(lines)

    lines = [
        "| Benchmark | LUT-6 `if -K 6` Base → Opt | LUT-6 `synth`+ABC Base (Std/Agg) → Opt (Std/Agg) | Direct AIG Base → Opt (AND/LTP) | `synth`+ABC AIG Base → Opt (AND/LTP) | CMOS2 Base → Opt (Cells/LTP) | Equiv | Lean Proof |",
        "|---|---:|---:|---:|---:|---:|:---:|:---:|",
    ]
    for g in grades:
        bb = g.get("base_bench") or {}
        ob = g.get("opt_bench") or {}
        bl_d, bl_s, bl_a = bb.get("direct_lut6", {}), bb.get("standard_lut6", {}), bb.get("aggressive_lut6", {})
        ol_d, ol_s, ol_a = ob.get("direct_lut6", {}), ob.get("standard_lut6", {}), ob.get("aggressive_lut6", {})
        ba_d, ba_s = bb.get("direct_aig", {}), bb.get("standard_aig", {})
        oa_d, oa_s = ob.get("direct_aig", {}), ob.get("standard_aig", {})
        bc_s, oc_s = bb.get("standard_cmos2", {}), ob.get("standard_cmos2", {})

        eq_status = (g.get("equiv") or {}).get("status", "-")
        sim_ok = (g.get("sim") or {}).get("passed")
        eq_col = f"{eq_status} / {'sim✓' if sim_ok else 'sim✗'}" if g.get("opt_exists") else "—"

        lean = g.get("lean") or {}
        if not lean:
            lean_col = "—"
        elif lean.get("build_ok") and lean.get("axioms_clean") and lean.get("zero_forbidden"):
            lean_col = "PASS (std axioms)"
        else:
            lean_col = "FAIL"

        if g.get("opt_exists") and ob:
            lut_dir = f"{bl_d.get('luts','-')}/{bl_d.get('ltp','-')} → {ol_d.get('luts','-')}/{ol_d.get('ltp','-')}"
            lut_syn = (
                f"{bl_s.get('luts','-')}/{bl_s.get('ltp','-')} ({bl_a.get('luts','-')}/{bl_a.get('ltp','-')}) → "
                f"{ol_s.get('luts','-')}/{ol_s.get('ltp','-')} ({ol_a.get('luts','-')}/{ol_a.get('ltp','-')})"
            )
            aig_dir = f"{ba_d.get('and_gates','-')}/{ba_d.get('ltp','-')} → {oa_d.get('and_gates','-')}/{oa_d.get('ltp','-')}"
            aig_syn = f"{ba_s.get('and_gates','-')}/{ba_s.get('ltp','-')} → {oa_s.get('and_gates','-')}/{oa_s.get('ltp','-')}"
            cmos_col = f"{bc_s.get('total_cells','-')}/{bc_s.get('ltp','-')} → {oc_s.get('total_cells','-')}/{oc_s.get('ltp','-')}"
        else:
            lut_dir = f"{bl_d.get('luts','-')}/{bl_d.get('ltp','-')} → —"
            lut_syn = f"{bl_s.get('luts','-')}/{bl_s.get('ltp','-')} ({bl_a.get('luts','-')}/{bl_a.get('ltp','-')}) → —"
            aig_dir = f"{ba_d.get('and_gates','-')}/{ba_d.get('ltp','-')} → —"
            aig_syn = f"{ba_s.get('and_gates','-')}/{ba_s.get('ltp','-')} → —"
            cmos_col = f"{bc_s.get('total_cells','-')}/{bc_s.get('ltp','-')} → —"

        lines.append(
            f"| `{g['name']}` | {lut_dir} | {lut_syn} | {aig_dir} | {aig_syn} | {cmos_col} | {eq_col} | {lean_col} |"
        )
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Subcommand: run (Cross-Harness Evaluation)
# ---------------------------------------------------------------------------

def cmd_run(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    epfl_dir = Path(args.epfl_dir).resolve() if args.epfl_dir else default_epfl_dir(repo)
    out_dir = Path(args.out_dir).resolve() if args.out_dir else (epfl_dir / "results" / args.harness)
    out_dir.mkdir(parents=True, exist_ok=True)
    benches = parse_bench_list(args.benchmarks)
    adapter = harness_adapters.get_adapter(args.harness, custom_cmd=args.custom_cmd)

    # Load cached baselines if available
    baseline_map: dict[str, dict[str, Any]] = {}
    base_file = epfl_dir / "results" / "baseline.json"
    if base_file.exists():
        for row in json.loads(base_file.read_text()).get("benchmarks", []):
            baseline_map[row["name"]] = row

    runs = []
    grades = []
    mode = getattr(args, "mode", "balanced")
    for name in benches:
        meta = EPFL_BENCHMARKS[name]
        _, _, default_mod = mode_artifact_names(name, mode)
        lean_mod = args.lean_module or default_mod
        prompt = build_epfl_task_prompt(
            name, meta, repo, epfl_dir, lean_mod, args.goal, args.max_iters, baseline_map.get(name), mode=mode
        )
        run_log_dir = out_dir / mode / name
        run_log_dir.mkdir(parents=True, exist_ok=True)

        hres = adapter.run_prompt(
            prompt,
            repo,
            explicit_bin=args.harness_bin,
            model=args.model,
            effort=args.effort,
            timeout_s=args.timeout,
            dry_run=args.dry_run,
            log_dir=run_log_dir,
        )
        runs.append({"benchmark": name, "mode": mode, "lean_module": lean_mod, "harness_result": hres.to_dict()})
        if args.dry_run:
            redacted = [f"<prompt:{len(a)} chars>" if a == prompt else a for a in hres.command]
            print(f"[dry-run:{args.harness}:{mode}] {name}: cmd={redacted}")
            print(f"  saved prompt -> {run_log_dir / 'prompt.md'}")
        else:
            print(f"[{args.harness}:{mode}] {name}: rc={hres.returncode} time={hres.duration_s}s")
            grade = grade_benchmark(name, repo, epfl_dir, lean_module=lean_mod if args.verify_lean else None, mode=mode)
            grades.append(grade)

    report = {"harness": args.harness, "model": args.model, "goal": args.goal, "runs": runs, "grades": grades}
    (out_dir / "eval_report.json").write_text(json.dumps(report, indent=2) + "\n")
    if grades:
        md = format_score_markdown(grades, mode=mode)
        (out_dir / "eval_report.md").write_text(md + "\n")
        print("\n" + md)
    return 0


# ---------------------------------------------------------------------------
# Subcommand: score
# ---------------------------------------------------------------------------

def resolve_lean_module(repo: Path, name: str, mode: str) -> str | None:
    cap = name.capitalize()
    _, _, default_mod = mode_artifact_names(name, mode)
    candidates = [default_mod]
    if mode in ("size", "depth"):
        candidates.append(f"Graphiti.Projects.RTLIL.Epfl{cap}SizeDepthOpt")
        if name in ("square", "sqrt", "multiplier", "div", "hyp"):
            candidates.append("Graphiti.Projects.RTLIL.VerifiedArithSizeDepthGen")
        if name in ("sin", "log2", "mem_ctrl"):
            candidates.append("Graphiti.Projects.RTLIL.VerifiedLutOpt")
    else:
        if name in ("square", "sqrt", "multiplier", "div", "hyp"):
            candidates.append("Graphiti.Projects.RTLIL.VerifiedArithGen")
        if name in ("sin", "log2", "mem_ctrl"):
            candidates.append("Graphiti.Projects.RTLIL.VerifiedPrefixChain")
    for cand in candidates:
        if (repo / (cand.replace(".", "/") + ".lean")).exists():
            return cand
    return None


def cmd_score(args: argparse.Namespace) -> int:
    repo = find_repo_root()
    epfl_dir = Path(args.epfl_dir).resolve() if args.epfl_dir else default_epfl_dir(repo)
    benches = parse_bench_list(args.benchmarks)
    mode = getattr(args, "mode", "balanced")
    grades = []
    for name in benches:
        lean_mod = args.lean_module if args.lean_module else None
        if lean_mod is None and args.verify_lean:
            lean_mod = resolve_lean_module(repo, name, mode)
        g = grade_benchmark(name, repo, epfl_dir, lean_module=lean_mod if args.verify_lean else None, mode=mode)
        grades.append(g)

    md = format_score_markdown(grades, mode=mode)
    if args.out_dir:
        od = Path(args.out_dir).resolve()
        od.mkdir(parents=True, exist_ok=True)
        stem = "score" if mode == "balanced" else f"score_{mode}"
        (od / f"{stem}.json").write_text(json.dumps({"mode": mode, "grades": grades}, indent=2) + "\n")
        (od / f"{stem}.md").write_text(md + "\n")
    if args.json:
        print(json.dumps({"grades": grades}, indent=2))
    else:
        print(md)
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="EPFL Combinational Benchmark Logic Synthesis Evaluator")
    ap.add_argument("--epfl-dir", help="Directory containing EPFL .v / .json files")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_ls = sub.add_parser("list", help="List EPFL benchmarks and detected harnesses")
    p_ls.set_defaults(func=cmd_list)

    p_ft = sub.add_parser("fetch", help="Fetch missing EPFL benchmarks from lsils/benchmarks")
    p_ft.add_argument("--benchmarks", default="compact", help="compact|all|random_control|arithmetic|comma-list")
    p_ft.set_defaults(func=cmd_fetch)

    p_bs = sub.add_parser("baseline", help="Ingest and measure Yosys+ABC baselines on EPFL suite")
    p_bs.add_argument("--benchmarks", default="compact")
    p_bs.add_argument("--target", choices=["all", "lut6", "aig", "cmos2"], default="all")
    p_bs.add_argument("--aggressive", action="store_true", default=True)
    p_bs.add_argument("--no-aggressive", dest="aggressive", action="store_false")
    p_bs.add_argument("--out-dir", default=None)
    p_bs.set_defaults(func=cmd_baseline)

    p_rn = sub.add_parser("run", help="Run EPFL benchmarks via agy, claude, codex, opencode, or custom harness")
    p_rn.add_argument("--harness", choices=["agy", "claude", "codex", "opencode", "custom"], required=True)
    p_rn.add_argument("--harness-bin", default=None, help="Explicit path to harness binary")
    p_rn.add_argument("--custom-cmd", default=None, help="Shell template for --harness=custom")
    p_rn.add_argument("--model", default=None)
    p_rn.add_argument("--effort", default=None)
    p_rn.add_argument("--benchmarks", default="ctrl,dec,priority,adder")
    p_rn.add_argument("--mode", choices=["balanced", "size", "depth"], default="balanced")
    p_rn.add_argument("--goal", default="balanced",
                      choices=["balanced", "size", "depth", "lut6_size", "lut6_depth", "aig_size", "aig_depth", "cmos2_area", "cmos2_delay"])
    p_rn.add_argument("--max-iters", type=int, default=3)
    p_rn.add_argument("--timeout", type=int, default=1800)
    p_rn.add_argument("--lean-module", default=None)
    p_rn.add_argument("--verify-lean", action="store_true", default=True)
    p_rn.add_argument("--no-verify-lean", dest="verify_lean", action="store_false")
    p_rn.add_argument("--dry-run", action="store_true")
    p_rn.add_argument("--out-dir", default=None)
    p_rn.set_defaults(func=cmd_run)

    p_sc = sub.add_parser("score", help="Grade existing EPFL _opt.json & Lean proofs against Yosys+ABC")
    p_sc.add_argument("--benchmarks", default="compact")
    p_sc.add_argument("--mode", choices=["balanced", "size", "depth"], default="balanced")
    p_sc.add_argument("--lean-module", default=None)
    p_sc.add_argument("--verify-lean", action="store_true", default=True)
    p_sc.add_argument("--no-verify-lean", dest="verify_lean", action="store_false")
    p_sc.add_argument("--out-dir", default=None)
    p_sc.add_argument("--json", action="store_true")
    p_sc.set_defaults(func=cmd_score)

    parsed = ap.parse_args()
    return parsed.func(parsed)


if __name__ == "__main__":
    raise SystemExit(main())
