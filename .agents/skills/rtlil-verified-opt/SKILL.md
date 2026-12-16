---
name: rtlil-verified-opt
description: Iteratively discovers, empirically benchmarks, formally proves correct in Lean 4 (Graphiti RTLIL `≃_sync`), composes, and exports highly optimized single-clock or combinational RTLIL netlists from Verilog RTL that beat Yosys+ABC across CMOS2, LUT-6, and AIG logic synthesis. Works generically across agent harnesses (agy, claude, codex, opencode). Activate when optimizing Verilog/RTLIL designs with formal Lean 4 proofs or evaluating verified logic synthesis on benchmarks such as EPFL.
---

# Verified Iterative RTLIL Optimization (`rtlil-verified-opt`)

This skill turns any single-clock or combinational Verilog RTL design (or flattened Yosys RTLIL JSON) into a **formally proven, Yosys+ABC-beating optimized RTLIL netlist** exported back to JSON and clean Verilog, backed by kernel-checked Graphiti Lean 4 proofs (`≃_sync` and optional Layer-3 `TimedJson` STA).

It is **100% harness-agnostic** — every core step uses plain CLI tools (`python3`, `yowasp-yosys`/`yosys`, `lake`) and works identically in **`agy`**, **`claude`**, **`codex`**, and **`opencode`**.

## Three First-Class Optimization Modes (`balanced` | `size` | `depth`)

The official EPFL Combinational Benchmark Suite (`lsils/benchmarks/best_results/`) tracks **two** LUT-6 leaderboards — **LUT-6 Size** (total `≤6`-input LUTs, tie-broken by depth) and **LUT-6 Depth** (maximum LUT-6 levels, tie-broken by LUT count) — while general ASIC/FPGA RTL flows also care about balanced multi-target PPA (LUT-6 + AIG + CMOS2). This skill therefore exposes **three explicit modes**:

| Mode | Output Artifacts | Primary Objective | Allowed RTLIL Primitives |
|---|---|---|---|
| **`balanced`** *(default)* | `<top>_opt.{json,v}` | Co-optimize LUT-6 (`if -K 6` & `synth`+ABC), AIG, and CMOS2 | Standard gate/word-level RTLIL (`$and`/`$or`/`$xor`/`$not`/`$mux`/word ops) |
| **`size`** | `<top>_size_opt.{json,v}` | **Minimize LUT-6 Size** (official EPFL `best_results/size`, tie-break by LUT-6 levels) | Standard RTLIL + native Yosys **`$lut`** (`WIDTH ≤ 6`, verified via `CellSpec.lut`) |
| **`depth`** | `<top>_depth_opt.{json,v}` | **Minimize LUT-6 Depth** (official EPFL `best_results/depth`, tie-break by LUT-6 count) | Standard RTLIL + native Yosys **`$lut`** (`WIDTH ≤ 6`, verified via `CellSpec.lut`) |

> **Native `$lut` measurement:** When an exported RTLIL JSON consists solely of `≤6`-input `$lut` cells, `rtlil_bench.py bench` verifies `max_lut_k ≤ 6` and reports `native_lut6` directly (without ABC `strash` destroying hand-optimized LUT boundaries like output-recoverable carries or `6:3` compressors), while still measuring `aig`/`cmos2` via `techmap`.

## Core Principle: Intrinsic Optimality First, Never Anchor on External Baselines

**Do NOT measure, inspect, or anchor on Yosys+ABC synthesis numbers or external leaderboards while optimizing!** Seeing an external baseline creates a premature stopping bias (*"I beat ABC by 60%, good enough"*), leaving huge optimization gains untouched. Optimize strictly toward **intrinsic structural optimality** (information-theoretic lower bounds and multi-tier fixed-point convergence); reserve full Yosys+ABC benchmarking strictly for post-hoc external evaluation after you finish.

Every candidate transformation follows a strict four-stage gate:
1. **MRI & Scout:** Run a structural Netlist MRI and select the highest-leverage unexplored technique family matching the active intrinsic triggers (T1–T6 below and [references/optimization-catalog.md](references/optimization-catalog.md)).
2. **Empirically Gate & Verify Soundness:** Measure intrinsic metrics (`native $lut <= 6` count & levels via `rtlil_bench.py bench --native-only`, `check -assert`, simulation, and exact per-PO SAT equivalence — never rely solely on random simulation!). Roll back immediately if any check fails or the target metric regresses.
3. **Formally Prove in Lean 4:** Formalize discovered algebraic/architectural invariants in Lean 4 (`RtlilAbstractor` / `CombLogicOpt` / `VerifiedLutOpt` / `LratChecker`, following [references/lean-proof-playbook.md](references/lean-proof-playbook.md) and `AGENTS.md`: zero `sorry`/`exact`/`bv_decide`/`native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).
4. **Re-Run MRI, Escalate & Close End-to-End Proof:** Repeat in a multi-round outer loop until an **intrinsic stopping criterion** is satisfied (full multi-tier fixed point `Δ == 0`, proven lower bound, or explicit compute cap), then certify final netlists end-to-end (`LratChecker.checkLratEquiv` or direct Lean `≃_sync`) and emit `<top>_{size,depth}_opt.{json,v}`.

---

## Mode 1: Universal CLI-Driven Closed Loop (`agy`, `claude`, `codex`, `opencode`)

Run all commands from the repository root (`lakefile.toml` directory). Set:
```bash
BENCH=.agents/skills/rtlil-verified-opt/scripts/rtlil_bench.py
```

### Step 0: Ingest & Intrinsic Structural Inspection (No External Baselines!)
```bash
# 1. Verilog -> flattened RTLIL JSON + health check
python3 $BENCH ingest --top <top> --out <work_dir>/<top>_base.json -I <inc_dir> <files.v>

# 2. Intrinsic structural hotspots, mux sharing hints, and exact Lean `hv.cellAt` cell index table
python3 $BENCH inspect --top <top> <work_dir>/<top>_base.json

# 3. During optimization, validate candidate JSONs & export Verilog WITHOUT running ABC:
python3 $BENCH bench --top <top> --native-only --write-verilog <cand.v> <cand.json>
```
Verify `singleClock=True`, `unknownCells=[]`, and `hasXZ=False` before continuing. (Only an external evaluator — after optimization finishes — should run `bench --target all --aggressive` to compare against Yosys+ABC.)

### Step 1: Scout & Run the Intrinsic 3-Phase Certified Flow
Consult [references/optimization-catalog.md](references/optimization-catalog.md) alongside `inspect` output and source Verilog:
- **Sequential datapaths:** cross-stage algebraic/carry-only register reduction, timing-safe targeted mux-hoisted sharing, borrow/carry reuse, constant-multiplier bit-slice/CSD factoring.
- **Structured combinational arithmetic/control:** ripple-chain → parallel-prefix restructuring (adders, comparators, priority encoders), optimal pre-decoding, balanced tree reduction, `6:3` compressor trees, output-recoverable carry chains, multi-output cofactor sharing.
- **Large flattened gate-level / multi-module circuits (10k–100k+ gates):** execute the **3-Phase Certified Abstraction-Lifting + MRI-Driven Multi-Round Exploration Loop** below.

### Zero-ABC Custom Hardware-Designer Flow (3-Phase Certified Lift → Invariant Opt → Multi-Round Lower)
Act as a **custom hardware designer** with **ZERO ABC / external synthesis tools** as optimizer or LUT-6 mapper, following `RtlilAbstractor.three_phase_lift_opt_lower_syncEquiv`:

1. **Phase 1 — Reverse-Engineering & Certified Operator Lifting (Gate Salad → High-Level Abstract Operators via Local `LratChecker`):**
   - **Never optimize raw gate soup blind!** First reverse-engineer the hidden microarchitecture via support clustering, cofactor linearity (`k`-way MUX/register-bank extraction), fanout/MFFC MRI, rare-event forced backbones, and shared state-vector detection.
   - **Lift big operators into abstract macro/subblock nodes:** wide comparators behind muxes, multi-bank one-hot/binary MUX buses, wide one-hot & *generalized* one-hot FSM predicates (`f(S, X) = f(0^N, X)` off-one-hot), coupled bank-config selectors, masked address comparators, and byte/word parity trees.
   - **Certify lifting & context invariants locally with `LratChecker`:** prove lifted operator cones via `LratChecker.checkLratEquiv` (`checkLratEquiv_syncEquiv`) and surrounding context invariants (mutual exclusion `atMostOne`, dead selectors, bank-config independence) via `LratChecker.checkInvProof` (`lrat_ctx_inv_subblock_replace_syncEquiv`). Raising the abstraction level makes invariant proofs clean and direct.

2. **Phase 2 — Raised-Abstraction Invariant Redesign (Custom Lean 4 Proofs via `RtlilAbstractor` — Zero SAT Needed!):**
   - Redesign lifted blocks using discovered invariants, formalizing reusable algebraic & native `$lut` mask theorems directly in Lean 4 bridged by `subblock_replace_under_inv_syncEquiv` / `lrat_ctx_inv_subblock_replace_syncEquiv`:
     - **MUX-before-Compare:** `mux4(eq(x,a), ...) = eq(x, mux4(a,...))` for Shannon-optimal comparator LUT count and depth.
     - **One-Hot → Binary MUX Re-Encoding:** under certified `atMostOne`, collapse 4-way one-hot gated sums into 2-level binary `mux4` 6-LUT trees.
     - **Cross-Module Signal Reuse (Size) & Pre-Mux Commutation (Depth):** share bank-mux wires into parity/downstream blocks in Size mode; commute XOR/parity ahead of `mux4` in Depth mode.
     - **Simultaneous Bundle Bank-Config Pre-Muxing:** NEVER test coupled config pairs `(A_k, B_k)` one at a time! Substitute ALL clean `(A_k, B_k) → m_k = mux(sel, A_k, B_k)` simultaneously across ALL clean LUTs (including single-sided `A`-only/`B`-only subtrees), then deduplicate and compress.
     - **Wide One-Hot & Generalized One-Hot FSM Block-6 Folding:** partition wide one-hot state vectors into 6-bit blocks (`z_i = NOR(B_i)`, `at_i = AMO(B_i) & NOR(B_i ∩ T)` at d=1) so `EX1(S) & NOR(T)` and `AMO(S) & NOR(T)` evaluate in exact Depth 3 reusing one shared backbone; decompose generalized one-hot cones around their active state subset.

3. **Phase 3 — MRI-Driven Multi-Round 6-LUT Exploration Loop & Mandatory `LratChecker` Closure:**
   - **CRITICAL RULE — Protect Dense 6-LUTs:** Do NOT blindly compress AND2 count across Shannon-optimal 6-LUT blocks — high-fanout 2-input AND2 sharing shatters 6-LUTs and *increases* LUT count. Perform multi-round compression directly at the **6-LUT level**.
   - **Mandatory Post-Pass Netlist MRI (run after EVERY round):** Measure:
     1. `internal_luts / unique_po_luts` and `avg_lut_k`,
     2. counts of `fo==1` internals with `|comb| ∈ 7..11`, shared internals with `1..5` blocking consumers, and roots with `|MFFC| ≥ 3`,
     3. PO depth histogram & tail concentration (`|POs at max_d, max_d-1|`),
     4. critical-cone bottleneck class (1-late-input LUT chains, alternating AND-OR/SOP, wide one-hot/FSM cones, gated branches, comparators/parity),
     5. depth-mode slack profile (`depth_luts / size_luts` and fraction of POs with `max_d - d[po] ≥ 1`),
     6. last-round `(ΔLUTs, ΔDepth, runtime)` per technique.
   - **Intrinsic Diagnostic Triggers (explore every triggered family in a mutually-unlocking outer fixed-point loop!):**
     - **T1 (Raw Architecture Bloat):** `raw_gates > 5,000` or `avg_support > 25` or duplicate cone clusters or `rare_event_POs > 0` → run/deepen **Phase 1 Reverse-Engineering & Lifting** before LUT mapping.
     - **T2 (Size Tier 1 — High Internal Overhead):** `internal_luts / unique_po_luts > 0.85` or `avg_lut_k < 4.5` → run `dedup`, `collapse_k6`, `collapse_group_k6` (simultaneous identical-input groups), 4–6-hop `mfs_odc`, and exact 1/2/3-LUT window packing to fixed point.
     - **T3 (Size Tiers 2 & 3 — Fixed-Point Breakers):** Tier 1 delta `< 1%` while `fo==1 (|comb| ∈ 7..11) > 50` OR `|MFFC| ≥ 3 > 30` OR `1..5`-blocker shared internals `> 20` → escalate and rotate through orthogonal weapons:
       - *Tier 2:* widened 8–10-hop `deep_mfs2` (`2-for-1` + `exact_child_1div`), `mfs_drain_fo` (0-gain fanout draining to create new `fo==1` victims), atomic `kill_shared` (enforcing union-`TFO` acyclicity + pairwise ODC-window disjointness), non-disjoint `AC-3to2` (`7 ≤ |L| ≤ 11`).
       - *Tier 3:* `expand_fo1_general` (all `fo==1` children with `|comb| ∈ 7..11`, multi-start greedy 6-LUT resub + exact `3-for-2`/`4-for-2` 2-divisor swaps), `dc_win_ext` (widened 8-hop ODC CEGAR 2-LUT packing **including `n = 11` disjoint `6 + 5`**), widened 8-hop `resub23_odc` (`|MFFC| ≥ 3` → 2/3 LUTs even when `|cut| > 11`), `kill_blocked_shared` (1..5 blockers, any fanout, pairwise ODC-disjoint), and 2-output non-disjoint shared-helper packing (`4 → 3`).
       - **Outer Unlock Loop:** Every Tier-3 kill unlocks new Tier-1/2 hits — cycle Tiers 1 → 2 → 3 until a full outer round yields `Δ == 0` (or dominant blocks match a proven information-theoretic lower bound such as fanin capacity!).
     - **T4 (Depth Exploration by Critical-Cone Class):** `max_d > ⌈log_6(max_supp)⌉ + 2` or critical cones match a known class → explore the matching depth family:
       - *1-late-input LUT chains (`y_k = mux(y_{k-1}, h_k, g_k)`):* **3-ary Boolean Transformer Monoid Prefix-Tree** (`(g2, h2) ∘ (g1, h1)` in one 5-LUT → `log_3 L` depth reduction!).
       - *Alternating `AND-OR` / wide unbalanced cones:* Depth-1 PI-support collapse (`|supp| ≤ 6`), iterative arrival-time-aware **ISOP 6-ary SOP balancing**, and arrival-time-aware `LUT-6 Speedup` (exact `pi_depths`).
       - *Wide one-hot/symmetric state-vector cones:* **Universal Pure-State-Vector Depth-≤3 Exact Synthesis** (`Block-6 (z_i, at_i)` + `OR/NOR/EX1/AMO/GE2` + symmetry CEGAR) + **Full-State-Vector SDC+ODC Depth-Reducing MFS**.
       - *Small critical tail (`≤ 30` POs at `max_d` / `max_d - 1`):* **Surgical Tail Crushing** — `m`-wire Curtis early-subset packing, pre-mux parity commutation, 1-/2-late Shannon cofactor push-down, and **Depth-4 Gated Cofactor Folding** (pushing shared enable gates down into branch inputs while cofactoring late predicates).
     - **T5 (Depth-Mode Multi-Round Area Recovery):** `depth_luts > 1.25 × size_luts` or `> 75%` of POs have depth slack `≥ 1` → lock `eff_d = current_max_d` and run multi-round **strict `req[u]`-guarded** Tiers 1–3 (`mfs_odc`, `dc_win_ext(n≤11)`, `resub23`, `kill_blocked`, `expand_fo1`, `deep_mfs2_fast`, `AC-3to2`, `kill_shared`), recomputing exact live `depth`/`req` with a rollback guard after any `new_d > old_d` commit (`0%` depth drift!).
     - **T6 (Per-Round Exact SAT Soundness Guard + Final Lean `LratChecker` Closure):** Run a fast exact per-PO SAT check after EVERY major round (automatic rollback on any counterexample — random sim misses rare-event ODC collisions!). Close the final Size and Depth netlists with Lean-proven `LratChecker.checkLratEquiv` (`mFinal.toStreamModule ≃_sync mRaw.toStreamModule`, strictly `[propext, Classical.choice, Quot.sound]`).
   - **Intrinsic Stopping Rule (NEVER stop just because you improved over the raw input!):** Stop ONLY when (a) a full multi-tier outer round produces `Δ == 0` across all triggered families, (b) dominant blocks reach a proven structural/information-theoretic lower bound, or (c) an explicit compute cap is reached.

### Step 2: Prototype & Empirically Gate Before Writing Lean Code
Prototype the RTLIL JSON rewrite in a scratch script under `/tmp/` (never leave stray files in the repo), then run intrinsic verification gates (without anchoring on ABC):
```bash
python3 $BENCH bench --top <top> --native-only /tmp/cand.json
python3 $BENCH sim   --top <top> --gold <current_best.json> --gate /tmp/cand.json --cycles 1000   # or --exhaustive if inputs <= 12 (comb)
python3 $BENCH equiv --top <top> --gold <current_best.json> --gate /tmp/cand.json --seq 8         # use --seq 0 for combinational designs
```
Proceed to Lean formalization ONLY if:
- `bench --native-only` passes (`check -assert` clean, `maxK ≤ 6`) AND strictly improves the target intrinsic metric without regressing constraints;
- `sim` reports `PASS` across all vectors;
- exact SAT / `equiv` / `checkLratEquiv` confirms bit-exact equivalence (or `INCONCLUSIVE` solely for deep word-level arithmetic identities that Lean will prove).

### Step 3: Implement Executable Lean Pass & Prove `≃_sync`
Read [references/lean-proof-playbook.md](references/lean-proof-playbook.md) before writing Lean code.
1. Write `def pass_k (m : YosysModule) : YosysModule`, keeping `cells` and `netnames` sorted by name and allocating fresh net IDs starting at `m.nextFreeBitId`.
2. Materialize `def <top>_step_k := yosys_eval% (pass_k <top>_step_{k-1})` with `by rfl` and round-trip `#guard parseYosysModule ... == .ok ...`.
3. Prove `<top>_step_{k-1}.toStreamModule ≃_sync <top>_step_k.toStreamModule` (split into Dir 1 / Dir 2 `private theorem`s, or via `CombLogicOpt` combinational semantic equivalence for pure combinational circuits!).
4. Build from the repository root: `lake build <lean_module>` and verify:
   - 0 errors, 0 warnings;
   - zero `sorry`, zero `exact`, zero `bv_decide`, zero `native_decide`;
   - every `#print axioms` prints strictly `[propext, Classical.choice, Quot.sound]` (or subset).
5. Export `<top>_step_k.toJsonString` from Lean and re-run `bench`, `sim`, and `equiv` against `<current_best.json>` to confirm the Lean-exported netlist matches the gated PPA win.

### Step 4: Iterate, Compose & Close STA
Repeat Steps 1–3 on `<top>_step_k.json` until convergence. Then:
- Chain all passes via `syncEquiv_trans` into `<top>_opt_syncEquiv : <top>_base.toStreamModule ≃_sync <top>_opt.toStreamModule`.
- Optionally add `TimedJson` STA (`checkSTA_of_fastCheckSTA` + `toPrefixTimedModule_refines_layer1PrefixSpec`).
- Emit final `<top>_opt.json` and `<top>_opt.v` (`python3 $BENCH bench --top <top> --target all --write-verilog <top>_opt.v <top>_opt.json`).

---

## Mode 2: Cross-Harness EPFL Benchmark Evaluator (`agy`, `claude`, `codex`, `opencode`)

Use [scripts/epfl_eval.py](scripts/epfl_eval.py) + [scripts/harness_adapters.py](scripts/harness_adapters.py) to benchmark and evaluate any harness headlessly on the EPFL Combinational Benchmark Suite:

```bash
EVAL=.agents/skills/rtlil-verified-opt/scripts/epfl_eval.py

# List EPFL benchmarks and detected harnesses (agy / claude / codex / opencode)
python3 $EVAL list

# Compute standard & aggressive Yosys+ABC baselines (LUT-6, AIG, CMOS2)
python3 $EVAL baseline --benchmarks compact

# Dispatch verified optimization in any of the 3 modes (`balanced` | `size` | `depth`)
python3 $EVAL run --harness agy      --benchmarks adder,priority,dec --mode balanced
python3 $EVAL run --harness claude   --benchmarks adder,priority,dec --mode depth
python3 $EVAL run --harness codex    --benchmarks adder,priority,dec --mode size
python3 $EVAL run --harness opencode --benchmarks adder,priority,dec --mode balanced --goal aig_depth

# Independently grade existing Lean proofs & exported netlists per mode (zero LLM tokens)
python3 $EVAL score --benchmarks adder,priority,dec --mode size  --verify-lean
python3 $EVAL score --benchmarks adder,priority,dec --mode depth --verify-lean
```

---

## Mode 3: Optional Antigravity `run_workflow` Parallel Orchestrator

When running inside Antigravity (`agy`), you may alternatively launch [scripts/opt_workflow.py](scripts/opt_workflow.py) via `run_workflow` to fan out parallel 3-angle scouts and isolated `share`-workspace empirical gates automatically before running the persistent Lean prover loop.

---

## Mode 4: Multi-Agent / Swarm Team Architecture (Parallel Exploration & Certified Subblock Redesign)

On non-trivial designs (e.g., `raw_gates ≥ 1,000`, `inputs ≥ 32`, or dual `size` + `depth` optimization tracks), you may organize work as a **coordinated multi-agent team / swarm** (via `/swarm` or `/teamwork`, parallel subagents, or agent teams across `agy`, `claude`, `codex`, and `opencode`). Skip swarm overhead on tiny single-block circuits (`raw_gates < 1,000` and `inputs ≤ 12`).

### Team Roster & Phase Mapping

| Role | Active Phases | Responsibility & Ownership |
|---|---|---|
| **Coordinator** | All Phases | Runs the Netlist MRI after every round, fires intrinsic triggers (`T1–T6`), owns the canonical checkpoint netlists (`size` and `depth`), integrates winning passes **sequentially** with per-pass exact SAT gates, and enforces the intrinsic stopping rule (`Δ == 0` or proven lower bound). |
| **Phase-1 Reverse-Engineering Scouts (2–3 read-only workers)** | Phase 1 | Fan out in parallel on read-only `<top>_base.json`:<br>• *Datapath/Bus Scout:* support clustering, `k`-way linear MUX / register-bank extraction, coupled bank-config pre-mux discovery.<br>• *FSM/Backbone Scout:* rare-event cones, forced backbones, wide one-hot & generalized one-hot state vectors, dead selectors.<br>• *Operator/Arithmetic Scout:* comparators behind muxes, masked address comparators, parity/XOR trees, arithmetic/prefix/multiplier/divider structure. |
| **Disjoint Subblock Designers** | Phase 2 | After Phase 1 lifts and partitions the design into disjoint subblocks with certified context invariants (`RtlilAbstractor.lrat_ctx_inv_subblock_replace_syncEquiv`), redesign independent subblocks simultaneously. |
| **Size & Depth Portfolio Specialists** | Phase 3 | Branch `size` and `depth` tracks in parallel from the lifted Phase-2 netlist. When MRI triggers `T3` or `T4` fire, race orthogonal **pass implementations** in parallel (e.g., Worker A builds `expand_fo1_general` + `kill_blocked_shared`; Worker B builds `n=11` `dc_win_ext` + `resub23_odc` + `AC-3to2`; Worker C builds 3-ary transformer-monoid prefix trees + pure-FSM Depth-≤3 exact synthesis + surgical tail crushing) and hand winning passes back to the Coordinator for sequential composition. |
| **Continuous Verifier & Lean Prover** | All Phases | Runs exact per-PO SAT checks, `rtlil_bench.py bench --native-only`, `sim`, and Lean-proven `LratChecker.checkLratEquiv` asynchronously on every checkpoint; formalizes discovered invariants and subblock theorems in Lean 4 in parallel with optimization. |

### Non-Negotiable Swarm Guardrails
1. **NEVER merge two mutated netlists directly!** Overlapping ODC/AC rewrites from two workers can conflict and introduce subtle rare-event bugs. Parallelize strictly at the level of:
   - (a) read-only Phase-1 scouts,
   - (b) disjoint `RtlilAbstractor` subblocks,
   - (c) independent `size` vs. `depth` mode tracks, and
   - (d) orthogonal pass modules composed **sequentially** by the Coordinator with an exact SAT check after each pass.
2. **Baseline-Blind Across All Workers:** No worker may measure or report Yosys+ABC synthesis counts or external leaderboard targets during optimization; every worker uses `rtlil_bench.py bench --native-only` and reports intrinsic MRI telemetry only.

---

## Verification Checklist (Required Before Declaring Success)

- [ ] `lake build <lean_module>` exits `0` with 0 warnings.
- [ ] Every `#print axioms` reports strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- [ ] Zero `sorry`, `axiom`, `exact`, `bv_decide`, or `native_decide` in the Lean module.
- [ ] `#guard` checks pass on `<top>_opt` (`isSingleClockDomain`, `hasNoUnknownCells`, `hasNoXZ`, JSON round-trip), or `LratChecker.checkLratEquiv = true` certifies whole-netlist `≃_sync`.
- [ ] Exported `<top>_opt.json` passes `rtlil_bench.py bench --native-only` (`check -assert`, `maxK ≤ 6`), `sim` (`PASS`), and exact per-PO SAT / `checkLratEquiv`.
- [ ] Intrinsic stopping justification documented (multi-tier fixed point `Δ == 0`, proven lower bound, or explicit compute cap — never anchored on external baselines).
- [ ] *(External post-hoc evaluation only)* Final benchmark report compares native opt metrics against external Yosys+ABC baselines.

## Resources
- [scripts/rtlil_bench.py](scripts/rtlil_bench.py) — Deterministic Yosys+ABC `ingest`, `inspect`, `bench` (`cmos2`/`lut6`/`aig`/`all`), `equiv`, and `sim` CLI.
- [scripts/harness_adapters.py](scripts/harness_adapters.py) — Pluggable CLI adapters for `agy`, `claude`, `codex`, `opencode`, and `custom`.
- [scripts/epfl_eval.py](scripts/epfl_eval.py) — Harness-agnostic EPFL Combinational Benchmark Suite evaluator & deterministic grader.
- [scripts/opt_workflow.py](scripts/opt_workflow.py) — Optional Antigravity `run_workflow` parallel multi-agent orchestrator.
- [references/optimization-catalog.md](references/optimization-catalog.md) — Word-level, cross-stage, EPFL combinational, and invariant-driven modular/cross-module optimization patterns.
- [references/lean-proof-playbook.md](references/lean-proof-playbook.md) — Graphiti Lean 4 proof idioms, `RtlilAbstractor`/`LratChecker` invariant proofs, & performance rules.
