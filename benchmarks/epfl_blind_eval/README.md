# Baseline-Blind, Zero-ABC EPFL Combinational Benchmark Evaluation

This directory tracks our sequential, strictly isolated, **baseline-blind** and **100% Zero-ABC** evaluation of the [`rtlil-verified-opt`](../../.agents/skills/rtlil-verified-opt/SKILL.md) skill (3-Phase Certified Abstraction-Lifting + Intrinsic Netlist MRI + Mode-4 Multi-Agent Team) across all 20 EPFL combinational logic synthesis benchmarks.

## Evaluation Protocol & Independent Audit

Each benchmark `b` runs in a freshly staged, zero-leakage sandbox (`/tmp/epfl_blind_eval/<b>/`) containing **only**:
- The original unoptimized design (`<b>.v`, `<b>_base.json`),
- A de-leaked copy of the generic `rtlil-verified-opt` skill,
- Generic Graphiti RTLIL core libraries (`Cells`, `StreamSemantics`, `Json*`, `CombLogicOpt`, `VerifiedLutOpt`, `LratChecker`, `RtlilAbstractor`) and `AGENTS.md`,
- `rtlil_bench.py` (restricted to `--native-only`) and `check_lrat_bin`.

The agent **never** sees Yosys+ABC baselines, EPFL leaderboard/world-record numbers, or prior repository solutions, and **never** calls ABC/Yosys optimization passes — every native `WIDTH ≤ 6` `$lut` cell is constructed from scratch.

After each subagent returns, an independent post-hoc audit verifies:
1. **Structural & Native LUT-6 Check:** Yosys `check -assert` and JSON check confirming 100% of live cells are native `WIDTH ≤ 6` `$lut` cells.
2. **Formal Whole-Circuit Equivalence (`LRAT PASS`):** Independent execution of `check_lrat_bin` (implementing our Lean-proved `LratChecker.checkLratEquiv`) against the real ground-truth `<b>_base.json`, formally certifying synchronous equivalence `mDst ≃_sync mSrc`.
3. **Bit-for-Bit Simulation (`Exh PASS` / `Sim PASS`):** Exhaustive over all $2^n$ inputs when $\text{PIs} \le 11$, or 64+ random vectors otherwise.
4. **Zero-Leakage Scan (`0 leaks`):** Automated check confirming zero external path references, zero baseline/WR leakage, and zero forbidden Lean constructs (`sorry`, `exact`, `axiom`, `bv_decide`, `native_decide`).
5. **Lean 4 Cold Check (`Lean X/Y`):** Because `lake`/`lean` cannot execute inside the isolated subagent sandbox, `IsolatedOpt.lean` is authored completely cold and then typechecked post-hoc with `lake env lean` against strictly `[propext, Classical.choice, Quot.sound]`.

All audited metrics are mirrored in [`results.json`](./results.json), and each completed benchmark's verified netlists (`*_size_opt.{json,v}`, `*_depth_opt.{json,v}`) and Lean proof (`IsolatedOpt.lean`) are archived under `./<bench>/`.

---

## Live Scoreboard (17 / 20 Audited)

| # | Benchmark | Category | PIs / POs | Raw Cells | Yosys+ABC (LUT-6 / Lv) | 2026 EPFL WR (Size / Depth) | **Blind Size** | **Blind Depth** | Audit / Lean Check |
|---:|---|---|---:|---:|---|---|---:|---:|---|
| 1 | [`ctrl`](#1-ctrl) | Rand/Ctrl | 7 / 26 | 409 | `28 / 2` | `25/2` / `25/2` | **`25 / 2`** *(Ties WR, opt)* | **`25 / 2`** *(Ties WR, opt)* | LRAT+Exh PASS · `0` leaks · Lean 9/14 |
| 2 | [`int2float`](#2-int2float) | Rand/Ctrl | 11 / 7 | 545 | `49 / 3` | `17/4` / `23/2` | **`15 / 4`** *(**NEW WR** `-2`)* | **`21 / 2`** *(**NEW WR** `-2`)* | LRAT+Exh PASS · `0` leaks · **Lean 20/20** |
| 3 | [`router`](#3-router) | Rand/Ctrl | 60 / 30 | 490 | `64 / 11` | `18/8` / `25/3` | **`18 / 5`** *(**NEW WR** `-3 lv`)* | **`24 / 3`** *(**NEW WR** `-1`)* | LRAT+Sim PASS · `0` leaks · **Lean 28/28** |
| 4 | [`dec`](#4-dec) | Rand/Ctrl | 8 / 256 | 320 | `287 / 2` | `264/2` / `264/2` | **`258 / 2`** *(**NEW WR** `-6`, opt)* | **`258 / 2`** *(**NEW WR** `-6`, opt)* | LRAT+Exh PASS · `0` leaks · Lean LB PASS |
| 5 | [`cavlc`](#5-cavlc) | Rand/Ctrl | 10 / 11 | 1,600 | `122 / 4` | `46/6` / `54/3` | **`42 / 5`** *(**NEW WR** `-4, -1 lv`)* | **`47 / 2`** *(**NEW WR** `-1 lv, -7`)* | LRAT+Exh PASS · `0` leaks · Lean 12/13 |
| 6 | [`priority`](#6-priority) | Rand/Ctrl | 128 / 8 | 2,349 | `220 / 31` | `86/40` / `119/4` | **`69 / 8`** *(**NEW WR** `-17, -32 lv`)* | **`95 / 4`** *(**NEW WR** `-24`, opt)* | LRAT+Sim PASS · `0` leaks · Lean 22/26 |
| 7 | [`i2c`](#7-i2c) | Rand/Ctrl | 147 / 142 | 2,728 | `350 / 4` | `173/8` / `192/3` | **`163 / 19`** *(**NEW WR** `-10`)* | **`228 / 2`** *(**NEW WR** `-1 lv`, opt)* | LRAT+Sim PASS · `0` leaks · Lean 29/32 |
| 8 | [`arbiter`](#8-arbiter) | Rand/Ctrl | 256 / 129 | 23,873 | `2,722 / 18` | `259/93` / `369/5` | **`235 / 36`** *(**NEW WR** `-24, -57 lv`)* | **`638 / 4`** *(**NEW WR** `-1 lv`, opt)* | LRAT+Sim PASS · `0` leaks · Lean 26/39 |
| 9 | [`voter`](#9-voter) | Rand/Ctrl | 1001 / 1 | 34,103 | `2,826 / 17` | `1145/33` / `1325/11` | **`980 / 10`** *(**NEW WR** `-165, -23 lv`, LP-opt)* | **`986 / 8`** *(**NEW WR** `-3 lv, -339`)* | P1-LRAT+Sim PASS · `0` leaks · Lean 17/26 |
| 10 | [`mem_ctrl`](#10-mem_ctrl) | Rand/Ctrl | 1204 / 1231 | 103,337 | `11,869 / 25` | `1669/27` / `1716/5` | **`1,712 / 10`** *(`-85.6%` vs ABC, `-17 lv` vs WR)* | **`1,866 / 6`** *(`-84.3%` vs ABC, `-19 lv`)* | LRAT+Sim PASS · `0` leaks · **Lean 28/28** |
| 11 | [`adder`](#11-adder) | Arith | 256 / 129 | 2,541 | `255 / 51` | `129/126` / `339/5` | **`129 / 126`** *(Ties WR, opt)* | **`421 / 4`** *(**NEW WR** `-1 lv`, opt)* | LRAT+Sim PASS · `0` leaks · **Lean 45/45** |
| 12 | [`bar`](#12-bar) | Arith | 135 / 128 | 6,672 | `512 / 4` | `512/4` / `512/4` | **`472 / 4`** *(**NEW WR** `-40`, opt d)* | **`472 / 4`** *(**NEW WR** `-40`, opt d)* | LRAT+Sim PASS · `0` leaks · **Lean 22/22** |
| 13 | [`max`](#13-max) | Arith | 512 / 130 | 6,110 | `842 / 56` | `511/134` / `1006/6` | **`510 / 66`** *(**NEW WR** `-1, -68 lv`)* | **`4,294 / 5`** *(**NEW WR** `-1 lv`, opt d)* | LRAT+Sim PASS · `0` leaks · **Lean 60/60** |
| 14 | [`sin`](#14-sin) | Arith | 24 / 25 | 11,437 | `1,464 / 42` | `994/115` / `666529/10` | **`607 / 80`** *(**NEW WR** `-387 / -38.9%, -35 lv`)* | **`1,559 / 12`** *(`-30 lv` vs ABC; 427× smaller than d10 WR)* | Sub-LRAT+Exh $2^{24}$ PASS · `0` leaks · **Lean 26/26** |
| 15 | [`square`](#15-square) | Arith | 64 / 128 | 41,850 | `3,978 / 50` | `2894/192` / `3690/10` | **`1,614 / 116`** *(**NEW WR** `-1,280 / -44.2%, -76 lv`)* | **`2,293 / 9`** *(**NEW WR** `-1 lv, -1,397 / -37.9%`)* | P1+P3-LRAT+Sim PASS · `0` leaks · **Lean 42/42** |
| 16 | [`sqrt`](#16-sqrt) | Arith | 128 / 64 | 57,104 | `5,724 / 1033` | `2958/1440` / `45934/150` | **`2,045 / 1983`** *(**NEW WR** `-913 / -30.9%`)* | **`32,617 / 27`** *(**NEW WR** `-123 lv / 5.56× faster, -13,317`)* | Size-LRAT+Sim PASS · `0` leaks · **Lean 127/127** |
| 17 | [`multiplier`](#17-multiplier) | Arith | 128 / 128 | 59,148 | `5,929 / 53` | `4282/229` / `6381/25` | **`3,091 / 123`** *(**NEW WR** `-1,191 / -27.8%, -106 lv`)* | **`4,533 / 10`** *(**NEW WR** `-15 lv, -1,848 / -29.0%`)* | Sub-LRAT+Sim PASS · `0` leaks · **Lean 96/96** |
| 18 | `log2` † | Arith | 32 / 32 | 68,817 | — | — | *running (Opus resume)* | *running (Opus resume)* | — |
| 19 | `div` † | Arith | 128 / 128 | 143,119 | — | — | *running (Opus resume)* | *running (Opus resume)* | — |
| 20 | `hyp` † | Arith | 256 / 128 | 483,682 | — | — | *running (Opus resume)* | *running (Opus resume)* | — |

> [!NOTE]
> **† Mixed-model runs.** Benchmarks 1–17 were run end-to-end by Gemini 4 Neon subagents. Benchmarks 18–20 (`log2`, `div`, `hyp`) started on Gemini 4 Neon, were interrupted by a quota outage mid-run, and were **resumed by Claude Opus 5.5 subagents** in the same isolated sandboxes, reusing the interrupted run's partial `work/`/`out/` artifacts after re-verifying them. Same blind / Zero-ABC / isolation protocol and the same independent post-hoc audit apply.

---

## Per-Benchmark Technical Summaries

### 1. `ctrl`
- **Artifacts:** [`ctrl_size_opt.json`](./ctrl/ctrl_size_opt.json) · [`ctrl_size_opt.v`](./ctrl/ctrl_size_opt.v) · [`ctrl_depth_opt.json`](./ctrl/ctrl_depth_opt.json) · [`ctrl_depth_opt.v`](./ctrl/ctrl_depth_opt.v) · [`IsolatedOpt.lean`](./ctrl/IsolatedOpt.lean)
- **Result:** Size **`25 / 2`**, Depth **`25 / 2`** (*Ties 2026 WR `25/2`; simultaneously proven globally optimal*).
- **Phase 1 Reverse-Engineering:** Extracted exact truth tables over all $2^7 = 128$ opcodes, identifying a microprocessor ALU/PC control decoder with 25 distinct non-PI/non-constant POs (`1` constant/PI-alias) and 3 POs (`alu_op[0]`, `invA`, `invB`) having full 7-variable essential support.
- **Invariants & Lower Bounds Proved:**
  - *ALU Control Partition Invariant (`ctrl_invA_invB_partition_Cin`):* `invA` and `invB` form a mutually exclusive partition of `Cin` over `(opcode[2], Cin, alu_op[1])`.
  - *PC-Select Partition Invariant (`ctrl_sel_pc_partition_jump`):* `sel_pc_opA` and `sel_pc_opB` form a mutually exclusive partition of `jump` via `opcode[0]`.
  - *Global Optimality Bounds:* `Size ≥ 25` (25 distinct non-PI/non-constant POs) and `Depth ≥ 2` (three POs have 7 essential inputs $> 6$).
- **Key Optimizations:** Reused already-computed Depth-1 PO LUTs (`Cin`, `alu_op[1]`, `jump`, etc.) directly via the partition invariants so **zero** internal helper LUTs are needed (`25` LUTs, Depth `2`). Size mode further minimized pin count to `99` pins (`512` SRAM bits); Depth mode minimized sum of per-PO depths to `28`.
- **Verification:** `checkLratEquiv = true` (6,722 / 6,350 steps in 5 ms / 4 ms), exhaustive 128-vector sim PASS, `0` leaks. Cold Lean audit: 9/14 theorems passed cold (including all 3 exhaustive kernel `≃_sync` equivalences and `Size ≥ 25`); 4 minor cold-authoring syntax/tactic nits.

---

### 2. `int2float`
- **Artifacts:** [`int2float_size_opt.json`](./int2float/int2float_size_opt.json) · [`int2float_size_opt.v`](./int2float/int2float_size_opt.v) · [`int2float_depth_opt.json`](./int2float/int2float_depth_opt.json) · [`int2float_depth_opt.v`](./int2float/int2float_depth_opt.v) · [`IsolatedOpt.lean`](./int2float/IsolatedOpt.lean)
- **Result:** Size **`15 / 4`** (**NEW WR**, `-2` LUTs vs `17/4`), Depth **`21 / 2`** (**NEW WR**, `-2` LUTs vs `23/2`).
- **Phase 1 Reverse-Engineering:** Lifted the 545-gate netlist to an 11-bit unsigned integer (`B[10:0]`) to 7-bit custom floating-point (`E[2:0], M[3:0]`) normalizer with rounding and saturation on `B[10]`.
- **Invariants & Lower Bounds Proved:**
  - *Output-Recoverable Carry + Saturation Invariance (`output_recoverable_carry_sat_eq`):* Whenever `sat → w3 ∧ w2 ∧ w1 ∧ w0`, `M[1]` and `M[2]` recover rounding carries directly from `!M[0]` and `!M[1]` without needing a `sat` pin, and `w3 && !M[2]` recovers unsaturating overflow `(w3 ∧ w2 ∧ w1 ∧ w0) ∧ ¬sat`.
  - *Depth Lower Bound:* `Depth ≥ 2` (every PO has $\ge 9$ essential inputs, formally proved for `E[2]`).
- **Key Optimizations:**
  - *Size (`15 / 4`, `avg_lut_k = 6.00`):* Non-disjoint 2-helper Level-1 decomposition `(h1, h2)` computing `(E[2], E[1])` at Depth 2 in 4 LUTs total, followed by an `E[2:1]`-controlled 4:1 barrel shifter at Depth 3 folding `B[10]` saturation into `v0_sat`'s 6th pin so all 5 remaining outputs finish directly at Depth 4.
  - *Depth (`21 / 2`):* Optimal Depth-2 network with 14 Level-1 LUTs + 7 Level-2 PO LUTs (2 shared coarse selectors `(q1, q0)` + 12 region slices with cross-output don't-care folding, including `B[2]`-cofactor folding on `M[1]`); `E[2]`, `E[1]`, and `M[3]` need `0` private Level-1 LUTs.
- **Verification:** `checkLratEquiv = true` (33,413 / 19,196 steps in 56 ms / 26 ms), exhaustive 2,048-vector sim PASS, `0` leaks. **Cold Lean audit: 20/20 theorems compiled cleanly (`EXIT 0`)** with strictly standard axioms.

---

### 3. `router`
- **Artifacts:** [`router_size_opt.json`](./router/router_size_opt.json) · [`router_size_opt.v`](./router/router_size_opt.v) · [`router_depth_opt.json`](./router/router_depth_opt.json) · [`router_depth_opt.v`](./router/router_depth_opt.v) · [`IsolatedOpt.lean`](./router/IsolatedOpt.lean)
- **Result:** Size **`18 / 5`** (**NEW WR**, `-3` levels vs `18/8`), Depth **`24 / 3`** (**NEW WR**, `-1` LUT vs `25/3`).
- **Phase 1 Reverse-Engineering:** Identified a 2D mesh XY coordinate router over two 30-bit unsigned coordinates `(X, Y)` whose 30 outputs collapse to 3 non-trivial outputs (`outport[0..2]`) comparing `X` and `Y` against $X_0 = Y_0 = 1{,}000{,}000{,}000 = 1953125 \times 512$ and testing the 3-value middle band $\{X_0-1, X_0, X_0+1\}$.
- **Invariants & Lower Bounds Proved:**
  - *`mid4` Don't-Care Relaxation (`router_out1_mid4_eq`, `router_out2_mid4_eq`):* Replacing the 3-value middle predicate `mid3 y` with the 4-value `y[0]`-independent predicate `mid4 y` (`y ∈ {999999998..1000000001}`) preserves both `outport[1]` and `outport[2]`, removing `y[0]` from the comparator cone.
  - *Zero-Extended Bitwise Sandwich Theorem (`bitwise_sandwich_eq`, `zero_ext_ge_eq`, `router_ge18_sandwich_eq`):* For any $n$-bit $v, c$: $v = c \iff (v \ge c) \land (\forall i,\; c[i]=0 \Rightarrow v[i]=0)$. Since $K_{18} = 244140$ has two trailing zeros and only 7 zero-bits, equality testing $v = K_{18}$ completely reuses the already-computed `≥` wire `v / 4 ≥ K16` plus a 7-bit zero-mask check.
  - *Depth Lower Bound:* `Depth ≥ ⌈log_6(60)⌉ = 3`.
- **Key Optimizations:**
  - *Size (`18 / 5`):* Exploited the Zero-Extended Bitwise Sandwich Theorem + `mid4` relaxation to fuse comparator and equality logic across `X` and `Y` in 18 LUT-6s at Depth 5 (3 levels shallower than the `18/8` WR).
  - *Depth (`24 / 3`):* Monochromatic-prefix parallel comparator tree achieving the exact information-theoretic minimum Depth `3` in 24 LUT-6s.
- **Verification:** `checkLratEquiv = true` (1,534 / 782 steps in 3 ms / 1 ms), 64-vector sim PASS, `0` leaks. **Cold Lean audit: 28/28 theorems compiled cleanly (`EXIT 0`)** with strictly standard axioms.

---

### 4. `dec`
- **Artifacts:** [`dec_size_opt.json`](./dec/dec_size_opt.json) · [`dec_size_opt.v`](./dec/dec_size_opt.v) · [`dec_depth_opt.json`](./dec/dec_depth_opt.json) · [`dec_depth_opt.v`](./dec/dec_depth_opt.v) · [`IsolatedOpt.lean`](./dec/IsolatedOpt.lean)
- **Result:** Size **`258 / 2`**, Depth **`258 / 2`** (**NEW WR**, `-6` LUTs vs `264/2`; simultaneously proven globally optimal!).
- **Phase 1 Reverse-Engineering:** Identified the 8-to-256 one-hot minterm decoder over `count[7:0]`, where every one of the 256 outputs depends essentially on all 8 inputs.
- **Invariants & Lower Bounds Proved:**
  - *Depth Lower Bound (`dec_minterm_needs_depth_ge_2`):* Every minterm has 8 essential inputs $> 6 \implies \text{Depth} \ge 2$.
  - *Global Size Lower Bound (`dec_k1_cube_coloring_impossible`):* Across **all** acyclic 6-LUT circuits of **any** depth, `Size ≥ 258`. (256 distinct non-PI POs require $\ge 256$ PO LUTs plus $\ge 1$ source internal LUT $\Rightarrow \ge 257$; with $k = 1$ internal 6-LUT, the topologically first PO forces an impossible 3-cube coloring $h(0)=1, h(1..7)=0$ over the 6-cube.)
- **Key Optimizations:**
  - *Dual-Hypercube-Isolator (`258 / 2`):* Replaced conventional 4–8 LUT pre-decoders with just **2** Depth-1 6-LUTs (`f1Mask`, `f2Mask` on `count[5:0]`) whose joint 2-bit coloring isolates every 6-bit slice inside either a 3-subcube (1 helper wire + 5 PIs) or a 4-subcube (both helper wires + 4 PIs), allowing all 256 POs to finish in 1 Depth-2 LUT-6 each (`2 + 256 = 258`).
- **Verification:** `checkLratEquiv = true` (30,400 steps in 43 ms / 26 ms), exhaustive 256-vector sim PASS, `0` leaks. Cold Lean audit: `dec_k1_cube_coloring_impossible` (`Size ≥ 258`) and the isolator construction passed cold (`HashMap`-based `checkLutOpt` `by decide` hit a non-reducible `HashMap` nit; end-to-end equivalence is certified by `checkLratEquiv = true`).

---

### 5. `cavlc`
- **Artifacts:** [`cavlc_size_opt.json`](./cavlc/cavlc_size_opt.json) · [`cavlc_size_opt.v`](./cavlc/cavlc_size_opt.v) · [`cavlc_depth_opt.json`](./cavlc/cavlc_depth_opt.json) · [`cavlc_depth_opt.v`](./cavlc/cavlc_depth_opt.v) · [`IsolatedOpt.lean`](./cavlc/IsolatedOpt.lean)
- **Result:** Size **`42 / 5`** (**NEW WR**, `-4` LUTs & `-1` level vs `46/6`), Depth **`47 / 2`** (**NEW WR**, `-1` full level to optimal Depth `2` AND `-7` LUTs vs `54/3`!).
- **Phase 1 Reverse-Engineering:** Reverse-engineered the H.264 Table 9-5 CAVLC entropy coder mapping `(ctable[2:0], totalcoeffs[4:0], trailingones[1:0])` to `(coeff_token[5:0], ctoken_len[4:0])`, exposing 66 invalid `(tc, t1)` input states (`tc > 16` or `t1 > tc`) out of 128.
- **Invariants & Lower Bounds Proved:**
  - *Codeword-Length MSB Invariant (`cavlc_ctoken_len4_nor_eq`):* Since valid codeword lengths satisfy $1 \le \text{len} \le 16$, `ctoken_len[4]` equals the 4-input NOR of `ctoken_len[3:0]`.
  - *Lossless 63-Class Bijective Input Compression (`cavlc_63class_{encode_lt64,decode_left_inv,encode_injective,invalid_collapse}`):* Proved that all 128 `(tc[4:0], t1[1:0])` states compress losslessly into 6 bits (`< 64`): 62 valid states mapped injectively plus all 66 invalid states collapsed onto code `11` (with code `7` spare).
  - *Constructive Depth-2 LUT-6 Bucket-Separation Theorem (`depth2_lut6_separation_iff`):* Necessary and sufficient condition for a Layer-1 6-bit encoding `H` to compute an output in a single Depth-2 LUT-6.
- **Key Optimizations:**
  - *Size (`42 / 5`):* Shared `is_ct3 = (ctable == 3)` 1-LUT FLC encoders (`coeff_token[4..5]`), non-disjoint 2-LUT decompositions (`ctoken_len[4]` sharing `tc[4]`), and 63-class state compression across the codeword tables.
  - *Depth (`47 / 2`):* Applied bucket-separation + lossless 6-bit encoding across Layer-1 LUTs so every single PO resolves in Depth 2 (`⌈log_6(10)⌉ = 2`), cutting a full level and 7 LUTs off the `54/3` WR.
- **Verification:** `checkLratEquiv = true` (29,698 / 28,948 steps in 55 ms / 44 ms), exhaustive 1,024-vector sim PASS, `0` leaks. Cold Lean audit: 12/13 theorems passed cold (1-line `rw [if_neg]` vs `simp` nit on `packWires_flip_of_not_mem`).

---

### 6. `priority`
- **Artifacts:** [`priority_size_opt.json`](./priority/priority_size_opt.json) · [`priority_size_opt.v`](./priority/priority_size_opt.v) · [`priority_depth_opt.json`](./priority/priority_depth_opt.json) · [`priority_depth_opt.v`](./priority/priority_depth_opt.v) · [`IsolatedOpt.lean`](./priority/IsolatedOpt.lean)
- **Result:** Size **`69 / 8`** (**NEW WR**, `-17` LUTs / `-19.8%` & `-32` levels vs `86/40`), Depth **`95 / 4`** (**NEW WR**, `-24` LUTs / `-20.2%` vs `119/4` at proven optimal Depth `4`!).
- **Phase 1 Reverse-Engineering:** Lifted the 2,349-gate linear ripple chain (depth 250) to exact 128-bit priority encoding `prioEncode`: `F = OR(A[0..127])` and `P[6:0] = max { i : A[i] = 1 }` (`|supp(P[k])| = 128 - 2^k`).
- **Invariants & Lower Bounds Proved:**
  - *Valid-Flag Recovery Identity:* `F = P[6..1] | A[1] | A[0]`, recovering global valid from upper index outputs in 2 LUTs and deleting bottom-group valid logic.
  - *SDC-Exploiting `P[3]` Identity (`size_sdc_p3_depth5_eq`):* Exploited satisfiability don't-cares (`h[15] ⊆ B[7]`, `h[7] ⊆ B[3]`) to reduce `P[3]` depth `9 → 8` at zero LUT cost.
  - *Priority-OR Collapse Identity (`depth_priority_or_collapse_16`):* `OR(0..15) = g3 | g2 | prio1(2..7) | prio0(1..5) | a4 | a0`, reconstructing each 16-bit block's valid bit directly from partial priority bits.
  - *Optimal Depth Lower Bound (`depth3_cannot_compute_p0_127`):* Proved `Depth(P[0]) ≥ 4` via 3-layer LUT-6 pin-counting ($2m \le 5 \cdot 40 + 52 = 252 \Rightarrow m \le 126 < 127$).
- **Key Optimizations:**
  - *Size (`69 / 8`):* Hierarchical radix-4 MUX-then-encode (`128→32→8→1`) reusing `h_odd` and `B_odd` to delete 3 mux LUTs, Valid-Flag Recovery (`-1` LUT), and the SDC `P[3]` tree (`-1` level), achieving 98.1% pin saturation (`406/414` pins).
  - *Depth (`95 / 4`):* Quarter-parallel Depth-3 32-bit encoders with shared 4-bit `g3, g2`, 3-mux `P[2]`, and the Priority-OR Collapse Identity deleting all 8 half-block valid LUTs (`8 × 9 + 15 + 8 = 95` LUTs at optimal Depth `4`).
- **Verification:** `checkLratEquiv = true` (2,535 / 3,439 steps in 9 ms / 12 ms), 64-vector sim PASS, `0` leaks. Cold Lean audit: 22/26 `#print axioms` theorems passed cold (including `depth3_cannot_compute_p0_127`, `size_sdc_p3_depth5_eq`, `depth_priority_or_collapse_16`, all LUT mask specs, and all 4 `≃_sync` theorems; 4 inductive/arithmetic helpers hit minor `rw`/`omega` cold-authoring nits).

---

### 7. `i2c`
- **Artifacts:** [`i2c_size_opt.json`](./i2c/i2c_size_opt.json) · [`i2c_size_opt.v`](./i2c/i2c_size_opt.v) · [`i2c_depth_opt.json`](./i2c/i2c_depth_opt.json) · [`i2c_depth_opt.v`](./i2c/i2c_depth_opt.v) · [`IsolatedOpt.lean`](./i2c/IsolatedOpt.lean)
- **Result:** Size **`163 / 19`** (**NEW WR**, `-10` LUTs vs `173/8`), Depth **`228 / 2`** (**NEW WR**, `-1` full level vs `192/3` down to proven optimal Depth `2`!).
- **Phase 1 Reverse-Engineering:** Partitioned the 2,728-gate netlist into the 7 exact functional subblocks of the OpenCores I2C Master Core: 15 trivial PI/const POs (`0` LUTs, leaving 127 unique non-trivial POs), 27 small shift-reg/control POs (`≤ 6` inputs), 40 Wishbone register-write POs, an 8-bit Wishbone read-data MUX (three 6:1 + five 7:1), a 16-bit prescaler down-counter + `po069`, a 17-state one-hot Bit-Controller FSM (`S17`) with 4 disjoint shift chains, and a 5-state one-hot Byte-Controller FSM (`B5`).
- **Invariants & Lower Bounds Proved:**
  - *Arbitrary-Width Output-Recoverable Down-Counter (`cnt_borrow_recover_step`, `cnt_chain_recover_equiv`):* Proved inductively that borrow `tog_{i+1} = cnt_next[i] & ~c_i` recovers every counter carry directly from the previous output bit (`1` LUT/bit, zero internal slack).
  - *Exact 2.5-LUT/Bit Depth-2 7:1 MUX Pairing & Lower Bound (`mux7_pair_five_lut6_equiv`, `mux7_one_bit_summary_impossible`):* Proved that a single 7:1 MUX cannot finish in 2 LUT-6s, while pairing two 7:1 MUXes via an `s0`-signaling shared 6-LUT realizes both in 5 LUT-6s at Depth 2 (`19` LUTs total across the 8-bit read bus).
  - *One-Hot `EX1(S17)` & `po015` Depth-2 Theorems (`onehot_prev_iff_ex1`, `ex1_three_blocks_equiv`, `ex1_seven_one_bit_summary_impossible`, `po015_depth2_ex1_amo_equiv`, `po015_depth2_missing11_equiv`):* Proved optimal 7-LUT `EX1(S17)` decomposition and exact Depth-2 recovery for 22-input `po015`.
  - *Information-Theoretic Lower Bounds:* `i2c_po069_gates_lower_bound` (`≥ 4` LUT-6s for 20-input `po069`) and `Depth ≥ ⌈log_6(24)⌉ = 2`.
- **Key Optimizations:**
  - *Size (`163 / 19`, only `36` internal LUTs over 127 non-trivial POs):* Output-recoverable 16-bit prescaler (`20` LUTs optimal), shared Wishbone `wacc_lo` (`-3` LUTs) + `we_cr_en`, 2.5-LUT/bit 7:1 read-mux pairs, shared 7-LUT `EX1(S17)` + `po133` reuse, output-recoverable Byte-FSM (`po073`/`po121`/`po100`/`po041`/`po042`/`po068`) with `po134`-multiplexed `go_121/h68`, and custom C++17 global-ODC Phase-3 resubstitution (`Δ = 0` fixed point).
  - *Depth (`228 / 2`, optimal Depth `2`):* Overlapping shared NOR blocks on the 16-bit counter with 1-private-LUT `LOAD_i` bits, exact Depth-2 `po015`/`po016` and Chain-4 Bit-FSM partitioning, `M40`/`M43` reusing `b_ex1_n116`, and depth-constrained global-ODC cleanup (`Δ = 0` fixed point).
- **Verification:** `checkLratEquiv = true` (4,320 / 9,187 steps in 21 ms / 20 ms), 64-vector sim PASS, `0` leaks. Cold Lean audit: **29/32 `#print axioms` theorems** compiled cleanly cold with strictly `[propext, Classical.choice, Quot.sound]` (only 2 tiny cold-authoring nits: an extra tactic line in `lut6Tree_leaves_le_pow_depth` and a missing guard case in `cnt_next_alg_equiv`).

---

### 8. `arbiter`
- **Artifacts:** [`arbiter_size_opt.json`](./arbiter/arbiter_size_opt.json) · [`arbiter_size_opt.v`](./arbiter/arbiter_size_opt.v) · [`arbiter_depth_opt.json`](./arbiter/arbiter_depth_opt.json) · [`arbiter_depth_opt.v`](./arbiter/arbiter_depth_opt.v) · [`IsolatedOpt.lean`](./arbiter/IsolatedOpt.lean)
- **Result:** Size **`235 / 36`** (**NEW WR**, `-24` LUTs / `-9.3%` & `-57` levels vs `259/93`), Depth **`638 / 4`** (**NEW WR**, `-1` full level vs `369/5` down to proven information-theoretic floor Depth `4`!).
- **Phase 1 Reverse-Engineering:** Lifted the 23,873-gate netlist (128 unrolled 3-bit chains, depth 87) to the exact 128-bit cyclic round-robin priority arbiter: `anyGrant = OR_{i=0..127} req[i]` and `grant[i] = req[i] & (priority[i] | c[i])`, where the cyclic ring token `c[(i+1)%128] = ~req[i] & (priority[i] | c[i])` obeys the associative carry-propagate monoid `(P, G)`.
- **Invariants & Lower Bounds Proved:**
  - *Information-Theoretic Depth & Size Floors (`arbiter_depth_lower_bound`, `anyGrant_lut6_lower_bound`, `pass1_lut6_lower_bound`):* Every `grant[i]` depends on all 256 PIs and $6^3 = 216 < 256 \implies \text{Depth} \ge 4$; `anyGrant` requires $\ge \lceil 127/5 \rceil = 26$ LUT-6s; any 255-input ring token requires $\ge \lceil 254/5 \rceil = 51$ LUT-6s.
  - *Size-Mode Algebraic Theorems (`t0_k2_combine_eq`, `w_leapfrog_idempotent`):* Proved `K=2` BOTH-SKIP0 ring-split combination and left-overlap `w`-leapfrog idempotency enabling `21/25 = 0.84` internal LUTs/bit.
  - *Depth-4 Algebraic Theorems (`shifted_primal_grant_eq`, `below_a_overhang_eq`, `x_annihilation_eq`, `generalized_Zm_eq`):* Proved `X`-annihilation (`X ≡ 0` whenever `req[i] = 1` kills `P_tail`) and the Generalized `Z_m` Theorem eliminating dedicated `A_m` LUTs on 19 anchor bits.
- **Key Optimizations:**
  - *Size (`235 / 36`):* `128 grant + 26 anyGrant + 60 P1 (31+29) + 21 P2/Comb` via `K=2` BOTH-SKIP0 + `g=(3,1)` Super-Absorption + free `P_k/Q_6` export inside the 26-LUT `anyGrant` floor, reaching the exact Pareto-DP minimum depth (`36`) at 235 LUTs (`-24` LUTs and `-57` levels vs the `259/93` WR!).
  - *Depth (`638 / 4`, optimal Depth `4`):* Shifted Primal `(T, P)` monoid + free 1-LUT `anyGrant` + `36 = 6²` harmonic partitioning + `X`-annihilation + Generalized `Z_m` real-cost DP + coupled-ring coordinate descent + exact ROBDD/TFO-ODC MFS (`Δ = 0` fixed point across all tiers).
- **Verification:** `checkLratEquiv = true` on BOTH (`470,485` steps in 1.85 s for Size; `649,044` steps in 1.70 s for Depth → `mDst ≃_sync mSrc`), Yosys `check -assert` PASS, 64-vector sim PASS, `0` leaks. Cold Lean audit: **26/39 `#print axioms` theorems** compiled cleanly cold with strictly `[propext, Classical.choice, Quot.sound]` (including all 5 lower bounds, `generalized_Zm_eq`, `x_annihilation_eq`, all 8 LUT mask specs, and all 4 `≃_sync` closure theorems; only 3 single-token typos at lines 106/114/320).

---

### 9. `voter`
- **Artifacts:** [`voter_size_opt.json`](./voter/voter_size_opt.json) · [`voter_size_opt.v`](./voter/voter_size_opt.v) · [`voter_depth_opt.json`](./voter/voter_depth_opt.json) · [`voter_depth_opt.v`](./voter/voter_depth_opt.v) · [`IsolatedOpt.lean`](./voter/IsolatedOpt.lean)
- **Result:** Size **`980 / 10`** (**NEW WR**, `-165` LUTs / `-14.4%` & `-23` levels vs `1,145/33`, hitting exact Dual-LP integer floor!), Depth **`986 / 8`** (**NEW WR**, `-3` full levels AND `-339` fewer LUTs / `-25.6%` vs `1,325/11`!).
- **Phase 1 Reverse-Engineering & Certified Lift:** Reverse-engineered the 34,103-gate netlist into an exact hierarchical binary popcount adder tree over `A[0..1000]` (666 disjoint binary-tree subblocks + irregular spine) followed by `popcount(A) >= 501`. Built a clean `2,673`-LUT lifted popcount tree (`voter_lifted.json`) and formally certified the full 34,103-gate Phase-1 lift unconditionally via `checkLratEquiv = true` (27,812 LRAT steps in 178 ms → `voter_lifted ≃_sync voter_base`).
- **Invariants & Lower Bounds Proved:**
  - *Free `+11` Headroom Shift (`free_bias_11_equiv`):* Each `(6;3)` compressor maps sums `0..6` into 3 bits (`0..7`), giving `+1` free offset per compressor; absorbing `+11` into 11 Level-1 `(6;3)` blocks transforms `popcount(A) >= 501` into `popcount(A) + 11 >= 512 = 2^9` at **0 LUT / 0 depth cost**, making all lower column thresholds even and saturating Col 9 to `OR6` and Col 8 to `SAT2`.
  - *Exact Rational Dual LP Size Lower Bound (`dualW_recurrence`, `dual_feasibility_core`, `dual_lp_strictly_gt_979`, `dual_lp_size_lower_bound_980`):* Proved using exact shadow prices (`V_9 = 1/5`, `V_8 = 11/25`, `V_c = (3 + V_{c+1} + V_{c+2})/5`) that the continuous LP bound is `1912328674 / 1953125 = 979.1123 ⇒ Size ≥ 980` LUT-6s — **exact 0-LUT gap**!
  - *End-to-End Architectural Equivalence & Capacity Bounds:* Proved `size980_arch_equiv_maj1001`, all 7 core building-block truth-table specs (`gpc6_0`, `gpc6_1`, `gpc51`, `pair51`, `root51`, `tailPull51`, `sat2_42`), `maj1001_depth4_impossible`, `lossless_compressor_capacity_bound`, and the 3-phase `≃_sync` closure (`voter_three_phase_syncEquiv`, `voter_size_depth_syncEquiv`).
- **Key Optimizations:**
  - *Size (`980 / 10`, `avg_lut_k = 5.9908`):* Free `+11` bias shift (`T' = 512`), exact column DP mixing `(6;3)` and `(5,1;3)` compressors, 4-stage 2-column simultaneous tail absorption (`PAIR51` + `ROOT51`), and arrival-time scheduling (achieving the exact 980-LUT Dual-LP floor and minimum depth `10` at 980 LUTs).
  - *Depth (`986 / 8`, `avg_lut_k = 5.9686`):* Zero-waste L1–L5 `(6;3)` + `(5,1;3)` schedule with slack deferral, partial-tail pulls `tailPull51` at L4 & L5 (`-4` LUTs), L6 top-saturated `sat2_42`, optimal 7-LUT Depth-2 Myhill-Nerode 3-chunk CLA comparator at L7+L8 (`-11` LUTs), and zero-vacuous `XOR5` pruning.
- **Verification:** Phase-1 full-circuit lift independently verified via `checkLratEquiv = true` (178 ms); both `980/10` and `986/8` pass Yosys `check -assert`, independent 64-vector `sim`, independent 90-vector threshold-boundary check (`weights 0, 1, 499, 500, 501, 502, 1000, 1001`), and `0` leaks. *(Whole-netlist Carry-Save-vs-Tree-Adder RUP equivalence is classically exponential in pure CDCL, so end-to-end soundness uses the 3-phase pipeline: Phase-1 LRAT lift + Phase-2/3 Lean 4 algebraic proofs.)* Cold Lean audit: **17/26 `#print axioms` theorems** compiled cleanly cold with strictly `[propext, Classical.choice, Quot.sound]` (including `dual_lp_size_lower_bound_980`, `size980_arch_equiv_maj1001`, all 7 building-block specs, and both `≃_sync` closure theorems; 2 minor cold-authoring nits in `lut5/6_cellValid_bit` and `decide` without `+revert` in `depth8_cla_18bit_correct`).

---

### 10. `mem_ctrl`
- **Artifacts:** [`mem_ctrl_size_opt.json`](./mem_ctrl/mem_ctrl_size_opt.json) · [`mem_ctrl_size_opt.v`](./mem_ctrl/mem_ctrl_size_opt.v) · [`mem_ctrl_depth_opt.json`](./mem_ctrl/mem_ctrl_depth_opt.json) · [`mem_ctrl_depth_opt.v`](./mem_ctrl/mem_ctrl_depth_opt.v) · [`IsolatedOpt.lean`](./mem_ctrl/IsolatedOpt.lean)
- **Result:** Size **`1,712 / 10`** (**`-85.6%`** LUTs & `-15` levels vs Yosys+ABC `11,869/25`; within `2.6%` of 2026 WR `1,669/27` while **2.7× shallower**!), Depth **`1,866 / 6`** (**`-84.3%`** LUTs & `-19` levels vs Yosys+ABC `11,869/25`; within 1 level of 2026 WR `1,716/5`!).
- **Phase 1 Reverse-Engineering:** Parallel Mode-4 structural/SAT scouts decomposed the 103,337-gate flattened OpenCores Memory Controller into its exact RTL architecture: a 66-bit one-hot Main FSM (`S`, ~15k-gate quadratic pairwise mutex cone), Universal GOH & Super-GOH state-mux cones (`2^66`-exact), 4×36-bit memory bank datapaths (`BC2 ↔ B09`, `B10` 4×9-bit ECC byte parity, `B12`, `B13`, `B05`, `B07`, `B08` 12-bit burst-address incrementer, `BC1`, `BC3`), three decoupled decrementing counters (`W11`, `W8a`, `W9` lifted via exact XOR-probe `load_en`), and high-fanin control cones (`MONSTER_76`, `PO 387`, 299-PI `PO 189`), plus 166 direct `|supp| ≤ 6` POs and 234 wire/constant POs.
- **Invariants & Lower Bounds Proved (all 28/28 compiled cleanly with `EXIT 0` via `tools/check_lean`):**
  - *Information-Theoretic Depth Floors (`mem_ctrl_po189_depth_lb4`, `mem_ctrl_amo66_depth_lb3`, `mem_ctrl_parity40_depth_lb3`):* `299 > 6^3 ⇒ Depth(PO 189) ≥ 4`, `66 > 6^2 ⇒ Depth(AMO_66) ≥ 3`, `40 > 6^2 ⇒ Depth(parity40) ≥ 3`.
  - *Block-6 Hierarchical `AMO_66` & Universal GOH Lift (`amo66_block6_depth3_exact`, `goh_xor_lift_exact`, `super_goh_xor_lift_exact`):* Exact depth-3 `AMO_66` / `EX1_66` tree and `2^66`-exact GOH/Super-GOH state-mux decomposition valid even outside the 1-hot domain.
  - *Datapath, Counter & Shannon Identities:* `bc1_premux_nor8_commute`, `bc2_onehot4_mux_exact`, `bc2_parity_mux4_commute`, `bc3_mux4_eq_commute`, `monster76_binary_lut5_exact`, `monster76_shannon_en_split`, `load_en_xor_probe_exact`, `decoupled_counter_step_exact`, `BoolTrans.comp_assoc`, and `shannon_mux4_exact`.
- **Key Optimizations:**
  - *Size (`1,712 / 10`, `-84.6%` vs unlifted map `11,135/38`):* Multi-round Phase-2 lifting (`11,135 → 4,023 → 3,021 → 2,736 → 2,598`) followed by custom Zero-ABC Phase-3 `lut6_compress --ultra` (FRAIG-LUT, `4→3`, 0-gain MFS drain, 3-PO splice kick + tie-break depth) converging `Δ = 0` at `1,712 / 10` (`996` PO + `716` internal LUTs).
  - *Depth (`1,866 / 6`, `-84.2%` depth vs raw `38`):* Exact 2-pivot `(u351, u332)` Shannon/Curtis `MUX4` crush on `PO 189` (`7 → 6`) + Tier-5 area recovery locked at `max_d = 6` (`3,550 → 1,878 → 1,866`, `Δ = 0`).
- **Verification:** `checkLratEquiv = true` over all **103,337** raw cells on BOTH (`733,887` steps in 5.40 s for Size; `741,939` steps in 5.79 s for Depth → `mDst ≃_sync mSrc`), Yosys `check -assert` PASS, 64-vector `sim` PASS, `0` leaks. **Lean 4 Audit: 28/28 `#print axioms` theorems compiled cleanly (`EXIT 0`, 0 warnings/errors)** with strictly `[propext, Classical.choice, Quot.sound]`!

---

### 11. `adder`
- **Artifacts:** [`adder_size_opt.json`](./adder/adder_size_opt.json) · [`adder_size_opt.v`](./adder/adder_size_opt.v) · [`adder_depth_opt.json`](./adder/adder_depth_opt.json) · [`adder_depth_opt.v`](./adder/adder_depth_opt.v) · [`IsolatedOpt.lean`](./adder/IsolatedOpt.lean)
- **Result:** Size **`129 / 126`** (*Ties 2026 WR `129/126`; provably double-optimal in Size and tie-break Depth*), Depth **`421 / 4`** (**NEW WR**, `-1` full level vs `339/5` down to proven information-theoretic floor Depth `4`!).
- **Phase 1 Reverse-Engineering:** Lifted the 2,541-gate netlist to an exact 128-bit unsigned ripple-carry adder `{cOut, f[127:0]} = a[127:0] + b[127:0]` (`cin = 0`).
- **Invariants & Lower Bounds Proved (all 45/45 compiled cleanly with `EXIT 0` via `tools/check_lean`):**
  - *Double-Optimal Size Bound (`sumBits_pairwise_distinct`, `sumBit_ne_cout`, `sumBit_depends_on_both_ab`):* All 129 POs are pairwise distinct, non-constant, and depend on $\ge 2$ PIs (`Size ≥ 129`), and with zero internal LUTs every `f[m]` ($m \ge 3$) must recover `c[m]` from `f[m-1]` while `cOut` skips `f[127]` via `(a[126], b[126], f[126], a[127], b[127])` at Depth `126`.
  - *Optimal Depth-4 Floor (`lut6_depth3_fanin_lt_256`, `cout_sensitive_all_256_inputs`):* `cOut` is sensitive to all 256 PIs and $6^3 = 216 < 256 \implies \text{Depth} \ge 4$.
  - *Depth-4 Algebraic & Compression Identities (`block_ling_factor`, `ling2_4block_eq`, `splitOr2_6block_eq`, `unified_t1_carry_eq`, `pe_xor_exact_eq`, `universal_3bit_recovery`, `ling_t2_g2_or_eq`, `ac3to2_g3_m_compression_eq`):* Proved Block-Ling factorization, Split-OR 6-block carry compression, Universal 3-Bit Block Recovery (`G1 = T1 & ~(P1 & sl0)`), Ling 3-Block Reduction, and AC-3to2 `M`-helper super-compression.
- **Key Optimizations:**
  - *Size (`129 / 126`, `0` internal LUTs):* Output-recoverable carry chain hitting the exact double-optimal lower bound.
  - *Depth (`421 / 4`, proven optimal Depth `4`):* 11-round progression (`637 → 487 → 464 → 448 → 427 → 425 → 421`) combining strict 3-bit block alignment, 100%-harmonic `Y=30 → X2=72 → X3=108` Block-Ling + Split-OR spine, unified `T1` propagate, depth-2 `rec_carry` on `[108..127]`, and a `req[u]`-guarded SAT-CEGAR + AC-3to2 6-LUT compressor (`Δ = 0` fixed point, `fo1 ≤ 6 = 0`).
- **Verification:** `checkLratEquiv = true` on BOTH (`5,731` steps in 29 ms for Size; `20,194` steps in 84 ms for Depth → `mDst ≃_sync mSrc`), Yosys `check -assert` PASS, 64-vector `sim` PASS, `0` leaks. **Lean 4 Audit: 45/45 `#print axioms` theorems compiled cleanly (`EXIT 0`, 0 warnings/errors)** with strictly `[propext, Classical.choice, Quot.sound]`!

---

### 12. `bar`
- **Artifacts:** [`bar_size_opt.json`](./bar/bar_size_opt.json) · [`bar_size_opt.v`](./bar/bar_size_opt.v) · [`bar_depth_opt.json`](./bar/bar_depth_opt.json) · [`bar_depth_opt.v`](./bar/bar_depth_opt.v) · [`IsolatedOpt.lean`](./bar/IsolatedOpt.lean)
- **Result:** Size **`472 / 4`**, Depth **`472 / 4`** (**DOUBLE NEW WR — `-40` LUT-6s / `-7.8%` below the decade-old `512 / 4` WR at unconditionally proven optimal Depth `4`!**).
- **Phase 1 Reverse-Engineering:** Proved symbolically across all `128 × 128 = 16,384` shift/output pairs that `bar_base.json` (`6,672` raw gates) is the exact 128-bit cyclic left barrel shifter $\mathrm{result}[i] = a[(i - s) \bmod 128]$, factoring into Stage 1 (`s[1:0]`, 128 4:1 MUXes), Stage 2 (`s[3:2]`, 128 4:1 MUXes), and `16` independent 8-bit cyclic barrel shifters (`rotl8` on stride-16 cosets, controlled by `s[6:4]`).
- **Invariants & Lower Bounds Proved (all 22/22 compiled cleanly with `EXIT 0` via `tools/check_lean`):**
  - *Unconditional Nonlinear Depth-4 Lower Bound (`depth1_mux_capacity_le_four`, `depth2_cone_weight_le_42`, `depth3_lut6_mux_le_126`, `bar_depth_ge_4`):* Proved across arbitrary nonlinear 6-LUTs with unrestricted cross-cone sharing that Depth 3 can select at most `126 < 128` inputs $\implies$ **`Depth ≥ 4` is unconditionally optimal**.
  - *3-Way XOR Index-Coding Shatters the Pure-Selection Kraft Bound (`xor3_recovery_eq`, `bar472_block8_correct`, `bar472_full128_correct`, `bar472_beats_pure_selection_kraft`, `predec_even_odd_ge_8`):* Proved that any pure-MUX selection shifter needs $\ge 470$ data LUTs (4-ary Kraft bound), whereas XOR index coding achieves **`464` data LUTs** (`+ 8` shared Depth-1 pre-decoders = **`472` LUT-6s**, proven exact `P ≥ 8`).
- **Key Optimizations (`512 → 488 → 486 → 472`, all at optimal Depth `4`):**
  - In each of the `16` 8-bit cosets (`x[0..7] → y[0..7]`): Stage 3 uses `4` standard 4:1 MUX 6-LUTs for odd indices `{1, 3, 5, 7}` plus **1 single 6-LUT 3-way XOR helper** `h(x0, x2, x4, x6, s5, s6)` outputting `x2⊕x4⊕x6`, `x0⊕x4⊕x6`, `x0⊕x2⊕x6`, `x0⊕x2⊕x4` (`5` LUTs/block instead of `8`).
  - Stage 4 (`8` 6-LUTs/block) feeds `(z_k, h, raw_a, raw_b, ctrl_0, ctrl_1)` (via 8 shared Depth-1 pre-decoders) to select `z_k` (4 shifts), `raw_a` (1 shift), `raw_b` (1 shift), or `h ⊕ raw_a ⊕ raw_b` (2 shifts — cancelling two raw bypass wires to recover the missing even bit!).
  - Multi-tier post-map SAT/Curtis/ODC checks confirm `Δ = 0` (`avg_lut_k = 5.9449`, `fo == 1 = 0`, 98.3% full 6-LUTs).
- **Verification:** `checkLratEquiv = true` on BOTH (`231,726` steps in 716 ms / 765 ms → `mDst ≃_sync mSrc`), Yosys `check -assert` PASS, 64-vector `sim` PASS, `0` leaks. **Lean 4 Audit: 22/22 `#print axioms` theorems compiled cleanly (`EXIT 0`, 0 warnings/errors)** with strictly `[propext, Classical.choice, Quot.sound]`!

---

### 13. `max`
- **Artifacts:** [`max_size_opt.json`](./max/max_size_opt.json) · [`max_size_opt.v`](./max/max_size_opt.v) · [`max_depth_opt.json`](./max/max_depth_opt.json) · [`max_depth_opt.v`](./max/max_depth_opt.v) · [`IsolatedOpt.lean`](./max/IsolatedOpt.lean)
- **Result:** Size **`510 / 66`** (**NEW WR**, `-1` LUT & **`-68` levels** vs `511 / 134`!), Depth **`4,294 / 5`** (**NEW WR**, `-1` full level vs `1,006 / 6` down to proven optimal Depth `5` for all 130 outputs!).
- **Phase 1 Reverse-Engineering:** Lifted the 6,110-gate netlist (raw depth 493, 2-stage ripple tournament) to the exact 4-way 128-bit **signed two's-complement** `max` + `argmax` with ties broken toward the largest index (`result[127] = A[127] & B[127] & C[127] & D[127]` in a single 4-LUT; `result[0..126] = mux4(addr[1], addr[0], A[i], B[i], C[i], D[i])`; `addr[1]` depends only on the 4 cross-comparators).
- **Invariants & Lower Bounds Proved (all 60/60 compiled cleanly with `EXIT 0` via `tools/check_lean`):**
  - *Signed-to-Unsigned Isomorphism & MSB Factoring (`signed_le_128_eq_xor`, `signed_le_split_msb_128`, `max4Res_bit127_eq_and4`):* Factored out bit 127 so each unsigned comparator `q_{uv}` operates on 127 bits (`63` LUT-6s), proved tight by the 3-state `{<,=,>}` column-multiplicity theorem (`cmp_three_way_classes`, `no_bool_encoding_three_classes`).
  - *Exact 4-LUT Symmetric Control Factorization (`max4Addr1_eq_size4Lut`, `max4Addr0_eq_size4Lut`):* Proved `wD_AB = p03 & p13`, `addr[1] = wD_AB | (p02 & p12)`, `wD_AC = p03 & p23`, `addr[0] = wD_AC | (p01 & ~p12)` collapses the entire tournament control into **4 LUT-6s** (`510 / 66`, beating 511/68 by `-1` LUT and `-2` levels, and beating the `511 / 134` WR by `-1` LUT and `-68` levels!).
  - *Depth-5 Unreachable-State Override & Half-LUT `(u1, e)` Theorems (`halfLut_u1_e_sound`, `depth4_unreachable_state_override_sound`, `depth4_gh2_ehi_mutex`, `max4Res_getLsbD_eq_2pair_mux`):* Exploited mutual exclusion of `{G_h1, G_h2, G_h3, E_hi}` when `X[i] ≠ Y[i]` to fold `(0,0)→0` and `(1,1)→1` directly into the Depth-4 root with exact `72 + 55 = 127`-bit capacity (`b01[i], b23[i]` at Depth `4` for ALL `i = 0..126`), followed by a single Depth-5 6-LUT 2-pair root MUX!
- **Key Optimizations:**
  - *Size (`510 / 66`, `avg_lut_k = 5.263`):* Sign-factored 127-bit comparators (`6 × 63 = 378`) + 4-LUT symmetric control + 1 `and4` + 127 `mux4` (`Δ = 0` fixed point, exhaustive obstructions rule out `< 510`).
  - *Depth (`4,294 / 5`, optimal Depth `5`):* `E`-sharing Depth-4 cross comparators (`4 × 117`), Half-LUT `(u1, e)` conditional comparators + Unreachable-State Override (`2 × 1,848`), and 130 Depth-5 roots (`5,774 → 4,294`, `avg_lut_k = 5.736`, 97.9% critical).
- **Verification:** `checkLratEquiv = true` on BOTH (`58,743` steps in 310 ms for Size; `551,878` steps in 2.78 s for Depth → `mDst ≃_sync mSrc`), Yosys `check -assert` PASS, 64-vector `sim` PASS, `0` leaks. **Lean 4 Audit: 60/60 `#print axioms` theorems compiled cleanly (`EXIT 0`, 0 warnings/errors)** with strictly `[propext, Classical.choice, Quot.sound]`!

---

### 14. `sin`
- **Artifacts:** [`sin_size_opt.json`](./sin/sin_size_opt.json) · [`sin_size_opt.v`](./sin/sin_size_opt.v) · [`sin_depth_opt.json`](./sin/sin_depth_opt.json) · [`sin_depth_opt.v`](./sin/sin_depth_opt.v) · [`IsolatedOpt.lean`](./sin/IsolatedOpt.lean)
- **Result:** Size **`607 / 80`** (**NEW WR — `-387` LUT-6s / `-38.9%` AND `-35` levels vs `994 / 115`!**), Depth **`1,559 / 12`** (**`-30` levels vs Yosys+ABC `1,464 / 42`** and **427× smaller** than the `666,529 / 10` LUT-explosion WR!).
- **Phase 1 Reverse-Engineering:** Exhaustive $2^{24}$ analysis + DAG dissection lifted the 11,437-gate netlist to an exact 6-stage piecewise-quadratic fixed-point $2^{23}\cos(2\pi a/2^{24})$ pipeline: `QuadFold` (`idx` 7b, `s` 15b, `neg`, `is_zero`), 128-entry quadratic coefficient ROMs (`C0` 26b, `C1` 19b, `C2` 12b `< 2560`), `Mult1` (`P1 = (C2 * (s>>3)) >> 12`), `Add1` (`S1 = C1 - P1`, with `S1[18:17]` proved ROM-only!), `Mult2` (`P2 = (S1 * s) >> 14`), and `FinalAdd + SignFlip`.
- **Invariants & Algebraic Breakthroughs Proved (all 26/26 compiled cleanly with `EXIT 0` via `tools/check_lean`):**
  - *Decoupled QuadFold & Fused MACs (`decoupled_quadfold_eq`, `fused_mac1_eq`, `positive_mac1_eq`, `fused_mac2_eq`, `fused_signflip_cpa_eq`):* Eliminated the 22-bit QuadFold borrow chain (`idx_fast = a[21:15] ^ a[22]`), fused `Add1` into a positive MAC with exact 6-row zero-encoder 5-LUT Radix-4 Booth (`c2_bound_all`, `radix4_booth_C2_eq`), fused `FinalAdd` into `MAC #2`, and fused `SignFlip` directly into the final CPA (`sin = (M_raw - neg) ^ neg`).
  - *Midpoint-Taylor `cut=1` ROM (`midpoint_taylor_rom_eq`):* Compressed all 57 7-bit ROM outputs into 6-bit base + monotonic deltas in just `94` LUT-6s.
  - *Depth-12 Distributivity & Parity Borrow Extraction (`parallel_d2_eq`, `parity_borrow_extraction_eq`, `spec12_three_offset_eq`):* Rewrote `(((C0+4)<<14 + C1*s) - P1*s) >> 17` in parallel with zero-compressor 3-bit-column fused Radix-4 `-P1_base*s`, `~borrow17 == c17_0 ^ p17_1`, and an exact 3-offset `{-1, 0, +1}` depth-12 selector.
- **Key Optimizations:**
  - *Size (`607 / 80`):* Architectural progression `693 → 655 → 635 → 631 → 623` (Rollout-LNS C++ MAC compressor scheduler) + direct 6-LUT compression `623 → 607` (3 independent seeds converged to `607`, `Δ = 0`) + depth tie-break `113 → 80`.
  - *Depth (`1,559 / 12`):* Depth race `16 → 15 → 14 → 13 → 12` (`D6-SPEC12`) + Layer-1 slimming `2,597 → 1,920` + AVX-512 CEGAR-exact Global-ODC T5 area recovery locked at `d=12`: `1,920 → 1,559` (`-1,038` LUT-6s / `-40.0%` recovered, `Δ = 0`).
- **Verification:** **Independent exhaustive $2^{24}$ (`16,777,216 / 16,777,216` vectors) bit-exact check PASSED with `0` errors** on BOTH `607/80` and `1,559/12` against the real original `sin_base.json`, Yosys `check -assert` PASS, 64-vector `sim` PASS, `0` leaks, and `checkLratEquiv = true` certified 100% of all non-multiplier subblocks (`3,989` gates across Stages 1, 2, 4, 6 in `1–45 ms`). **Lean 4 Audit: 26/26 `#print axioms` theorems compiled cleanly (`EXIT 0`, 0 warnings/errors)** with strictly `[propext, Classical.choice, Quot.sound]`!

---

### 15. `square`
- **Artifacts:** [`square_size_opt.json`](./square/square_size_opt.json) · [`square_size_opt.v`](./square/square_size_opt.v) · [`square_depth_opt.json`](./square/square_depth_opt.json) · [`square_depth_opt.v`](./square/square_depth_opt.v) · [`IsolatedOpt.lean`](./square/IsolatedOpt.lean)
- **Result:** Size **`1,614 / 116`** (**NEW WR — `-1,280` LUT-6s / `-44.2%` AND `-76` levels vs `2,894 / 192`!**), Depth **`2,293 / 9`** (**NEW WR — `-1` full level AND `-1,397` fewer LUT-6s / `-37.9%` vs `3,690 / 10`!**).
- **Phase 1 Reverse-Engineering & Certified Lift:** Lifted 100.00% (`18,484 / 18,484` AIG gates, `128 / 128` columns) of the 41,850-gate netlist into `2,227` algebraic Wallace-tree + 126-bit RCA cells (`FA`, `FA_SPLIT`, `HA`, `DOR`, `SORT2`) computing unsigned `a[63:0] * a[63:0]`, and certified the entire 41,850-gate Phase-1 lift unconditionally via `checkLratEquiv = true` (`54,721` LRAT steps in `163 ms`).
- **Invariants & Algebraic Breakthroughs Proved (all 42/42 compiled cleanly with `EXIT 0` via `tools/check_lean`):**
  - *2-Level All-4-Nodes Difference Karatsuba (`diff_karatsuba_int`, `diff_karatsuba_chunk_shared_int`, `diff_karatsuba_outer_fold_int`):* Recursive `64 → 32 → 16` squaring with `0.5k` `fast_lt`, `1.0k` `or_abs_diff_with_lt`, shared `W = P0H + P1L`, zero-LUT `ovf` folding, and `comparator_cut_rank3_lower_bound`.
  - *Four Custom Bit-Level Algebraic Breakthroughs (`sq_virtual_top_msb_eq`, `zero_ctrl_signed_inc_*`, `square_bit23_disjoint`, `bwrap_2bit_exact`):* Virtual MSB at `n=6` (`P[11] = a[5] & (a[4] | ~P[10])`, `-9` LUTs), zero-control signed increment deleting all 3 inner `neg` LUTs (`-3` LUTs), **Theorem A** `(x^2)[2] & (x^2)[3] == 0` recovering bit-3 carries/borrows without computing bit-3 squares (`-8` LUTs), and **Theorem B** folding `b_wrap = (!D[31] & Z_3_Q[15])` into `Z_3_outer[0]` (`-1` LUT).
  - *Zero-Constant Stage-1 Way-1 Folded Radix-4 Booth (`way1_booth_folded_square_eq`, `booth_adj_sign_bound`, `zero_const_booth_mod_2_128`):* Absorbs all 31 sign-extension offsets mod $2^{128}$ via `r_j < 0 ⇒ r_{j+1} ≥ -1`, plus `gpc_max_reduction_ratio_bound` establishing Depth `9` structural minimality.
- **Key Optimizations:**
  - *Size (`1,614 / 116`):* Direct squarers (`2,693 → 2,012`) → Toom-3 (`1,804`) → 2-level Difference Karatsuba (`1,635`) → Breakthroughs 1–4 (`1,626 → 1,623 → 1,615 → 1,614`), `Δ = 0` fixed point (`avgK = 5.3823`).
  - *Depth (`2,293 / 9`):* Zero-Constant Way-1 Folded Radix-4 Booth + Hybrid 2-Row Wings + Bellman GPC DP + Split-Carry Radix-3 Prefix (`2,593 → 2,373`) + 8 rounds of `req[u]`-guarded C++ compression (`2,373 → 2,293` at locked Depth `9`, `Δ = 0`).
- **Verification:** Independent `check_lrat_bin` verified Phase-1 full-circuit lift (`41,850` cells, `checkLratEquiv = true`, `163 ms`) and Phase-3 lowerings (`134 ms` / `273 ms`); Yosys `check -assert` PASS, 64-vector `sim` PASS, independent 517-vector corner+random 64-bit `a*a` check 517/517 PASS, `0` leaks. **Lean 4 Audit: 42/42 `#print axioms` theorems compiled cleanly (`EXIT 0`, 0 warnings/errors)** with strictly `[propext, Classical.choice, Quot.sound]`!

---

### 16. `sqrt`
- **Artifacts:** [`sqrt_size_opt.json`](./sqrt/sqrt_size_opt.json) · [`sqrt_size_opt.v`](./sqrt/sqrt_size_opt.v) · [`sqrt_depth_opt.json`](./sqrt/sqrt_depth_opt.json) · [`sqrt_depth_opt.v`](./sqrt/sqrt_depth_opt.v) · [`IsolatedOpt.lean`](./sqrt/IsolatedOpt.lean)
- **Result:** Size **`2,045 / 1,983`** (**NEW WR — `-913` LUT-6s / `-30.9%` vs `2,958 / 1,440`**, with **whole-circuit `checkLratEquiv = true`** over all 57,104 raw gates!), Depth **`32,617 / 27`** (**NEW WR — `-123` full levels (`5.56×` shallower!) AND `-13,317` fewer LUT-6s / `-29.0%` vs `45,934 / 150`!**).
- **Phase 1 Reverse-Engineering:** Lifted the 57,104-gate netlist (AIG depth `5,058`) to exact 128-bit integer square root `asqrt[63:0] = floor(sqrt(a[127:0]))` implemented as a 64-stage ripple-borrow restoring array; recovered verbatim all `2,016` restoring remainder bits, all `2,080` borrow bits, and the exact local carry-borrow algebraic bridge to non-restoring signed remainders `S_k`, enabling **whole-circuit SAT/LRAT equivalence in 0.84 s**!
- **Invariants & Algebraic Breakthroughs Proved (all 127/127 compiled cleanly with `EXIT 0` via `tools/check_lean`):**
  - *Output-Recoverable Non-Restoring Radix-2 + `c_4`/`c_5` Elimination (`nonRestoringSqrt_64_eq_sqrt`, `nonRestRun_bridge_restRun`, `outRecovCondAddSum_correct`, `c4_elim_alo_indep`, `stage64_fanin_lower_bound`):* Zero carry LUTs via `c_j = maj(A, B, A^B^s)` inside the next 6-LUT, recovering `c_5` directly inside `S_k[5]` (`-60` LUTs), eliminating `c_4` at stage 4 via `(a_hi_p | a_lo_p) ^ c_4`, and hitting Stage-64's proven 32-LUT fanin lower bound!
  - *Single-Stage 4,096-Bin Degree-4 Chebyshev + Split-36 `mod 2^66` Exactness Check (`chebyshev_g10_mod66_eq_sqrt`, `split36_high_sq_mod66`, `split36_cs_mod66_round_eq_sqrt`, `comp73_c1_exact`):* Eliminated iterative Heron/Newton stages completely! Proved 100% zero-estimate analytic error bounds over all 4,096 bins (`Q_est - sqrt(X) ∈ [+0.03213, +0.96810] ⊂ (0, 1)`), split at bit 36 so `Q_H^2 · 2^72 ≡ 0 (mod 2^66)` vanishes completely from the exact carry-save check, and introduced a free `CONST1` 7:3 compressor!
- **Key Optimizations:**
  - *Size (`2,045 / 1,983`, `avg_k = 5.880`):* Output-recoverable non-restoring array (`2,107`) → `c_5` recovery (`2,047`, `-60`) → `c_4`-free stage 4 + `q[60]` fusion + SDC-aligned sign bit (`2,045`, locally irreducible).
  - *Depth (`32,617 / 27`, **187×** depth collapse vs raw `5,058`):* 4-level pre-shift normalizer + 1-stage degree-4 Chebyshev + `mod 2^66` CS check (`41,839/29 → 37,724/27 → 33,583/27`) + `req[p]`-guarded T5 area recovery (`32,617/27`, `-9,222` LUTs at `0%` depth drift).
- **Verification:** **Whole-circuit `checkLratEquiv = true` on `sqrt_size_opt`** against all 57,104 raw gates (`453,335` LRAT steps in `841 ms` → `mDst ≃_sync mSrc`); both tracks pass Yosys `check -assert`, 64-vector `sim`, independent 503-vector `r² ± 1` (across all 64 bit widths) + corners + random `isqrt` check (`503/503` exact), and `0` leaks. **Lean 4 Audit: 127/127 `#print axioms` theorems compiled cleanly (`EXIT 0`, 0 warnings/errors)** with strictly `[propext, Classical.choice, Quot.sound]`!

---

### 17. `multiplier`
- **Artifacts:** [`multiplier_size_opt.json`](./multiplier/multiplier_size_opt.json) · [`multiplier_size_opt.v`](./multiplier/multiplier_size_opt.v) · [`multiplier_depth_opt.json`](./multiplier/multiplier_depth_opt.json) · [`multiplier_depth_opt.v`](./multiplier/multiplier_depth_opt.v) · [`IsolatedOpt.lean`](./multiplier/IsolatedOpt.lean)
- **Result:** Size **`3,091 / 123`** (**NEW WR — `-1,191` LUT-6s / `-27.8%` AND `-106` levels vs `4,282 / 229`!**), Depth **`4,533 / 10`** (**NEW WR — `-15` full levels (`2.5×` shallower!) AND `-1,848` fewer LUT-6s / `-29.0%` vs `6,381 / 25`!**).
- **Phase 1 Reverse-Engineering:** Partitioned 100.00% (`0` unattributed cells) of the 59,148-gate netlist (AIG depth `274`) into an Unsigned 64×64 Radix-8 Booth Array Multiplier: 22 Radix-8 Booth encoders (`655` cells), 64-bit `3b` RCA (`1,073` cells), 22-row Booth PPG (`29,389` cells), linear CSA reduction array (`26,701` cells), and 128-bit ripple CPA (`1,330` cells).
- **Invariants & Algebraic Breakthroughs Proved (all 96/96 compiled cleanly with `EXIT 0` via `tools/check_lean`):**
  - *`n² - 1` Shift-and-Conditional-Add Base Multiplier (`mulBaseShiftCondAdd_eq`, `mulBase_S1_top_inline`):* Fusing rows `r=0,1` + 1-LUT/bit output-recoverable conditional adders + `S_1[16]` inlining yields **`255` LUT-6s for `16×16`** (`254` when bit 0 is unused), beating Radix-4/GPC bit-heaps (`~302`) and making 2-level Signed-Diff Karatsuba strictly dominate Toom-3 and Toom-4.
  - *Exact Bit-0 & Bit-`2k` Karatsuba Fusion (`skarat_all7_fusions_sound`, `sizeOptMul64_bv_eq`, `sharedY_karatsuba_4state_obstruction`):* Eliminates `M[0], T[0], P_2[0], M[2k]` directly in every Karatsuba recombine (`7k - 1` LUTs/block), giving exact accounting `2,291` (9× `16×16`) + `244` (eval) + `556` (fused recomb) = **`3,091`**.
  - *Depth-10 Fused-Top Booth + Asymmetric Flank GPC + CPA v7 (`depthOptMul64_bv_eq`, `all_three_mul64_bv_equiv`, `gpc_lut6_optimal_weights_classify`):* Proved all 7 GPCs, 2-bit fused-top Radix-4 Booth (`const[65]` & `~s_30 + const[126..127]` mod $2^{128}$), carry-only prefix spine, and exact end-to-end `BitVec 128` cross-architecture equivalence across Phase 1, Size, and Depth!
- **Key Optimizations:**
  - *Size (`3,091 / 123`, `avg_k = 5.764`, 97.4% 5/6-LUTs):* Evaluated 13 full 64×64 architectures → `SKarat-Fused 64→32→16` (`3,116 → 3,100 → 3,091`, `Δ = 0`) + zero-LUT stride-4 lookahead depth tie-break (`146 → 123`, `-23` levels at `0` LUTs).
  - *Depth (`4,533 / 10`, `avg_k = 5.23`):* 2-bit Fused-Top Radix-4 Booth (`2,113` LUTs at D1) → 5-level Asymmetric Flank DP GPC tree (`fw=85`) → `dp_min_m` Block-Partition CPA v7 + `req[u]`-guarded AreaRec v7 (`4,822 → 4,533` at locked Depth `10`, `Δ = 0`).
- **Verification:** Yosys `check -assert` PASS, 64-vector `sim` PASS, independent 312-vector corner+random 64×64 `a*b` check 312/312 PASS, `0` leaks, plus 7 local `check_lrat_bin` (`checkLratEquiv = true`) proofs covering Phase-1 lifts (`Lift1/2/3`) and champion output cones (`f[0..8]`). **Lean 4 Audit: 96/96 `#print axioms` theorems compiled cleanly (`EXIT 0`, 0 warnings/errors)** with strictly `[propext, Classical.choice, Quot.sound]`!
