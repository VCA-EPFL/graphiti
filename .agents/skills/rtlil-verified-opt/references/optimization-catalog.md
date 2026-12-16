# RTLIL Optimization Catalog (Beating Yosys + ABC)

This catalog lists high-impact **word-level & sequential RTLIL graph transformations** that Yosys (`opt -full`, `share -aggressive`, `synth`) and ABC (`abc -g cmos2`) systematically miss — or worsen — together with the structural signatures to look for in `rtlil_bench.py inspect`, proof obligations for Graphiti `≃_sync`, and known anti-patterns.

---

## Why Yosys + ABC Leaves PPA on the Table

Yosys + ABC excels at **local combinational gate rewriting** within a single register-to-register cone (constant folding, Boolean factoring, local `$mux` simplification, tech-mapping). It is blind to:

1. **Cross-register algebraic invariants** (identities spanning `$dff`/`$sdff` boundaries, e.g. modular arithmetic, Montgomery/Barrett carry cancellation, redundant pipeline copies).
2. **Global bit-range / carry-only semantics** across pipeline stages (collapsing a wide `k`-bit register into a 1-bit carry/nonzero flag when downstream logic only depends on a congruence).
3. **Timing-safe targeted resource sharing**: Yosys `share -aggressive` greedily merges unrelated datapaths and often **increases total gates and lengthens LTP** (critical path), whereas selectively hoisting a single control `$mux` in front of a mutually-exclusive operator saves cells with **0 LTP penalty**.
4. **Algorithmic strength reduction** using number-theoretic identities (e.g. `q = 13 * 2^8 + 1` low-byte elimination, CSD constant multipliers, fused add/sub-with-compare).

---

## High-Impact Optimization Families

### 1. Cross-Stage Algebraic State Reduction (Highest Impact — Saves FFs + Area)

**What to look for in `inspect`:**
- Wide pipeline delay registers (`$dff` / `$sdff` with `w ≥ 16`) whose output feeds arithmetic alongside a sister register computed from the **same upstream stage**.
- Wide intermediate sum/product registers whose lower `K` bits are later discarded (shifted right by `K`, e.g., `t_plus_reg[28:16]` after `t_plus = t_d1 + m * q`).

**Transform:**
- Exploit an algebraic congruence across the register boundary (e.g., in Montgomery reduction `m = (t[15:0] * (-q⁻¹)) mod 2¹⁶` implies `t + m * q ≡ 0 (mod 2¹⁶)`, so the carry out of the low 16 bits into bit 16 is **strictly `1` iff `t[15:0] ≠ 0`**!).
- Replace the low `K` bits of the pipeline delay register with a 1-bit `$reduce_or` flag (`t_nz = |t[K-1:0]`), shrink the downstream add/sub/register widths from `W` to `W - K + 1`, and factor any constant multiplication (`m * q = m * (13 * 2^8 + 1)`) so the cancelled low bits are never computed at all.

**Real Repo Benchmark (`MlkemNttExample.lean` — `ntt_mod_mul_12b`):**
- Standard Yosys+ABC `cmos2`: `111 FFs, 2930 total cells, LTP=54`
- Aggressive `opt -full; share -aggressive; synth; abc -g cmos2`: `111 FFs, 2885 total cells, LTP=54`
- **Lean-verified `rewriteMontgomeryCarryOnly`:** `97 FFs (-14 FFs, -12.6%), 2699 total cells (-231 cells, -7.9%), LTP=54` — strictly beats even aggressive Yosys+ABC.

**Proof obligation for unconditional `≃_sync`:**
- Cycle `t ≥ 1`: prove the exact bit-vector identity (`hwMontUOpt_eq_hwMontU`) linking the reduced state to the original wide register.
- Cycle `t = 0` (arbitrary power-on register contents): prove existential surjectivity lemmas in both directions (`∃ optState0, ...` and `∃ baseState0, ...`) so `≃_sync` holds **unconditionally for every `t ≥ 0` without assuming reset**!

---

### 2. Targeted Mux-Hoisted Resource Sharing (Zero-LTP Area Win)

**What to look for in `inspect`:**
- Check the `-- Mux Resource-Sharing Hints --` section of `rtlil_bench.py inspect`.
- Look for a `$mux` (controlled by `mode`, `op`, `sel`, etc.) whose `A` and `B` inputs come from two **structurally identical** datapaths sharing one common operand (e.g. `mux(op(x, y0), op(x, y1), sel)` where `op` is a modular adder, wide adder, comparator, or multiplier).

**Transform:**
- Hoist the `$mux` **before** the operator: `op(x, mux(y0, y1, sel))`.
- Delete the now-dead duplicate operator cells (`$add`, `$ge`, `$sub`, `$mux`) and keep only the shared instance.
- **Timing check:** verify via `rtlil_bench.py bench` that the hoisted `$mux` does NOT sit on the design's global critical path (LTP must not increase!).

**Real Repo Benchmarks:**
- `MlkemNttExample.lean` (`ntt_butterfly`, combined with #1):
  - Standard Yosys+ABC `cmos2`: `304 FFs, 4317 total cells, LTP=54`
  - Aggressive `share -aggressive; cmos2` on flattened JSON: `304 FFs, 3954 total cells, LTP=54` (and on raw Verilog, `share -aggressive` degraded LTP to `71` and cells to `4466`!)
  - **Lean-verified `optimizeMlkemButterfly`:** `290 FFs (-14 FFs), 3934 total cells (-383 cells, -8.9%), LTP=54` — beats both standard AND aggressive Yosys+ABC!
- `KyberButterflyExample.lean` (`kyber_butterfly`): shared modular adder/subtractor across CT/GS modes, `-1` duplicate modular datapath with unconditional `≃_sync`.

**Proof obligation:**
- Pure combinational distributivity: `evalMux (f a b0) (f a b1) s = f a (evalMux b0 b1 s)` (`by simp only [evalMux]; split_ifs <;> rfl`). Zero state change — trivial both directions!

---

### 3. Carry/Borrow Reuse & Redundant Comparator Elimination

**What to look for in `inspect`:**
- Adjacent `$ge` / `$lt` + `$sub` cells operating on the exact same operands `(A, B)` (very common in Verilog `if (a >= q) y = a - q; else y = a;` or `if (a >= b) y = a - b; else y = a + q - b;`).
- Note that ABC sometimes merges 1-bit comparisons locally, **unless** the subtractor width differs from the comparator width or crosses a `$mux` / `$dff` boundary.

**Transform:**
- Compute a single `(w+1)`-bit signed/extended subtraction `diff = {1'b0, A} - {1'b0, B}` and use the MSB borrow bit `diff[w]` directly as the `$mux` select bit (deleting the `$ge`/`$lt` comparator cell completely!).
- For modular subtraction `a - b mod q`, compute `d = a - b` (width `w+1`) and `d_plus_q = d + q` (or `a + (q - b)`), selecting on `d[w]`.

**Proof obligation:**
- Pure bit-vector lemma: `((a.zeroExtend (w+1) - b.zeroExtend (w+1)).getLsbD w) = decide (a < b)`.

---

### 4. Constant Multiplication Strength Reduction & Bit-Slice Factoring

**What to look for in `inspect`:**
- Any `$mul` cell where one operand is a constant (`const(...)`), or a hand-coded CSD chain of wide `$add`/`$sub` cells whose inputs have constant zero lower bits (`shl` padding like `[0..0](w=29)`).

**Transform:**
- Replace `$mul` by a constant with minimal signed-digit (CSD) shift-add/sub tree.
- More importantly, **strip known-zero LSBs** before adding/subtracting: if `x <<< k` is added to `y <<< k`, do the add at width `W - k` and pad `k` zeros at the LSBs instead of using a `W`-bit adder!
- Example from `MlkemNttExample.lean`: `m * 3329 = m * (13 * 256 + 1) = ((m * 13 + m[15:8]) << 8) + m[7:0]` drops the bottom 8 bits completely before the adder, shrinking a 29-bit CSD chain into 20-bit + 13-bit adders.

**Proof obligation:**
- Bit-vector arithmetic lemma closed via `BitVec.toNat` + `omega` (or `ring` / `grind`).

---

### 5. Adder-Tree Balancing & Mux-Tree Restructuring (LTP / Delay Reduction)

**What to look for in `inspect`:**
- Linearly chained `$add`/`$sub` cascades of depth ≥ 3 (`(((a + b) + c) + d)`) in a single clock stage — especially on the critical path reported by `ltp -noff`.
- Cascaded priority `$mux` chains where an early-arriving select feeds a late-arriving data operand.

**Transform:**
- Reassociate `(a + b) + c + d` into a balanced tree `(a + b) + (c + d)` (depth `O(log k)` instead of `O(k)`).
- Move late-arriving signals to the outermost `$mux` (Shannon expansion / mux-pushing) to shave logic levels off LTP.

**Proof obligation:**
- `BitVec.add_assoc`, `BitVec.add_comm`, or `evalMux` case-split — closed in 1–3 lines with `simp` / `grind`.

---

### 6. Register Retiming & Dead-Bit / Constant-Slice Pruning Across FFs

**What to look for in `inspect`:**
- Pipeline `$dff`/`$sdff` registers whose MSB/LSB slices are provably constant, unused downstream, or duplicate another register (e.g., identical `$sdff` control chains for `valid`/`mode`/`reset` duplicated across flattened submodules).
- Unbalanced pipeline stages where moving a cheap combinational cell across a `$dff` reduces the global critical path `LTP` (when a clean `t = 0` power-on mapping exists, or under a documented reset warmup).

**Transform:**
- Deduplicate identical registers (merging `$dff`/`$sdff` with identical `(CLK, SRST, EN, D)` — check `SRST_VALUE` and `init` match!).
- Shrink over-wide registers when an upstream algebraic invariant proves upper bits are always 0 or sign-extensions.

**Proof obligation:**
- Register deduplication: `t ≥ 1` identical by `rfl`; for `t = 0`, check if the duplicate outputs are ever observed before `t = 1` or only under reset (`rst_n`), and state any precondition explicitly if unconditional `≃_sync` does not hold at `t = 0`.

---

### 7. Combinational Logic Synthesis Restructuring (EPFL Benchmark Patterns)

On gate-level combinational benchmarks (such as the EPFL suite), Yosys+ABC runs strong local 4-cut / 6-cut AIG rewriting (`resyn2`, `dc2`, `dch`, `if -K 6`, `mfs2`, `lutpack`), so naive local peepholes rarely beat aggressive ABC. The biggest verified wins come from **global structural / algorithmic transformations** invisible to local cut rewriting:

1. **Ripple-Carry Chain → Parallel-Prefix / Block-Carry-Lookahead (`adder`, `max`):**
   - *Signature:* Linearly chained 1-bit full adders or ripple comparators of width `W ≥ 32` (`LTP` and `LUT-6 levels` scale as `O(W)`, e.g., 51–56 LUT-6 levels on 128-bit `adder` / `max`).
   - *Rewrite:* Reconstruct the word-level `BitVec` semantics (`a + b`, `max(a, b, c, d)`) and emit a **parallel-prefix** (Brent-Kung / Kogge-Stone / Sklansky / Han-Carlson) or **carry-select** network (depth `O(log W)` — e.g., **5–8 LUT-6 levels**, a 6×–10× speedup!).
   - *Proof:* Prove the gate-level ripple netlist computes the exact word-level specification (inductively over bit index `i : Fin W`), prove the parallel-prefix netlist computes the exact same specification, and conclude `≃_sync` cleanly in Lean 4!
2. **Linear Priority Chain → Balanced Tree Priority Encoder (`priority`, `arbiter`):**
   - *Signature:* `N`-bit priority encoder implemented as a sequential ripple of `N` stages (`O(N)` depth, e.g., 31 LUT-6 levels on 128-input `priority`).
   - *Rewrite:* Emit a **balanced recursive binary/4-ary tree** computing `(anyActive, highestIndex)` per subtree (`O(log N)` depth — ~4–6 LUT-6 levels AND fewer LUTs!).
3. **Sub-Optimal Decoder Factoring → Pre-Decoded LUT-6 / Balanced Tree (`dec`):**
   - *Signature:* `N`-to-`2^N` one-hot decoder whose gate tree forces extra LUT-6 levels or extra intermediate LUTs.
   - *Rewrite:* For LUT-6, pre-decode `3` bits (`8` 3-input terms) and compute each of the `256` outputs directly from `(pre[hi], x[4:0])` (6 inputs per output → `8 + 256 = 264` LUT-6s, depth 2, beating ABC's 287 LUT-6s!). For AIG/CMOS2, use balanced `4-to-16 × 4-to-16` pre-decoders (`2 * (4 + 16) + 256` gates).
4. **Small-Input Multi-Output Logic Synthesis (`ctrl`, `int2float`, `cavlc`, `N ≤ 12`):**
   - *Signature:* Control/PLA circuits with `N ≤ 12` inputs where `2^N ≤ 4096`.
   - *Rewrite:* Exact multi-output Boolean factoring / cofactor sharing / LUT-6 functional decomposition (`f(x) = g(h₁(x_A), ..., x_B)` sharing common sub-functions across outputs).
   - *Proof:* Combinational semantic equivalence closed cleanly in Lean 4 by `CombLogicOpt` truth-table / symbolic bit-level evaluation (`by decide` on `Fin (2^N)` or symbolic `BitVec N` simplification, strictly standard axioms!).
5. **Mode-Specific Native `$lut` (`WIDTH ≤ 6`) Synthesis Patterns (`size` vs `depth`):**
   - **`size` mode (minimum LUT-6 count):**
     - *Output-recoverable carry chains (`adder` 129/126, `arbiter` ≤258, `priority` ≤86):* eliminate dedicated carry LUTs by recovering `c_i = a_i ^ b_i ^ s_i` inside the next 5-input `$lut` (`s_{i+1} = f(a_i, b_i, s_i, a_{i+1}, b_{i+1})`).
     - *Native `6:3` LUT-6 popcount/compressor trees (`voter`, `square`, `multiplier`, `hyp`):* each 6-input compressor takes 3 `$lut` cells and eliminates 3 bits (`1.0` LUT-6 per bit eliminated, vs `2.0` for 3:2 full adders!).
     - *Compact 2-bit-per-LUT6 serial comparators & 4:1 LUT-6 muxing (`max`, `div`, `sqrt`):* minimize total LUT-6 count by trading carry-chain depth for minimal fanout and zero prefix duplication.
     - *Verified cone-to-`$lut` packing (`VerifiedLutOpt`):* merge arbitrary `≤6`-input cones into single `$lut` cells with 64-entry truth-table certification in Lean 4.
   - **`depth` mode (minimum LUT-6 levels):**
     - *Radix-6 / radix-4 parallel prefix networks (`adder` ≤339/5, `max` ≤1006/6, `arbiter` 5 lvls, `priority` 4 lvls):* collapse 2–3 binary prefix stages into a single 6-input `$lut` level.
     - *Radix-4 Booth + single-level `6:3` `$lut` compressor trees (`square` ≤9 lvls, `multiplier` ≤10 lvls, `voter` ≤9 lvls):* halve partial-product height and reduce 6→3 in a single LUT-6 level.
     - *Radix-4 restoring / speculative parallel-compare steps (`div`, `sqrt`, `hyp`):* compute 2 quotient/root bits per step in parallel (halving iteration count vs radix-2 restoring!).

---

### 8. Invariant-Driven Modular & Cross-Module Redesign (Large Flattened Controllers / Datapaths)

On large flattened industrial circuits (10k–100k+ cells, 1,000+ IOs — such as OpenCores `mem_ctrl` in EPFL), both local `≤6`-cut rewriting and global BDD collapse fail catastrophically: per-bit datapath pins are pushed into shared 100–150-input control cones (duplicating control logic `12×–56×`), while wide one-hot FSMs duplicate 50–70-bit state-zero checks across hundreds of outputs with incompatible tree parenthesizations. Even aggressive global ABC (`fraig; resyn2; dch -f; if -K 6; mfs2; lutpack -S 1`) gets stuck at `8,983 LUT-6s / 21 levels` on `mem_ctrl` (baseline `11,869 / 25`).

**3-Phase Certified Abstraction-Lifting Pipeline (`RtlilAbstractor.three_phase_lift_opt_lower_syncEquiv`):**
1. **Phase 1 — Reverse-Engineering & Certified Operator Lifting (Gate Salad → High-Level Operators via Local `LratChecker`):**
   - *Structural Clustering & `k`-Way Linear MUX / Register-Bank Factoring (`k = 1..12`):* identify groups of outputs sharing `≥75%` of a large control cone while differing by `k = 1..12` private data pins (`F = base ∨ ⋁_j (sel_j ∧ (d_j ⊕ pol_j))`), dead clauses (`sel111 = 0`), and `12×–56×` cross-bank shared selectors.
   - *Shared Backbone / Implied-Literal Factoring (`F ⇒ ∧_i (x_i = v_i)` and `(F ⊕ Q) ⇒ ∧_i (x_i = v_i)`):* extract forced backbones on rare-event and register-hold outputs (`S66` one-hot FSM, address decoders) into a shared `O(log N)` balanced DAG.
   - *Local `LratChecker` Operator & Invariant Certification:* lift tangled gate-soup cones into clean macro/operator subblocks (`mux4`, wide `eq`, `xor8`, `S66`, `n1204 = NOR6`), certifying each lifted operator locally with `LratChecker.checkLratEquiv` (`checkLratEquiv_syncEquiv`) and each surrounding context invariant (`atMostOne4`, `sel111 = 0`) locally with `LratChecker.checkInvProof` (`lrat_ctx_inv_subblock_replace_syncEquiv`).
2. **Phase 2 — Raised-Abstraction Invariant Redesign (Custom Lean 4 Proofs via `RtlilAbstractor`, Zero SAT Needed):**
   - With operators and invariants lifted to structured form, prove architectural subblock redesigns directly in Lean 4 (`EpflMemCtrlOpt.lean`) and compose them via `subblock_replace_under_inv_syncEquiv` / `lrat_ctx_inv_subblock_replace_syncEquiv` (zero ABC, zero SAT at the architectural level):
   - **Architectural Subblock Synthesis (verified in `EpflMemCtrlOpt.lean`):**
     - *MUX-before-Compare (`po0750`):* `mux4(eq(x,a), eq(x,b), eq(x,c), eq(x,d)) = eq(x, mux4(a,b,c,d))` (34-bit comparator in 36 LUT-6s, depth 4).
     - *Binary 4:1 MUX Re-Encoding (`B8` 32-bit `wb_rdmux`):* re-encode 4-bit one-hot selects into 2 binary bits (`3` LUT-6s/bit for 12:1 muxes, depth 4).
     - *Cross-Module `mA` Parity Reuse (Size) & Pre-Mux 4-Byte Parity (Depth) (`u1836`):* share `B8`'s `mA` muxes in Size mode (`14` LUTs); commute XOR ahead of `mux4` in Depth mode (`Depth 7 → Depth 3/4`).
     - *Bundle-Simultaneous Bank-Config Pre-Muxing (`n1204`, `bankConfig_vec_premux_subst_eq`):* substitute ALL coupled `(A_k, B_k) → m_k = mux(n1204, A_k, B_k)` simultaneously across ALL clean LUTs (including single-sided `A`-only / `B`-only subtrees) so multi-bit `A`/`B` subtrees merge 2-into-1 — NEVER test one pair at a time!
     - *Wide One-Hot & Generalized One-Hot FSM Block-6 `(z_i, at_i)` Folding (`S66` 66-state one-hot FSM):* fold forbidden-state masks `NOR(B_i ∩ T)` into Depth-1 `at_i = AMO(B_i) & NOR(B_i ∩ T)` LUTs so EVERY `EX1(S66) & NOR(T)` and `AMO(S66) & NOR(T)` predicate evaluates in **exact Depth 3** using the shared `Z_G0/Z_G1/amo_z0/amo_z1` backbone; also check for the **Generalized One-Hot Invariant** (`f(S, X) = f(0^N, X)` whenever `popcount(S) ≠ 1`), decomposing complex FSM cones around their small active state subset!
   - **Direct 6-LUT Size Compression (Zero-ABC, Multi-Round Tiers 1–3, protecting optimal blocks via `frozen_lits`):**
     - *Tier 1 (Bulk — trigger when `internal_luts / unique_po_luts > 0.85` or `avg_lut_k < 4.5`):* `dedup`, `collapse_k6`, simultaneous multi-node group collapse (`collapse_group_k6` for identical-input groups like 2-to-4 decoders), 4–6-hop `mfs_odc`, and exact 1/2/3-LUT window packing.
     - *Tier 2 (Deep ODC & Fanout Draining — trigger when Tier 1 delta `< 1%`):* widened 8–10-hop `deep_mfs2` (`2-for-1` input reduction + `exact_child_1div`), 0-gain fanout draining (`mfs_drain_fo` to unlock new `fo==1` victims), atomic `kill_shared` (enforcing union-`TFO` acyclicity + pairwise ODC-window disjointness), and non-disjoint `AC-3to2` (`7 ≤ |L| ≤ 11`).
     - *Tier 3 (Fixed-Point Breakers — trigger when Tier 2 stalls while `fo==1 |comb| ∈ 7..11`, `|MFFC| ≥ 3`, or `1..5`-blocker shared internals remain):* `expand_fo1_general` (expanding every `fo==1` child across `|comb| ∈ 7..11` for multi-start greedy 6-LUT resub and exact `3-for-2`/`4-for-2` divisor swaps), `kill_blocked_shared` (1..5 blockers, any fanout, pairwise ODC-disjoint), `dc_win_ext` (widened 8-hop ODC CEGAR 2-LUT packing **including exact disjoint `6 + 5 = 11` (`n = 11`)**), widened 8-hop `resub23_odc` (`|MFFC| ≥ 3` → 2/3 LUTs even when `|cut| > 11`), and 2-output non-disjoint shared-helper packing (`4 → 3`). Cycle Tiers 1 → 2 → 3 in an outer loop until a full round gives `Δ == 0`!
   - **Zero-ABC Depth Crushing (Matched to Critical-Cone MRI Class) & Strict `req[u]` Multi-Round Recovery:**
     - *Depth-1 PI-Support Collapse:* replace every node with `|supp(u)| ≤ 6` and `depth ≥ 2` directly by its 1-LUT Depth-1 truth table.
     - *1-Late-Input LUT Chains (`y_k = mux(y_{k-1}, h_k, g_k)`):* **3-ary Boolean Transformer Monoid Prefix-Tree** — exploit associativity of 1-bit Boolean function composition `(g₂, h₂) ∘ (g₁, h₁)` in a single 5-LUT to reduce chain length by `log₃ L` per level!
     - *Alternating `AND-OR` / Wide Unbalanced Cones:* Iterative arrival-time-aware **ISOP 6-ary SOP balancing** (both polarities + 6-ary min-heap cube/sum trees) + arrival-time-aware `LUT-6 Speedup` (exact `pi_depths`).
     - *Wide One-Hot / Symmetric State-Vector Cones:* **Universal Pure-State-Vector Depth-≤3 Exact Synthesis** (`Block-6 (z_i, at_i)` + `OR/NOR/EX1/AMO/GE2` + symmetry-class CEGAR) + **Full-State-Vector SDC+ODC Depth-Reducing MFS** (collapsing unreachable state-guarded subcones to constants!).
     - *Small High-Depth Tail (`≤ 30` POs at `max_d` / `max_d - 1`):* Surgical tail crushing via `m`-wire Curtis early-subset packing, pre-mux parity commutation, 1-/2-late Shannon cofactor push-down, and **Depth-4 Gated Cofactor Folding** (`gated_cofactor_depth4_fold_eq`, pushing shared enable gates down into branch inputs while cofactoring late predicates).
     - *Multi-Round Strict `req[u]`-Guarded Area Recovery (trigger whenever `depth_luts > 1.25 × size_luts` or `> 75%` of POs have depth slack `≥ 1`):* run Tiers 1–3 (`mfs_odc`, `dc_win_ext(n≤11)`, `resub23`, `kill_blocked`, `expand_fo1`, `deep_mfs2_fast`, `AC-3to2`, `kill_shared`) enforcing `depth[x] < req[u]` with live `depth`/`req` recomputation + rollback guard after any `new_d > old_d` commit (`0%` depth drift)!

**Real Repo Benchmark (`mem_ctrl` — 103,337 cells, 1,204 PIs, 1,231 POs, modularly proven in `EpflMemCtrlOpt.lean`, 1,231/1,231 POs proved bit-exact UNSAT via self-contained `libcdcl.so`):**
- Standard Yosys+ABC: `11,869 LUT-6s / 25 levels`
- Aggressive Global ABC (`fraig+resyn2+dch+mfs2+lutpack`): `8,983 LUT-6s / 21 levels`
- Previous Graphiti (`VerifiedLutOpt` local-window only): `11,295 / 46` (Size) and `13,259 / 22` (Depth)
- Prior SAT+ABC Invariant-Driven Baseline: `2,057 LUT-6s / 20 levels` (Size) and `2,267 LUT-6s / 6 levels` (Depth)
- **Zero-ABC Custom Hardware-Designer `mem_ctrl` SIZE:** **`1,636 LUT-6s / 26 levels`** (**NEW 2026 EPFL WORLD RECORD** — beats 2026 WR `1,669 / 27` by **`-33` LUT-6s and `-1` level**, **`-421` LUT-6s** better than prior SAT+ABC, **`-86.2%` / `7.25×` smaller** than Yosys+ABC, 100% zero ABC!)
- **Zero-ABC Custom Hardware-Designer `mem_ctrl` DEPTH:** **`2,152 LUT-6s / 6 levels`** (**`-115` LUT-6s** better than prior SAT+ABC `2,267 / 6`, **`-81.9%` LUTs and `4.17×` shallower** than Yosys+ABC `11,869 / 25`, `1,211/1,231 = 98.4%` POs at `d ≤ 5`, 100% zero ABC!)

---

## Anti-Patterns to AVOID

1. **Do NOT blindly run AND2-minimizing compression (`RF + RW4 + AIG-RS`) across dense 6-LUT blocks (`B8`, `po0750`, `u1836`)!** Reducing AND2 gates by `-41%` can *increase* 6-LUT count by `+100+` LUTs because shared 2-input AND2 fanout creates cut barriers that shatter 6-LUT MUXes and comparators. Always lock optimal blocks (`frozen_lits`) and optimize at the 6-LUT level.
2. **Do NOT test coupled pre-mux pairs (`(A_k, B_k)`) one pair at a time!** Multi-bit `A`-only and `B`-only subtrees only merge when ALL coupled pairs are substituted simultaneously across ALL clean LUTs (including single-sided `A`-only / `B`-only LUTs).
3. **Do NOT guard depth-mode MFS/collapse with `depth[x] < max_depth`!** Checking global `max_depth` on an internal node lets `u` jump from `d=2 → d=5`, pushing its PO ancestors to `d=7+`. Always compute exact required times `req[u]` and enforce `max(depth[x]) + 1 ≤ req[u]` on every rewrite and `collapse_k6` move.
4. **Do NOT assume AIG `balance` minimizes 6-LUT depth on FSM/control logic!** `balance` only flattens same-polarity AND supergates and stalls on alternating `AND-OR-AND-OR` chains. Use arrival-time-aware SOP balancing (`ISOP` + 6-ary min-heap cube/sum trees) and pass real `pi_depths` into local cut mapping.
5. **Do NOT forget union-`TFO` acyclicity AND pairwise ODC-window disjointness in multi-consumer `kill_shared` / `kill_blocked_shared`!** Replacing `x` simultaneously across consumers `c1, c2` can create a mutual cycle unless `divs` excludes `⋃_{c ∈ cons(x)} TFO(c)`, AND can cause a rare-event functional bug if `c1` and `c2` exploit mutually-incompatible overlapping ODC windows (`wo₁ ∩ wo₂ ≠ ∅` or `c₂ ∈ wo₁`). Always enforce pairwise disjointness of `(wo, wr, c)` across all simultaneously rewritten blocking consumers, and always run a full bit-exact per-PO SAT equivalence gate (`verify_full_sat_cdcl.py`) — never rely solely on random simulation!
6. **Do NOT blindly hoist `$mux`es onto the critical path** (like `share -aggressive` does!). Always verify via `rtlil_bench.py bench` that `LTP` does not regress.
7. **Do NOT assume inputs are in-range unless `equiv_precondition` permits it.** Prefer transformations that hold **unconditionally for ALL bit-patterns** (`BitVec w`) and ALL cycles `t ≥ 0` (proving full `≃_sync`), because unconditional `≃_sync` automatically transfers every downstream functional/STA theorem with zero extra hypotheses!
8. **Do NOT introduce `$mem_v2` or combinational cycles or `x`/`z` bits** — every output JSON must pass `isSingleClockDomain`, `hasNoUnknownCells`, `hasNoXZ`, `parseYosysModule ... == .ok ...`, and Yosys `check -assert`.
9. **Do NOT allocate net bit IDs that collide with existing nets** — always start fresh nets strictly at `m.nextFreeBitId` (from `JsonImport.lean`).
10. **Do NOT measure or anchor on external Yosys+ABC baselines or leaderboard numbers during optimization!** Knowing an external baseline causes premature stopping once you beat it by 50–65%, leaving another 2× of LUT/depth reduction untouched. Use `rtlil_bench.py bench --native-only` during optimization and stop only on intrinsic criteria (multi-tier fixed point `Δ == 0`, proven lower bound, or explicit compute budget).
