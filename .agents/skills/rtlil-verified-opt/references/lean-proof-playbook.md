# Graphiti RTLIL Lean 4 Verification Playbook

This playbook documents the exact Lean 4 architecture, verified APIs, and **hard-won elaboration performance rules** for proving RTLIL optimizations correct in Graphiti (`Graphiti/Projects/RTLIL/`).

---

## 0. Mandatory Repository Rules (`AGENTS.md`)

Every Lean proof produced by this flow MUST satisfy:
1. **Never remove or modify `#print axioms` statements**, and ALWAYS ensure every `#print axioms` passes and prints strictly standard axioms: `[propext, Classical.choice, Quot.sound]` (or a subset). **NEVER** allow `Lean.ofReduceBool` or `Lean.trustCompiler` (no `native_decide`).
2. **Use `grind` and `simp` as much as possible.**
3. **Stay away from more manual tactics like `exact`** (zero `exact` occurrences; prefer `apply`, `simp`, `grind`, `omega`, `rfl`, `decide`).
4. **Zero `sorry`, zero `axiom`, zero `bv_decide`.**

---

## 1. Exact Graphiti RTLIL API Reference

Import these modules in your optimization file:
```lean
import Graphiti.Projects.RTLIL.JsonImport
import Graphiti.Projects.RTLIL.JsonExport
import Graphiti.Projects.RTLIL.JsonSemantics
import Graphiti.Projects.RTLIL.TimedJson        -- optional (for Layer-3 STA)
import Graphiti.Projects.RTLIL.CombStreamBridge -- optional (for native Graphiti ⊑)
```

Key verified declarations (open `Graphiti.RTLIL`, `Graphiti.RTLIL.Stream`, `Graphiti.RTLIL.Json`, `Graphiti.RTLIL.Timed`, `Graphiti.RTLIL.CombStreamBridge`):

| Module | Key Declarations |
|---|---|
| `JsonImport.lean` | `yosys_json_file% "<rel-path>" "<top>"`, `yosys_eval% <expr>`, `YosysModule`, `Cell`, `CellSpec`, `Bit`, `YosysModule.nextFreeBitId`, `YosysModule.portBits`, `YosysModule.netBits`, `YosysModule.isSingleClockDomain`, `hasNoUnknownCells`, `hasNoXZ` |
| `JsonExport.lean` | `YosysModule.toJsonString`, `parseYosysModule` |
| `StreamSemantics.lean` | `Signal`, `BVSignal`, `syncValid`, `syncRefines` (`⊑_sync`), `syncEquiv` (`≃_sync`), `syncRefines_refl`, `syncRefines_trans`, `syncEquiv_refl`, `syncEquiv_symm`, `syncEquiv_trans`, `syncEquiv_product`, `syncEquiv_connect'` |
| `JsonSemantics.lean` | `NetEnv`, `evalBits`, `evalBitsW`, `YosysModule.portSig`, `YosysModule.netSig`, `evalBitsW_getLsbD`, `evalBitsW_of_const`, `cellValid`, `YosysModule.valid`, `YosysModule.valid.cell`, `YosysModule.valid.cellAt`, `YosysModule.valid.netInit`, `YosysModule.toStreamModule`, `toStreamModule_syncRefines`, `NetEnv.writeBits`, `evalBitsW_writeBits_self`, `evalBitsW_writeBits_disjoint` |
| `TimedJson.lean` | `NsNetEnv`, `ClockDomain`, `FFTiming`, `NetTiming`, `RegTiming`, `CellTiming`, `STACert`, `sta_cert_eval%`, `computeSTA`, `computeCombCert`, `computePortTiming`, `checkSTA`, `checkSTA_of_fastCheckSTA`, `checkAllHoldGe1`, `checkPortTiming`, `yosys_sta_abstraction`, `evalBits_sampleAtEdge_eq_samplePreEdge` |
| `CombStreamBridge.lean` | `toPrefixTimedModule`, `toLayer1PrefixSpec`, `toPrefixTimedModule_refines_layer1PrefixSpec` |
| `CombLogicOpt.lean` | `BitTrie`, `computeTopoOrder`, `nat_list_eval%`, `checkCombDag`, `combDag_syncEquiv_samePorts`, `combDag_syncEquiv_of_valid_spec`, `combDag_syncEquiv_exhaustive`, `buildOutCellTrie`, `outCellTrie_valid`, `evalConeAt`, `evalConeAt_sound`, `checkCone2_sound`, `checkCone3_sound`, `checkCone4_sound`, `evalBitsW_port_singleton_eq`, `inputNet_eq_of_anyPort`, `moduleHasNoUnknownCells`, `moduleHasNoXZ`, `sortCellsByName`, `mkNot1`, `mkAnd1`, `mkOr1`, `mkXor1`, `mkMux` |
| `VerifiedLutOpt.lean` | `LutOptCert`, `WindowStep`, `checkCombDagOrder`, `checkLutOpt`, `checkLutOpt_syncEquiv` (bit-parallel local-cut `≤10`-input LUT-6 window equivalence) |
| `LratChecker.lean` | Zero-Mathlib standalone executable checker: `Lit`, `Clause`, `ClauseDB`, `LratStep`, `LratEquivCert`, `cellToCnf`, `checkRupStep`, `runLratSteps`, `buildInvInitDB`, `checkInvProof`, `buildEquivInitDB`, `checkLratEquiv` |
| `RtlilAbstractor.lean` | `cellsValid`, `subblock_replace_under_inv_syncEquiv`, `crossModule_inv_chain_syncEquiv`, `checkRupStep_sound`, `runLratSteps_sound`, `checkInvProof_sound`, `checkInvProof_cells_sound`, `lrat_ctx_inv_subblock_replace_syncEquiv`, `checkLratEquiv_syncEquiv`, `three_phase_lift_opt_lower_syncEquiv` |

---

## 2. Standard File Skeleton for Multi-Pass Verified Optimization

```lean
def design_base : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/<dir>/<top>_base.json" "<top>"

#guard design_base.isSingleClockDomain == true
#guard hasNoUnknownCells design_base == true
#guard hasNoXZ design_base == true
#guard parseYosysModule design_base.toJsonString "<top>" == .ok design_base

/-- Executable RTLIL transformation pass `pass_1`. -/
def pass_1 (m : YosysModule) : YosysModule :=
  let baseId := m.nextFreeBitId
  ... -- filter/replace targeted cells, keep cell & netnames sorted by name

/-- Materialized kernel-reducible module (MANDATORY for fast proofs!). -/
def design_step_1 : YosysModule :=
  yosys_eval% (pass_1 design_base)

set_option maxRecDepth 4096 in
theorem design_step_1_eq : design_step_1 = pass_1 design_base := by rfl

#guard design_step_1.isSingleClockDomain == true
#guard hasNoUnknownCells design_step_1 == true
#guard hasNoXZ design_step_1 == true
#guard parseYosysModule design_step_1.toJsonString "<top>" == .ok design_step_1
```

**Chaining passes cleanly with `syncEquiv_trans`:**
```lean
def optimize_design (m : YosysModule) : YosysModule :=
  pass_2 (pass_1 m)

def design_opt : YosysModule := design_step_2

theorem design_opt_syncEquiv :
    design_base.toStreamModule ≃_sync design_opt.toStreamModule :=
  syncEquiv_trans design_step_1_syncEquiv design_step_2_syncEquiv

#print axioms design_opt_syncEquiv
```

> **Tip:** Always sort `cells` by `fun c₁ c₂ => c₁.name ≤ c₂.name` and `netnames` by `fun a b => a.1 ≤ b.1` inside every pass so `parseYosysModule m.toJsonString "<top>" == .ok m` passes identically and `hv.cellAt i` matches `rtlil_bench.py inspect` indices!

---

## 3. Critical Performance Rules (Preventing Lean Elaboration Timeouts)

These 8 patterns are the difference between a **5-second build** and a **2M-heartbeat timeout** on 50–200 cell netlists (learned directly from `MlkemNttExample.lean` and `KyberButterflyExample.lean`):

### Rule 1: Use `hv.cellAt i`, NEVER `hv.cell "$long_name"`
On modules with >20 cells, `hv.cell "$flatten\\u_mul.$..."` linearly scans `m.cells` by string equality inside kernel reduction. Use `hv.cellAt i` using the exact 0-based indices printed by `rtlil_bench.py inspect`:
```lean
have hMul := hv.cellAt 30  -- exact index from `rtlil_bench.py inspect`
```

### Rule 2: Split `≃_sync` into Two Separate `private theorem`s
Never put both directions (`base ⊑_sync opt` and `opt ⊑_sync base`) inside one `constructor` block! Split them into two standalone `private theorem`s so Lean elaborates them concurrently with independent heartbeat budgets:
```lean
private theorem step1_base_refines_opt :
    design_base.toStreamModule ⊑_sync design_step_1.toStreamModule := by ...

private theorem step1_opt_refines_base :
    design_step_1.toStreamModule ⊑_sync design_base.toStreamModule := by ...

theorem design_step_1_syncEquiv :
    design_base.toStreamModule ≃_sync design_step_1.toStreamModule :=
  ⟨step1_base_refines_opt, step1_opt_refines_base⟩
```

### Rule 3: Use O(N) Boolean-Mask Partitioning, NEVER O(N²) `findCell?` in `by decide`
To dispatch all untouched cells in a single line (`rw [cellValid_of_agree hAgr hBits]; apply hv.2 c hInSrc`) and enumerate only the `k` new/changed cells, partition `m₁.cells` using a linear Boolean mask — factored into a **top-level `private theorem`** (never inlined in the main proof):
```lean
def filterMask {α : Type} : List α → List Bool → List α
  | [], _ | _, [] => []
  | a :: as, b :: bs => if b then a :: filterMask as bs else filterMask as bs

def maskExcept (n : Nat) (excluded : List Nat) : List Bool :=
  (List.range n).map fun i => !excluded.contains i

-- Prove once (reusable across all passes):
-- If `filterMask m₁.cells mask₁ = filterMask m₂.cells mask₂` (checked by `rfl`!)
-- and every kept cell satisfies `cellAllBits c keepPred = true` (checked by `by decide` in O(N)!),
-- then any `c ∈ m₁.cells` is EITHER `(cellAllBits c keepPred = true ∧ c ∈ m₂.cells)`
-- OR in the small explicit list of `k` modified/new cells `m₁.cells[i₁], ..., m₁.cells[iₖ]`.
```
See `bf_dir1_partition` / `bf_dir2_partition` in `Graphiti/Projects/RTLIL/MlkemNttExample.lean` (~lines 2330–2360) for a complete 70-cell example that typechecks in <0.1s.

### Rule 4: Use Structural Cell-Validity Constructors, NEVER `change evalBitsW ... = ... + ...`
Calling `change evalBitsW e t w ... = evalBitsW e t w ... + ...` on an opaque `BitVec.add`/`BitVec.sub` forces `isDefEq` to unfold `evalBitsNat` bit-by-bit and blow up heartbeats. Instead, wrap cell goals with structural equality helpers that unify `List Bit` by `rfl` **before** touching `evalBitsW`:
```lean
private theorem valid_bin_eq {e : NetEnv} {op : BinaryOp} {aS bS : Bool}
    {wA wB wY : Nat} {a a' b b' y y' : List Bit}
    (ha : a' = a := by rfl) (hb : b' = b := by rfl) (hy : y' = y := by rfl)
    (h : ∀ t, evalBitsW e t wY y' =
              evalBinaryOp op aS bS wA wB wY (evalBitsW e t wA a') (evalBitsW e t wB b')) :
    ∀ t, evalBitsW e t wY y =
         evalBinaryOp op aS bS wA wB wY (evalBitsW e t wA a) (evalBitsW e t wB b) := by
  subst ha; subst hb; subst hy; apply h
```
Write analogous 3-line helpers `valid_mux_eq`, `valid_unary_eq`, and `valid_dff_eq`.

### Rule 5: Abstract Large Witness `let e : NetEnv := ...` Before Proving `m.valid e`
If you keep a multi-branch `let e : NetEnv := fun t nid => if ... else if ...` as a local `let` while checking 15 cell validity goals, `whnf` repeatedly unfolds `e` and its nested `BitVec` closures! Instead, prove all `evalBitsW e ... = ...` and `hAgr` equations once, then **abstract `e` as an opaque free variable**:
```lean
have hExE : ∃ e' : NetEnv,
    (∀ t nid, keepPred nid = true → e' t nid = src t nid) ∧
    (∀ t, evalBitsW e' t 12 (freshNetBits baseId 12) = val1 t) ∧
    ... := ⟨e, hAgr, hVal1, ...⟩
clear hAgr hVal1 ... e
obtain ⟨e, hAgr, hVal1, ...⟩ := hExE
```
This alone cuts elaboration time by 5–20×!

### Rule 6: Fast O(1) Interval Predicates + Explicit `ite_true_of`/`ite_false_of`
For `mkBaseEnv` / `mkOptEnv` witness builders:
- Group replaced nets into contiguous ID intervals (`baseM ≤ nid && nid < baseM + W`) so `keepPred` is O(1) instead of `List.contains`.
- Never run `split_ifs` on multi-branch `NetEnv` definitions containing big `BitVec` terms! Close each branch deterministically with tiny helpers:
  ```lean
  private theorem ite_true_of  {α} {P} [Decidable P] {a b : α} (h : P) : (if P then a else b) = a := by simp [h]
  private theorem ite_false_of {α} {P} [Decidable P] {a b : α} (h : ¬P) : (if P then a else b) = b := by simp [h]
  ```
  chained with `by omega` (`rw [ite_false_of (by omega), ite_true_of (by omega), ...]`).
- When closing `evalGe_unsigned` / `evalMux_ofBool` goals, include `decide_eq_true_eq` in `simp only [...]`.

### Rule 7: Unconditional `t = 0` Power-On Witnessing for State-Reducing Rewrites
When an optimization collapses/replaces registers (e.g., 24-bit `t_reg_d1` → 8-bit `t_hi_d1` + 1-bit `t_nz_d1`), at cycle `t = 0` the circuit starts in an **arbitrary** register state `src 0`:
- Prove pure existential surjectivity lemmas over `BitVec` BEFORE the netlist proof:
  - Dir 1 (`base → opt`): `∀ baseState0, ∃ optState0, obs_opt optState0 = obs_base baseState0`
  - Dir 2 (`opt → base`): `∀ optState0, ∃ baseState0, obs_base baseState0 = obs_opt optState0`
- Use `.choose` / `.choose_spec` inside a `private noncomputable def mkWitnessEnv` for `t = 0` and the real pipeline formula for `t = t' + 1`.
- After `cases t with | zero => ... | succ t' =>`, run `dsimp only` before rewriting `match`-defined witness functions.

### Rule 8: Fail-Fast Debugging with Lowered `maxHeartbeats`
Never guess which `have` is slow! Temporarily wrap suspect blocks with `set_option maxHeartbeats 200000 in` — Lean immediately points to the exact line burning heartbeats.

---

## 4. Exporting Lean-Verified RTLIL JSON

To dump `design_opt.toJsonString` from Lean without modifying the proof file permanently:
1. Run a tiny one-off scratch script (e.g. `/tmp/export_opt.lean`):
   ```lean
   import Graphiti.Projects.RTLIL.<YourModule>
   open Graphiti.RTLIL.<YourNamespace>
   #eval IO.FS.writeFile "Graphiti/Projects/RTLIL/Verilog/<dir>/<top>_opt.json" design_opt.toJsonString
   ```
   executed via `lake env lean /tmp/export_opt.lean` from the repository root (`lakefile.toml`).
2. Immediately validate the exported JSON with `rtlil_bench.py`:
   - `python3 .agents/skills/rtlil-verified-opt/scripts/rtlil_bench.py bench --top <top> --target all --aggressive --write-verilog <top>_opt.v <top>_opt.json`
   - `python3 .agents/skills/rtlil-verified-opt/scripts/rtlil_bench.py sim --top <top> --gold <top>_base.json --gate <top>_opt.json --cycles 1000`
   - `python3 .agents/skills/rtlil-verified-opt/scripts/rtlil_bench.py equiv --top <top> --gold <top>_base.json --gate <top>_opt.json --seq 0` (combinational) or `--seq 8` (sequential)

---

## 5. Optional Layer-3 STA Closure (`TimedJson` & `CombStreamBridge`)

Once `design_opt` is finalized, close hardware timing & native Graphiti prefix-stream refinement (`⊑`) in ~25 lines:
```lean
def optCert     : STACert := sta_cert_eval% (computeSTA design_opt myTiming myInTiming)
def optCombCert : STACert := sta_cert_eval% (computeCombCert design_opt optCert)
def optOutTiming (name : String) : NetTiming := computePortTiming design_opt optCert name

set_option maxRecDepth 8192 in
theorem design_opt_sta_ok :
    checkSTA design_opt myTiming T T myInTiming optCert = true :=
  checkSTA_of_fastCheckSTA design_opt myTiming T T myInTiming optCert optCombCert (by decide)

theorem design_opt_outputs_sta_ok :
    ∀ q ∈ design_opt.outputPorts, checkPortTiming optCert q.bits (optOutTiming q.name) = true := by
  decide

theorem design_opt_prefix_refines_layer1 (clk : ClockDomain)
    (hFirst : T ≤ clk.firstEdge) (hPer : T ≤ clk.period) :
    toPrefixTimedModule design_opt myTiming clk myInTiming ⊑
    toLayer1PrefixSpec design_opt clk myInTiming optOutTiming :=
  toPrefixTimedModule_refines_layer1PrefixSpec design_opt myTiming clk
    myInTiming optCert optOutTiming design_opt_sta_ok hFirst hPer design_opt_outputs_sta_ok

#print axioms design_opt_sta_ok
#print axioms design_opt_prefix_refines_layer1
```
Choose `T` ≥ max combinational arrival time + `tSu` reported by `optCert` (typically inspect `optCert` or verify via `checkSTA` with `#eval`).

---

## 6. Scaling to Large Combinational Netlists (300–3,000+ Cells via `CombLogicOpt`)

For pure combinational logic synthesis (such as EPFL benchmarks `dec`, `adder`, `priority`), use `Graphiti.Projects.RTLIL.CombLogicOpt` instead of manual cell-by-cell witness environments:

1. **Topological DAG witness (`O(N log N)` via `BitTrie`):**
   ```lean
   set_option maxRecDepth 65536 in
   private def base_topo : List Nat := nat_list_eval% (computeTopoOrder design_base)
   private theorem base_dag_ok : checkCombDag 12 design_base base_topo = true := by decide
   ```
2. **Local cone checking (`checkCone2/3/4_sound`) over `buildOutCellTrie`:**
   - Verify local gate cones (full-adders, Sklansky prefix cells, decoder minterms, priority-chain state steps, muxes) directly against the real netlist in a single `by decide` theorem, then lift to `m.valid env` with `checkCone2_sound` / `checkCone3_sound` / `checkCone4_sound`.
   - For large OR/NOR trees (like EPFL `priority`), run a verified forward bitmask propagation pass over `BitTrie (Option (Nat × Bool))` using native kernel `Nat.lor`.
3. **One-shot `≃_sync` bridge (`combDag_syncEquiv_of_valid_spec`):**
   - Prove `base` satisfies `spec`, `opt` satisfies `spec`, and `spec` depends only on primary inputs (`inputNet_eq_of_anyPort`).
   - `combDag_syncEquiv_of_valid_spec` automatically constructs both witness `NetEnv`s via `evalCombDagTrie` and yields unconditional `design_base.toStreamModule ≃_sync design_opt.toStreamModule` with strictly `[propext, Classical.choice, Quot.sound]`!
   - **Important gotchas:**
     - Always parenthesize `^^` next to `=` (`x = (a ^^ b)`, since `^^` has lower precedence than `=` in Lean 4!).
     - Always `clear` hypotheses mentioning huge modules (`design_base`, `hS`, `hB`, `hp`, `hAll`, `hIn`) before `rcases p with ⟨pname, pdir, pbits⟩; cases pbits` or `by omega` so Lean never scans 2,500-cell terms!
     - Reference examples: `EpflDecOpt.lean` (320→1,304 cells), `EpflAdderOpt.lean` (2,541→1,789 cells), `EpflPriorityOpt.lean` (2,349→247 cells).

---

## 7. Modular Subblock Abstraction & Indexed-LRAT Full-Circuit Verification (`RtlilAbstractor` + `LratChecker`)

When optimizing **large sequential or combinational designs** using invariant-driven subblock redesign AND full-circuit cross-module sharing/resubstitution (beyond local `≤10`-input windows), use `Graphiti.Projects.RTLIL.RtlilAbstractor` and its zero-Mathlib executable core `Graphiti.Projects.RTLIL.LratChecker`:

1. **Graphiti-Style Modular Subblock Abstraction & Assume-Guarantee Replacement (`subblock_replace_under_inv_syncEquiv`):**
   - Works for **both sequential and combinational** RTLIL modules (`YosysModule`).
   - Partition `mSrc` into `ctxCells` (abstracted untouched blocks) + `subCells` (active subblock), prove `ctxCells` implies an interface invariant `Inv : NetEnv → Prop`, prove `optCells` refines `subCells` bidirectionally under `Inv` (preserving context/port wires `P`), and conclude unconditional whole-circuit `mDst.toStreamModule ≃_sync mSrc.toStreamModule`!
   - Compose arbitrary sequences of modular subblock rewrites and full-circuit cross-module passes via `crossModule_inv_chain_syncEquiv`.

2. **Arbitrary-Width Circuit Invariant Verification (`checkInvProof_sound`):**
   - Certify any combinational circuit invariant clause on `mSrc` — constant wires (`[¬n]`), cross-module signal equivalences (`[¬a, b]` & `[a, ¬b]`), mutual-exclusion / one-hot SDCs (`[¬s₀, ¬s₁]`), backbone implications (`[¬F, x_i]`), or ODCs — via indexed LRAT/RUP derivations (`checkInvProof`), regardless of cone input width (e.g., 155-input cones!).

3. **Full-Circuit & Cross-Module Combinational Equivalence (`checkLratEquiv_syncEquiv`):**
   - For ANY combinational `mSrc` (`$not`, `$pos`, `$and`, `$or`, `$xor`, `$lut` `WIDTH ≤ 6`) and any deeply restructured `mDst` sharing exact `inputPorts` and interface (`mDst.sameInterface mSrc = true`), `checkLratEquiv mSrc mDst cert = true` unconditionally yields:
     ```lean
     mDst.toStreamModule ≃_sync mSrc.toStreamModule
     ```
     with `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.
   - **Exact CNF / CID Alignment Rules:**
     - `shift > maxSrcNet`; every net bit ID in `mSrc` and `mDst` is `≥ 2`.
     - `cid 0` is `[1]` (variable `0` pinned to `false`).
     - Next come paired `inputPorts` equality clauses (lexicographical port order matching `Lean.Json.obj`), then `mSrc.cells` (lexicographical cell key order), then `mDst.cells` (lexicographical cell key order, with `$lut` rows emitted in **descending** minterm order `idx = 2^w - 1` down to `0` matching `lutAllClausesAux`).
     - Emit internal simulation-guided fraiging cutpoints (`src == src` + `dst == src`) before output clauses, backward-trim LRAT hints from the target output CIDs, and emit `d <cids>` deletions after last use to bound `ClauseDB` memory.

4. **Fast Native `-O3` Verification via Zero-Mathlib `LratChecker.lean`:**
   - Because `LratChecker.lean` imports ONLY `Graphiti.Projects.RTLIL.JsonImport` and `Std.Data.HashMap` (zero Mathlib / Batteries runtime dependencies), any driver calling `LratChecker.checkLratEquiv` compiles to a native `-O3` binary in ~2 seconds:
     ```bash
     lake env lean -R <dir> -c <dir>/check_lrat.c <dir>/check_lrat.lean
     lake env leanc -O3 -o <dir>/check_lrat_bin <dir>/check_lrat.c \
       .lake/build/ir/Graphiti/Projects/RTLIL/LratChecker.c \
       .lake/build/ir/Graphiti/Projects/RTLIL/JsonImport.c
     ```
   - On 103,337-cell `mem_ctrl` (`>600,000` LRAT steps), the native binary executes the exact formally-proven `LratChecker.checkLratEquiv` in ~9 seconds!

---

## 8. Certified 3-Phase Abstraction-Lifting Flow (`Reverse-Engineer & Lift → Invariant Opt → Lower`)

When starting from a flattened gate-level netlist (like EPFL `mem_ctrl`'s 103,337 anonymous `$and`/`$not` gates), trying to instantiate high-level algebraic theorems directly on raw gate soup is impractical because the high-level operators (`mux4`, `eq`, `xor8`, `S66`) and context invariants (`atMostOne4`, dead selectors) are buried inside hundreds of raw gates. Instead, compose all three phases inside Lean via `RtlilAbstractor.three_phase_lift_opt_lower_syncEquiv` and `lrat_ctx_inv_subblock_replace_syncEquiv`:

1. **Phase 1 — Reverse-Engineer & Certified Operator Lifting (Local `LratChecker`):**
   - Identify recurring word-level/microarchitectural blocks (wide comparators, one-hot MUX banks, wide one-hot FSM state checks, parity trees, bank-config selectors) and abstract each gate-soup cone into a clean macro/operator subblock (`mRaw → mLifted`).
   - Certify each lifted operator locally via `LratChecker.checkLratEquiv` (`checkLratEquiv_syncEquiv`) and certify context invariants (e.g., `atMostOne4`, `sel111 = 0`) locally via `LratChecker.checkInvProof` (`checkInvProof_cells_sound` → `lrat_ctx_inv_subblock_replace_syncEquiv`).
2. **Phase 2 — Raised-Abstraction Invariant Redesign (`EpflMemCtrlOpt.lean` Pattern, Zero SAT Needed!):**
   - Once operators and invariants are raised to structured form, prove modular hardware-designer rewrites directly in Lean 4:
     - *Direct Native `$lut` Semantics (`lut_eval_bit`):* extract single-bit `$lut` semantics via `congrArg BitVec.toNat` (NOT `getLsbD 0`) + `cases h1 : evalBitAt (env t) y <;> cases h2 : mask.testBit ... <;> simp [h1, h2] at h0 ⊢`.
     - *Reusable Hardware Invariants:* bit/vector algebraic identities (`muxBeforeCompare_vec_eq`, `onehot4_to_binary_mux4_eq`, `mux12_two_level_binary_eq`, `crossModule_mA_parity_reuse_eq`, `premux_4byte_parity_depth4_eq`, `bankConfig_vec_premux_subst_eq`), exhaustive 6-LUT mask specs via `cases ... <;> decide`, parametric wide-vector theorems (`block6_amo_ex1_nor_s66_eq`, `block6_ex1_nor_fold_eq`), and Depth-4 gated cofactor folding (`gated_cofactor_depth4_fold_eq`).
   - Bridge each subblock redesign into whole-circuit `≃_sync` via `subblock_replace_under_inv_syncEquiv` / `lrat_ctx_inv_subblock_replace_syncEquiv`, and chain stages with `syncEquiv_trans`.
3. **Phase 3 — Certified Lowering & Local 6-LUT Compression (`LratChecker` / `VerifiedLutOpt`):**
   - Lower the redesigned circuit (`mArch → mFinal`) through local 6-LUT ODC/AC compression and close the end-to-end equivalence `mFinal.toStreamModule ≃_sync mRaw.toStreamModule` with `three_phase_lift_opt_lower_syncEquiv` / `checkLratEquiv_syncEquiv` (zero unverified Python or C in the TCB!).
   - **Small Lean 4 Pitfalls to Watch:**
     - Never pass `exact`; use `apply`, `simp`, `grind`, `omega`, `decide`, `rfl`.
     - When proving `foldr` append lemmas (`evalCube_append`, `evalSop_append`), use `simp only [..., List.cons_append, List.foldr_cons]` and `change ...; rw [ih]; grind` rather than `simp [def, ih]` (which unfolds `List.foldr_append` prematurely).
     - Keep `List.all` predicates folded when rewriting with an inductive hypothesis (`by_cases hc : ...`), then unfold (`simp [allZero, hc]`).
