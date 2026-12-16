/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.VerifiedLutOpt
import Graphiti.Projects.RTLIL.LratChecker

/-!
# Modular RTLIL Subblock Abstractor & Invariant-Driven Cross-Module Verifier (`RtlilAbstractor`)

Bridges Graphiti's modular abstraction / concretisation methodology (`Abstraction.run` /
`Concretisation.run`) with invariant-driven **per-subblock AND cross-module / full-circuit**
hardware optimization on Yosys RTLIL netlists.

## Architecture
1. **Modular Subblock Abstraction & Assume-Guarantee Composition (Section 1)**:
   - Partition a `YosysModule` into an active subblock `subCells` and an abstracted context
     `ctxCells` (untouched modules).
   - Establish an interface / cross-module invariant `Inv : NetEnv → Prop` from `ctxCells`
     (e.g., one-hot chip-selects, mutually exclusive enables, cross-module signal sharing,
     or constant/dead signals).
   - Redesign `subCells` into `optCells` assuming `Inv`, and concretise back into the full
     circuit via **`subblock_replace_under_inv_syncEquiv`**, obtaining unconditional
     whole-circuit `≃_sync` (works for both combinational and sequential RTLIL modules!).
   - Compose multi-stage modular + full-circuit cross-module rewrites via
     **`crossModule_inv_chain_syncEquiv`**.

2. **Kernel-Checked Indexed LRAT / RUP Invariant & Equivalence Engine (Sections 2–4)**:
   - Translates any combinational RTLIL netlist (`$not`, `$pos`, `$and`, `$or`, `$xor`, `$lut`)
     into Tseitin CNF clauses (`cellToCnf`).
   - Verifies arbitrary **cross-module invariants** of arbitrary input width (constants,
     cross-module signal equivalences, mutual-exclusion / one-hot clauses, observability &
     satisfiability don't-cares, register-bank Shannon control/data splits) via indexed RUP
     unit propagation (`checkRupStep` / `runLratSteps`), retaining proven invariants in the
     clause database for downstream subblock and cross-module rewrites.
   - **`checkInvProof_sound`**: certifies any circuit invariant clause on `mSrc`.
   - **`checkLratEquiv_syncEquiv`**: unconditionally proves `mDst.toStreamModule ≃_sync mSrc.toStreamModule`
     for ANY two combinational RTLIL modules certified by an LRAT invariant/equivalence proof.

All proofs use zero `exact`, zero `sorry`, zero `bv_decide`, zero `native_decide`,
and depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.Abstractor

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.VerifiedLutOpt
open Graphiti.RTLIL.LratChecker hiding
  combGateInfo bitsDefined checkCombCells maxBitNet maxPortNet maxCellNet
  initInputDefined checkCombDag checkAllCovered reorderModule checkCombDagOrder pairPortBits

private theorem lrat_combGateInfo_eq (sp : CellSpec) :
    LratChecker.combGateInfo sp = VerifiedLutOpt.combGateInfo sp := by
  cases sp <;> rfl

private theorem lrat_bitsDefined_eq (d : Array Bool) (bs : List Bit) :
    LratChecker.bitsDefined d bs = VerifiedLutOpt.bitsDefined d bs := by
  rfl

private theorem lrat_checkCombCells_eq (d : Array Bool) (cs : List Cell) :
    LratChecker.checkCombCells d cs = VerifiedLutOpt.checkCombCells d cs := by
  induction cs generalizing d with
  | nil => rfl
  | cons c cs ih =>
    simp only [LratChecker.checkCombCells, VerifiedLutOpt.checkCombCells, lrat_combGateInfo_eq, lrat_bitsDefined_eq]
    cases VerifiedLutOpt.combGateInfo c.spec with
    | none => rfl
    | some p =>
      rcases p with ⟨y, ins⟩
      dsimp only
      by_cases h : 2 ≤ y ∧ y < d.size
      · simp only [h, ↓reduceDIte]
        by_cases h2 : (!d[y] && VerifiedLutOpt.bitsDefined d ins) = true
        · simp only [h2, ↓reduceIte]; apply ih
        · simp [h2]
      · simp [h]

private theorem lrat_maxBitNet_eq : LratChecker.maxBitNet = VerifiedLutOpt.maxBitNet := by
  funext acc b; cases b <;> rfl

private theorem lrat_maxPortNet_eq (m : YosysModule) :
    LratChecker.maxPortNet m = VerifiedLutOpt.maxPortNet m := by
  simp [LratChecker.maxPortNet, VerifiedLutOpt.maxPortNet, lrat_maxBitNet_eq]

private theorem lrat_maxCellNet_eq (m : YosysModule) :
    LratChecker.maxCellNet m = VerifiedLutOpt.maxCellNet m := by
  simp only [LratChecker.maxCellNet, VerifiedLutOpt.maxCellNet, lrat_maxPortNet_eq]; rfl

private theorem lrat_initInputDefined_eq (m : YosysModule) :
    LratChecker.initInputDefined m = VerifiedLutOpt.initInputDefined m := by
  simp only [LratChecker.initInputDefined, VerifiedLutOpt.initInputDefined, lrat_maxCellNet_eq]; rfl

private theorem lrat_checkCombDag_eq (m : YosysModule) :
    LratChecker.checkCombDag m = VerifiedLutOpt.checkCombDag m := by
  simp only [LratChecker.checkCombDag, VerifiedLutOpt.checkCombDag, lrat_initInputDefined_eq]
  cases m.inits.isEmpty <;> [rfl; cases VerifiedLutOpt.initInputDefined m <;> [rfl; apply lrat_checkCombCells_eq]]

private theorem lrat_checkAllCovered_eq (n : Nat) (ord : List Nat) :
    LratChecker.checkAllCovered n ord = VerifiedLutOpt.checkAllCovered n ord := by
  rfl

private theorem lrat_reorderModule_eq (m : YosysModule) (ord : List Nat) :
    LratChecker.reorderModule m ord = VerifiedLutOpt.reorderModule m ord := by
  rfl

private theorem lrat_checkCombDagOrder_eq (m : YosysModule) (ord : List Nat) :
    LratChecker.checkCombDagOrder m ord = VerifiedLutOpt.checkCombDagOrder m ord := by
  simp [LratChecker.checkCombDagOrder, VerifiedLutOpt.checkCombDagOrder,
    lrat_checkAllCovered_eq, lrat_reorderModule_eq, lrat_checkCombDag_eq]

private theorem lrat_pairPortBits_eq (ps₁ ps₂ : List Port) :
    LratChecker.pairPortBits ps₁ ps₂ = VerifiedLutOpt.pairPortBits ps₁ ps₂ := by
  induction ps₁ generalizing ps₂ with
  | nil => cases ps₂ <;> rfl
  | cons p₁ ps₁ ih =>
    cases ps₂ with
    | nil => rfl
    | cons p₂ ps₂ => simp [LratChecker.pairPortBits, VerifiedLutOpt.pairPortBits, ih ps₂]

/-! ## 1. Graphiti-Style Subblock Abstraction, Concretisation & Assume-Guarantee Composition -/

/-- Validity of a subset of RTLIL cells (a subblock or abstracted context). -/
def cellsValid (cells : List Cell) (env : NetEnv) : Prop :=
  ∀ c ∈ cells, cellValid env c

/-- Validity of a list of register initializers (`(netId, initVal)`). -/
def initsValid (inits : List (Nat × Bool)) (env : NetEnv) : Prop :=
  ∀ p ∈ inits, env 0 p.1 = p.2

/-- Two `NetEnv`s agree on all net IDs satisfying predicate `P`. -/
def envAgreeOn (P : Nat → Prop) (env₁ env₂ : NetEnv) : Prop :=
  ∀ nid, P nid → ∀ t, env₁ t nid = env₂ t nid

/-- A single `Bit` is covered by net predicate `P`. -/
def bitCovered (P : Nat → Prop) : Bit → Prop
  | .zero    => True
  | .one     => True
  | .net nid => P nid
  | .x       => P 0
  | .z       => P 1

/-- A net predicate `P` covers every bit appearing in `bs`. -/
def bitsCovered (P : Nat → Prop) (bs : List Bit) : Prop :=
  ∀ b ∈ bs, bitCovered P b

/-- Concretising an optimized subblock `optCells` back into module `m` alongside untouched
    context `ctxCells`, preserving all external ports and initializers. -/
def concretiseSubblock (m : YosysModule) (ctxCells optCells : List Cell) : YosysModule :=
  { m with cells := optCells ++ ctxCells }

private theorem evalBit_congr_on {P : Nat → Prop} {env₁ env₂ : NetEnv}
    (hAg : envAgreeOn P env₁ env₂) (b : Bit) (hb : bitCovered P b) (t : Nat) :
    evalBit env₁ t b = evalBit env₂ t b := by
  cases b with
  | zero | one => rfl
  | net nid => apply hAg nid hb t
  | x => apply hAg 0 hb t
  | z => apply hAg 1 hb t

private theorem evalBitsNat_congr_on {P : Nat → Prop} {env₁ env₂ : NetEnv}
    (hAg : envAgreeOn P env₁ env₂) (bs : List Bit) (hb : bitsCovered P bs) (t : Nat) :
    evalBitsNat env₁ t bs = evalBitsNat env₂ t bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [evalBitsNat]
    have h1 := evalBit_congr_on hAg b (hb b (by simp)) t
    have h2 := ih (fun x hx => hb x (by simp [hx]))
    rw [h1, h2]

private theorem evalBitsW_congr_on {P : Nat → Prop} {env₁ env₂ : NetEnv}
    (hAg : envAgreeOn P env₁ env₂) (w : Nat) (bs : List Bit) (hb : bitsCovered P bs) (t : Nat) :
    evalBitsW env₁ t w bs = evalBitsW env₂ t w bs := by
  simp only [evalBitsW, evalBitsNat_congr_on hAg bs hb t]

private theorem portSignals_agree_of_envAgreeOn {P : Nat → Prop} {env₁ env₂ : NetEnv}
    (hAg : envAgreeOn P env₁ env₂) (ps : List Port)
    (hCov : ∀ p ∈ ps, bitsCovered P p.bits) :
    List.Forall₂ (fun p₁ p₂ => ∀ t, evalBitsW env₁ t p₁.bits.length p₁.bits =
      evalBitsW env₂ t p₁.bits.length p₂.bits) ps ps := by
  induction ps with
  | nil => constructor
  | cons p ps ih =>
    constructor
    · intro t
      apply evalBitsW_congr_on hAg p.bits.length p.bits (hCov p (by simp)) t
    · apply ih (fun q hq => hCov q (by simp [hq]))

private theorem concretise_sameInterface (m : YosysModule) (ctxCells optCells : List Cell) :
    (concretiseSubblock m ctxCells optCells).sameInterface m = true := by
  simp [concretiseSubblock, YosysModule.sameInterface, YosysModule.inputPorts, YosysModule.outputPorts]

/-- **Modular Subblock Abstraction & Assume-Guarantee Replacement Theorem**:
    Given a `YosysModule m` partitioned into active subblock `subCells` and abstracted context
    `ctxCells`, suppose:
    1. `hCtxInv`: the abstracted context `ctxCells` establishes interface invariant `Inv`.
    2. `hCtxPres` & `hInitsPres`: validity of `ctxCells` and `m.inits` depends only on `boundary` nets
       (which also cover all module ports).
    3. `hFwd` & `hBwd`: assuming `Inv`, `optCells` and `subCells` are behaviorally equivalent
       on `boundary` nets (allowing arbitrary fresh internal nets inside `optCells`).

    Then concretising `optCells` back into `m` unconditionally preserves full Graphiti
    synchronous behavioral equivalence `≃_sync`! -/
theorem subblock_replace_under_inv_syncEquiv
    (m : YosysModule) (subCells ctxCells optCells : List Cell)
    (boundary : Nat → Prop) (Inv : NetEnv → Prop)
    (hPart : ∀ c, c ∈ m.cells ↔ c ∈ subCells ∨ c ∈ ctxCells)
    (hPortsCov : ∀ p ∈ m.ports, bitsCovered boundary p.bits)
    (hCtxInv : ∀ env, cellsValid ctxCells env → Inv env)
    (hCtxPres : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      (cellsValid ctxCells env₁ ↔ cellsValid ctxCells env₂))
    (hInitsPres : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      (initsValid m.inits env₁ ↔ initsValid m.inits env₂))
    (hFwd : ∀ env, Inv env → cellsValid subCells env →
      ∃ env', envAgreeOn boundary env' env ∧ cellsValid optCells env')
    (hBwd : ∀ env, Inv env → cellsValid optCells env →
      ∃ env', envAgreeOn boundary env' env ∧ cellsValid subCells env') :
    (concretiseSubblock m ctxCells optCells).toStreamModule ≃_sync m.toStreamModule := by
  have hIface : (concretiseSubblock m ctxCells optCells).sameInterface m = true :=
    concretise_sameInterface m ctxCells optCells
  have hIfaceSym : m.sameInterface (concretiseSubblock m ctxCells optCells) = true :=
    sameInterface_symm hIface
  have hInCov : ∀ p ∈ m.inputPorts, bitsCovered boundary p.bits := by
    intro p hp
    apply hPortsCov p
    simp only [YosysModule.inputPorts, List.mem_filter] at hp
    apply hp.1
  have hOutCov : ∀ p ∈ m.outputPorts, bitsCovered boundary p.bits := by
    intro p hp
    apply hPortsCov p
    simp only [YosysModule.outputPorts, List.mem_filter] at hp
    apply hp.1
  constructor
  · -- Direction 1: `concretiseSubblock m ctxCells optCells ⊑_sync m`
    apply toStreamModule_syncRefines (concretiseSubblock m ctxCells optCells) m hIface
    intro envOpt hvOpt
    have hInitsOpt : initsValid m.inits envOpt := hvOpt.1
    have hOptV : cellsValid optCells envOpt := fun c hc =>
      hvOpt.2 c (by simp [concretiseSubblock, hc])
    have hCtxV : cellsValid ctxCells envOpt := fun c hc =>
      hvOpt.2 c (by simp [concretiseSubblock, hc])
    have hInv : Inv envOpt := hCtxInv envOpt hCtxV
    rcases hBwd envOpt hInv hOptV with ⟨envOrig, hAg, hSubV⟩
    have hAgSym : envAgreeOn boundary envOpt envOrig := fun nid hn t => (hAg nid hn t).symm
    have hCtxOrig : cellsValid ctxCells envOrig := (hCtxPres envOrig envOpt hAg).mpr hCtxV
    have hInitsOrig : initsValid m.inits envOrig := (hInitsPres envOrig envOpt hAg).mpr hInitsOpt
    refine ⟨envOrig, ⟨hInitsOrig, ?_⟩, ?_, ?_⟩
    · intro c hc
      cases (hPart c).mp hc with
      | inl hs => apply hSubV c hs
      | inr hx => apply hCtxOrig c hx
    · apply portSignals_agree_of_envAgreeOn hAgSym m.inputPorts hInCov
    · apply portSignals_agree_of_envAgreeOn hAgSym m.outputPorts hOutCov
  · -- Direction 2: `m ⊑_sync concretiseSubblock m ctxCells optCells`
    apply toStreamModule_syncRefines m (concretiseSubblock m ctxCells optCells) hIfaceSym
    intro envOrig hvOrig
    have hInitsOrig : initsValid m.inits envOrig := hvOrig.1
    have hSubV : cellsValid subCells envOrig := fun c hc =>
      hvOrig.2 c ((hPart c).mpr (Or.inl hc))
    have hCtxV : cellsValid ctxCells envOrig := fun c hc =>
      hvOrig.2 c ((hPart c).mpr (Or.inr hc))
    have hInv : Inv envOrig := hCtxInv envOrig hCtxV
    rcases hFwd envOrig hInv hSubV with ⟨envOpt, hAg, hOptV⟩
    have hAgSym : envAgreeOn boundary envOrig envOpt := fun nid hn t => (hAg nid hn t).symm
    have hCtxOpt : cellsValid ctxCells envOpt := (hCtxPres envOpt envOrig hAg).mpr hCtxV
    have hInitsOpt : initsValid m.inits envOpt := (hInitsPres envOpt envOrig hAg).mpr hInitsOrig
    refine ⟨envOpt, ⟨hInitsOpt, ?_⟩, ?_, ?_⟩
    · intro c hc
      simp only [concretiseSubblock, List.mem_append] at hc
      cases hc with
      | inl ho => apply hOptV c ho
      | inr hx => apply hCtxOpt c hx
    · apply portSignals_agree_of_envAgreeOn hAgSym m.inputPorts hInCov
    · apply portSignals_agree_of_envAgreeOn hAgSym m.outputPorts hOutCov

/-- **Transitive Multi-Stage Composition Theorem** for chaining modular subblock redesigns
    and full-circuit cross-module invariant rewrites. -/
theorem crossModule_inv_chain_syncEquiv :
    ∀ (ms : List YosysModule) (mFirst mLast : YosysModule),
      ms.head? = some mFirst →
      ms.getLast? = some mLast →
      ms.Pairwise (fun a b => b.toStreamModule ≃_sync a.toStreamModule) →
      mLast.toStreamModule ≃_sync mFirst.toStreamModule := by
  intro ms
  induction ms with
  | nil => intro _ _ h; simp at h
  | cons a rest ih =>
    intro mFirst mLast hHead hLast hPw
    simp only [List.head?_cons, Option.some.injEq] at hHead
    subst hHead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hLast
      subst hLast
      apply syncEquiv_refl
    | cons b tl =>
      simp only [List.pairwise_cons] at hPw
      have hLastMem : mLast ∈ b :: tl := List.mem_of_getLast? (by simpa using hLast)
      apply hPw.1 mLast hLastMem

/-! ## 1b. Sequential Protocol & Inductive-Invariant Subblock Abstraction -/

/-- Decidable check that a `Bit` satisfies net-ID predicate `p`. -/
@[inline] def bitPred (p : Nat → Bool) : Bit → Bool
  | .zero    => true
  | .one     => true
  | .net nid => p nid
  | .x       => p 0
  | .z       => p 1

/-- Decidable check that every bit in `bs` satisfies `p`. -/
@[inline] def bitsPred (p : Nat → Bool) (bs : List Bit) : Bool :=
  bs.all (bitPred p)

/-- Decidable check that every net bit referenced by cell `c` satisfies `p`. -/
def cellBitsPred (p : Nat → Bool) (c : Cell) : Bool :=
  match c.spec with
  | .unary _ _ _ _ a y => bitsPred p a && bitsPred p y
  | .binary _ _ _ _ _ _ a b y => bitsPred p a && bitsPred p b && bitsPred p y
  | .mux _ a b s y => bitsPred p a && bitsPred p b && bitsPred p s && bitsPred p y
  | .pmux _ _ a b s y => bitsPred p a && bitsPred p b && bitsPred p s && bitsPred p y
  | .lut _ _ a y => bitsPred p a && bitsPred p y
  | .ff _ d q => bitsPred p d && bitsPred p q
  | .dff _ _ _ d q => bitsPred p d && bitsPred p q
  | .dffe _ _ _ _ d en q => bitsPred p d && bitsPred p en && bitsPred p q
  | .sdff _ _ _ _ _ d srst q => bitsPred p d && bitsPred p srst && bitsPred p q
  | .sdffe _ _ _ _ _ _ d en srst q => bitsPred p d && bitsPred p en && bitsPred p srst && bitsPred p q
  | .sdffce _ _ _ _ _ _ d en srst q => bitsPred p d && bitsPred p en && bitsPred p srst && bitsPred p q
  | .mem _ _ _ _ _ _ _ => false
  | .unknown _ => true

private theorem bitCovered_of_bitPred {p : Nat → Bool} {b : Bit} (h : bitPred p b = true) :
    bitCovered (fun n => p n = true) b := by
  cases b <;> simp [bitPred, bitCovered] at h ⊢ <;> assumption

theorem bitsCovered_of_bitsPred {p : Nat → Bool} {bs : List Bit} (h : bitsPred p bs = true) :
    bitsCovered (fun n => p n = true) bs := by
  intro b hb
  simp only [bitsPred, List.all_eq_true] at h
  apply bitCovered_of_bitPred (h b hb)

/-- Any cell whose bits all satisfy `p` has identical `cellValid` semantics on any two
    `NetEnv`s agreeing on `p`. -/
theorem cellValid_congr_on {p : Nat → Bool} {env₁ env₂ : NetEnv} {c : Cell}
    (hAg : envAgreeOn (fun n => p n = true) env₁ env₂)
    (hCov : cellBitsPred p c = true) :
    cellValid env₁ c ↔ cellValid env₂ c := by
  have heq : ∀ (w : Nat) (bs : List Bit), bitsPred p bs = true → ∀ t,
      evalBitsW env₁ t w bs = evalBitsW env₂ t w bs := fun w bs hb t =>
    evalBitsW_congr_on hAg w bs (bitsCovered_of_bitsPred hb) t
  cases hsp : c.spec with
  | unary op aS wA wY a y =>
    simp only [cellBitsPred, hsp, Bool.and_eq_true] at hCov
    simp only [cellValid, hsp]
    constructor <;> intro h t <;> have ht := h t <;>
      rw [heq wY y hCov.2 t, heq wA a hCov.1 t] at * <;> apply ht
  | binary op aS bS wA wB wY a b y =>
    simp only [cellBitsPred, hsp, Bool.and_eq_true] at hCov
    simp only [cellValid, hsp]
    constructor <;> intro h t <;> have ht := h t <;>
      rw [heq wY y hCov.2 t, heq wA a hCov.1.1 t, heq wB b hCov.1.2 t] at * <;> apply ht
  | mux w a b s y =>
    simp only [cellBitsPred, hsp, Bool.and_eq_true] at hCov
    simp only [cellValid, hsp]
    constructor <;> intro h t <;> have ht := h t <;>
      rw [heq w y hCov.2 t, heq w a hCov.1.1.1 t, heq w b hCov.1.1.2 t, heq 1 s hCov.1.2 t] at * <;> apply ht
  | pmux w sw a b s y =>
    simp only [cellBitsPred, hsp, Bool.and_eq_true] at hCov
    simp only [cellValid, hsp]
    constructor <;> intro h t <;> have ht := h t <;>
      rw [heq w y hCov.2 t, heq w a hCov.1.1.1 t, heq (sw * w) b hCov.1.1.2 t, heq sw s hCov.1.2 t] at * <;> apply ht
  | lut w mask a y =>
    simp only [cellBitsPred, hsp, Bool.and_eq_true] at hCov
    simp only [cellValid, hsp]
    constructor <;> intro h t <;> have ht := h t <;>
      rw [heq 1 y hCov.2 t, heq w a hCov.1 t] at * <;> apply ht
  | ff w d q =>
    simp only [cellBitsPred, hsp, Bool.and_eq_true] at hCov
    simp only [cellValid, hsp]
    constructor <;> intro h t <;> have ht := h t <;>
      rw [heq w q hCov.2 (t + 1), heq w d hCov.1 t] at * <;> apply ht
  | dff w clkPol clk d q =>
    simp only [cellBitsPred, hsp, Bool.and_eq_true] at hCov
    simp only [cellValid, hsp]
    constructor <;> intro h t <;> have ht := h t <;>
      rw [heq w q hCov.2 (t + 1), heq w d hCov.1 t] at * <;> apply ht
  | dffe w clkPol enPol clk d en q =>
    simp only [cellBitsPred, hsp, Bool.and_eq_true] at hCov
    simp only [cellValid, hsp]
    constructor <;> intro h t <;> have ht := h t <;>
      rw [heq w q hCov.2 (t + 1), heq w q hCov.2 t, heq w d hCov.1.1 t, heq 1 en hCov.1.2 t] at * <;> apply ht
  | sdff w clkPol srstPol srstVal clk d srst q =>
    simp only [cellBitsPred, hsp, Bool.and_eq_true] at hCov
    simp only [cellValid, hsp]
    constructor <;> intro h t <;> have ht := h t <;>
      rw [heq w q hCov.2 (t + 1), heq w q hCov.2 t, heq w d hCov.1.1 t, heq 1 srst hCov.1.2 t] at * <;> apply ht
  | sdffe w clkPol srstPol enPol srstVal clk d en srst q =>
    simp only [cellBitsPred, hsp, Bool.and_eq_true] at hCov
    simp only [cellValid, hsp]
    constructor <;> intro h t <;> have ht := h t <;>
      rw [heq w q hCov.2 (t + 1), heq w q hCov.2 t, heq w d hCov.1.1.1 t, heq 1 en hCov.1.1.2 t,
          heq 1 srst hCov.1.2 t] at * <;> apply ht
  | sdffce w clkPol srstPol enPol srstVal clk d en srst q =>
    simp only [cellBitsPred, hsp, Bool.and_eq_true] at hCov
    simp only [cellValid, hsp]
    constructor <;> intro h t <;> have ht := h t <;>
      rw [heq w q hCov.2 (t + 1), heq w q hCov.2 t, heq w d hCov.1.1.1 t, heq 1 en hCov.1.1.2 t,
          heq 1 srst hCov.1.2 t] at * <;> apply ht
  | mem _ _ _ _ _ _ _ => simp [cellBitsPred, hsp] at hCov
  | unknown _ => simp [cellValid, hsp]

theorem cellsValid_congr_on {p : Nat → Bool} {env₁ env₂ : NetEnv} {cells : List Cell}
    (hAg : envAgreeOn (fun n => p n = true) env₁ env₂)
    (hCov : cells.all (cellBitsPred p) = true) :
    cellsValid cells env₁ ↔ cellsValid cells env₂ := by
  simp only [List.all_eq_true] at hCov
  constructor
  · intro hv c hc; apply (cellValid_congr_on hAg (hCov c hc)).mp (hv c hc)
  · intro hv c hc; apply (cellValid_congr_on hAg (hCov c hc)).mpr (hv c hc)

theorem initsValid_congr_on {p : Nat → Bool} {env₁ env₂ : NetEnv} {inits : List (Nat × Bool)}
    (hAg : envAgreeOn (fun n => p n = true) env₁ env₂)
    (hCov : inits.all (fun q => p q.1) = true) :
    initsValid inits env₁ ↔ initsValid inits env₂ := by
  simp only [List.all_eq_true] at hCov
  constructor
  · intro hv q hq; rw [← hAg q.1 (hCov q hq) 0]; apply hv q hq
  · intro hv q hq; rw [hAg q.1 (hCov q hq) 0]; apply hv q hq

/-- Lift a `YosysModule` to a Graphiti `StringModule NetEnv` restricted to environments
    satisfying sequential protocol/reset assumption `EnvAssump` (e.g., synchronous reset at `t = 0`
    and valid bus/RF handshake). -/
def _root_.Graphiti.RTLIL.Json.YosysModule.toStreamModuleUnder (m : YosysModule)
    (EnvAssump : NetEnv → Prop) : StringModule NetEnv :=
  { m.toStreamModule with init_state := fun env => m.valid env ∧ EnvAssump env }

instance statelessIO_toStreamModuleUnder (m : YosysModule) (EnvAssump : NetEnv → Prop) :
    StatelessIO (m.toStreamModuleUnder EnvAssump) where
  inputs_stateless := (statelessIO_toStreamModule m).inputs_stateless
  outputs_stateless := (statelessIO_toStreamModule m).outputs_stateless

@[simp] theorem syncValid_toStreamModuleUnder {m : YosysModule} {EnvAssump : NetEnv → Prop}
    {env : NetEnv} :
    syncValid (m.toStreamModuleUnder EnvAssump) env ↔ m.valid env ∧ EnvAssump env := by
  simp [syncValid, YosysModule.toStreamModuleUnder, YosysModule.toStreamModule]

private def portListMap (ps : List Port) : PortMap String (RelIO NetEnv) :=
  (ps.map fun p =>
    ((↑p.name : InternalPort String),
      (⟨BVSignal p.bits.length, fun env tok env' =>
        env' = env ∧ tok = fun t => evalBits env t p.bits⟩ : RelIO NetEnv))).toAssocList

private theorem portList_eval_transfer (ps : List Port) (env₁ env₂ : NetEnv)
    (hEq : ∀ p ∈ ps, ∀ t, evalBits env₁ t p.bits = evalBits env₂ t p.bits) :
    ∀ (ident : InternalPort String) (v : Σ T : Type, T),
      (∃ h : ((portListMap ps).getIO ident).1 = v.1,
        ((portListMap ps).getIO ident).2 env₁ (h.mpr v.2) env₁) →
      (∃ h : ((portListMap ps).getIO ident).1 = v.1,
        ((portListMap ps).getIO ident).2 env₂ (h.mpr v.2) env₂) := by
  induction ps with
  | nil =>
    intro ident v hp
    have hget : (portListMap []).getIO ident = ⟨PUnit, fun _ _ _ => False⟩ := by
      simp [portListMap, List.toAssocList, PortMap.getIO, Batteries.AssocList.find?]
    rw [hget] at hp
    rcases hp with ⟨_, hR⟩
    cases hR
  | cons p ps ih =>
    intro ident v hp
    have hpEq : (fun t => evalBits env₁ t p.bits) = (fun t => evalBits env₂ t p.bits) :=
      funext (hEq p (by simp))
    have htlEq : ∀ q ∈ ps, ∀ t, evalBits env₁ t q.bits = evalBits env₂ t q.bits :=
      fun q hq => hEq q (by simp [hq])
    by_cases heq : ((↑p.name : InternalPort String) == ident) = true
    · have hget : (portListMap (p :: ps)).getIO ident =
          ⟨BVSignal p.bits.length, fun env tok env' =>
            env' = env ∧ tok = fun t => evalBits env t p.bits⟩ := by
        simp [portListMap, List.toAssocList, PortMap.getIO, Batteries.AssocList.find?, heq]
      rw [hget] at hp ⊢
      rcases hp with ⟨hT, _, hval⟩
      refine ⟨hT, rfl, ?_⟩
      rw [← hpEq]
      apply hval
    · have hfalse : ((↑p.name : InternalPort String) == ident) = false := by
        cases h : ((↑p.name : InternalPort String) == ident) <;> simp [h] at heq ⊢
      have hget : (portListMap (p :: ps)).getIO ident = (portListMap ps).getIO ident := by
        simp [portListMap, List.toAssocList, PortMap.getIO, Batteries.AssocList.find?, hfalse]
      rw [hget] at hp ⊢
      apply ih htlEq ident v hp

/-- Same-port refinement helper for protocol-guarded `YosysModule.toStreamModuleUnder`. -/
theorem toStreamModuleUnder_syncRefines_samePorts (m₁ m₂ : YosysModule)
    (Env₁ Env₂ : NetEnv → Prop) (hPorts : m₁.ports = m₂.ports)
    (hSim : ∀ env₁, m₁.valid env₁ → Env₁ env₁ →
      ∃ env₂, m₂.valid env₂ ∧ Env₂ env₂ ∧
        ∀ p ∈ m₁.ports, ∀ t, evalBits env₁ t p.bits = evalBits env₂ t p.bits) :
    m₁.toStreamModuleUnder Env₁ ⊑_sync m₂.toStreamModuleUnder Env₂ := by
  have hInEq : m₁.inputPorts = m₂.inputPorts := by simp [YosysModule.inputPorts, hPorts]
  have hOutEq : m₁.outputPorts = m₂.outputPorts := by simp [YosysModule.outputPorts, hPorts]
  have hIface : MatchInterface (m₁.toStreamModuleUnder Env₁) (m₂.toStreamModuleUnder Env₂) := by
    apply MatchInterface_simpler
    · intro ident; simp [YosysModule.toStreamModuleUnder, YosysModule.toStreamModule, hPorts]
    · intro ident; simp [YosysModule.toStreamModuleUnder, YosysModule.toStreamModule, hPorts]
  refine ⟨hIface, fun env₁ hv₁ => ?_⟩
  rw [syncValid_toStreamModuleUnder] at hv₁
  obtain ⟨env₂, hv₂, hE₂, hPEq⟩ := hSim env₁ hv₁.1 hv₁.2
  refine ⟨env₂, syncValid_toStreamModuleUnder.mpr ⟨hv₂, hE₂⟩, ?_, ?_⟩
  · intro ident v hp
    unfold portIn YosysModule.toStreamModuleUnder YosysModule.toStreamModule at hp ⊢
    dsimp only at hp ⊢
    rw [← hInEq]
    apply portList_eval_transfer m₁.inputPorts env₁ env₂
      (fun p hmem => hPEq p (by simp only [YosysModule.inputPorts, List.mem_filter] at hmem; apply hmem.1))
      ident v hp
  · intro ident v hp
    unfold portOut YosysModule.toStreamModuleUnder YosysModule.toStreamModule at hp ⊢
    dsimp only at hp ⊢
    rw [← hOutEq]
    apply portList_eval_transfer m₁.outputPorts env₁ env₂
      (fun p hmem => hPEq p (by simp only [YosysModule.outputPorts, List.mem_filter] at hmem; apply hmem.1))
      ident v hp

/-- Temporal induction principle for sequential RTLIL state invariants. -/
theorem cycleInv_by_induction (CycleInv : NetEnv → Nat → Prop) {env : NetEnv}
    (hBase : CycleInv env 0) (hStep : ∀ t, CycleInv env t → CycleInv env (t + 1)) :
    ∀ t, CycleInv env t := by
  intro t
  induction t with
  | zero => apply hBase
  | succ k ih => apply hStep k ih

/-- **Sequential Inductive-Invariant Modular Subblock Replacement Theorem** (supports
    arbitrary sorted cell lists `m₁.cells` / `m₂.cells` sharing untouched context `ctxCells`):
    1. Establishes a cycle-indexed inductive state invariant `CycleInv env t` from `m₁.inits`,
       the abstracted context `ctxCells`, and protocol assumption `EnvAssump` via temporal
       induction (`hInvBase`, `hInvStep`).
    2. Proves `subCells` ↔ `optCells` equivalent on `boundary` nets assuming `∀ t, CycleInv env t`
       and `EnvAssump env`.
    3. Concludes full Graphiti synchronous behavioral equivalence under `EnvAssump`:
         `m₂.toStreamModuleUnder EnvAssump ≃_sync m₁.toStreamModuleUnder EnvAssump`! -/
theorem module_replace_under_inductive_inv_syncEquiv
    (m₁ m₂ : YosysModule) (subCells ctxCells optCells : List Cell)
    (boundary : Nat → Prop) (EnvAssump : NetEnv → Prop)
    (CycleInv : NetEnv → Nat → Prop)
    (hPorts : m₂.ports = m₁.ports)
    (hInits : m₂.inits = m₁.inits)
    (hPart₁ : ∀ c, c ∈ m₁.cells ↔ c ∈ subCells ∨ c ∈ ctxCells)
    (hPart₂ : ∀ c, c ∈ m₂.cells ↔ c ∈ optCells ∨ c ∈ ctxCells)
    (hPortsCov : ∀ p ∈ m₁.ports, bitsCovered boundary p.bits)
    (hInvBase : ∀ env, initsValid m₁.inits env → cellsValid ctxCells env → EnvAssump env →
      CycleInv env 0)
    (hInvStep : ∀ env, initsValid m₁.inits env → cellsValid ctxCells env → EnvAssump env →
      ∀ t, CycleInv env t → CycleInv env (t + 1))
    (hCtxPres : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      (cellsValid ctxCells env₁ ↔ cellsValid ctxCells env₂))
    (hInitsPres : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      (initsValid m₁.inits env₁ ↔ initsValid m₁.inits env₂))
    (hEnvPres : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      (EnvAssump env₁ ↔ EnvAssump env₂))
    (hFwd : ∀ env, (∀ t, CycleInv env t) → EnvAssump env → cellsValid subCells env →
      ∃ env', envAgreeOn boundary env' env ∧ cellsValid optCells env')
    (hBwd : ∀ env, (∀ t, CycleInv env t) → EnvAssump env → cellsValid optCells env →
      ∃ env', envAgreeOn boundary env' env ∧ cellsValid subCells env') :
    m₂.toStreamModuleUnder EnvAssump ≃_sync m₁.toStreamModuleUnder EnvAssump := by
  have hEvalPorts : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      ∀ p ∈ m₁.ports, ∀ t, evalBits env₁ t p.bits = evalBits env₂ t p.bits := by
    intro env₁ env₂ hAg p hp t
    simpa [evalBits, evalBitsW] using
      evalBitsW_congr_on hAg p.bits.length p.bits (hPortsCov p hp) t
  constructor
  · apply toStreamModuleUnder_syncRefines_samePorts m₂ m₁ EnvAssump EnvAssump hPorts
    intro envOpt hvOpt hEOpt
    have hInitsOpt : initsValid m₁.inits envOpt := by rw [← hInits]; apply hvOpt.1
    have hOptV : cellsValid optCells envOpt := fun c hc => hvOpt.2 c ((hPart₂ c).mpr (Or.inl hc))
    have hCtxV : cellsValid ctxCells envOpt := fun c hc => hvOpt.2 c ((hPart₂ c).mpr (Or.inr hc))
    have hInv : ∀ t, CycleInv envOpt t :=
      cycleInv_by_induction CycleInv (hInvBase envOpt hInitsOpt hCtxV hEOpt)
        (hInvStep envOpt hInitsOpt hCtxV hEOpt)
    rcases hBwd envOpt hInv hEOpt hOptV with ⟨envOrig, hAg, hSubV⟩
    have hAgSym : envAgreeOn boundary envOpt envOrig := fun nid hn t => (hAg nid hn t).symm
    have hCtxOrig : cellsValid ctxCells envOrig := (hCtxPres envOrig envOpt hAg).mpr hCtxV
    have hInitsOrig : initsValid m₁.inits envOrig := (hInitsPres envOrig envOpt hAg).mpr hInitsOpt
    have hEOrig : EnvAssump envOrig := (hEnvPres envOrig envOpt hAg).mpr hEOpt
    refine ⟨envOrig, ⟨hInitsOrig, ?_⟩, hEOrig, ?_⟩
    · intro c hc
      cases (hPart₁ c).mp hc with
      | inl hs => apply hSubV c hs
      | inr hx => apply hCtxOrig c hx
    · intro p hp t
      rw [hPorts] at hp
      apply hEvalPorts envOpt envOrig hAgSym p hp t
  · apply toStreamModuleUnder_syncRefines_samePorts m₁ m₂ EnvAssump EnvAssump hPorts.symm
    intro envOrig hvOrig hEOrig
    have hInitsOrig : initsValid m₁.inits envOrig := hvOrig.1
    have hSubV : cellsValid subCells envOrig := fun c hc => hvOrig.2 c ((hPart₁ c).mpr (Or.inl hc))
    have hCtxV : cellsValid ctxCells envOrig := fun c hc => hvOrig.2 c ((hPart₁ c).mpr (Or.inr hc))
    have hInv : ∀ t, CycleInv envOrig t :=
      cycleInv_by_induction CycleInv (hInvBase envOrig hInitsOrig hCtxV hEOrig)
        (hInvStep envOrig hInitsOrig hCtxV hEOrig)
    rcases hFwd envOrig hInv hEOrig hSubV with ⟨envOpt, hAg, hOptV⟩
    have hAgSym : envAgreeOn boundary envOrig envOpt := fun nid hn t => (hAg nid hn t).symm
    have hCtxOpt : cellsValid ctxCells envOpt := (hCtxPres envOpt envOrig hAg).mpr hCtxV
    have hInitsOpt : initsValid m₂.inits envOpt := by rw [hInits]; apply (hInitsPres envOpt envOrig hAg).mpr hInitsOrig
    have hEOpt : EnvAssump envOpt := (hEnvPres envOpt envOrig hAg).mpr hEOrig
    refine ⟨envOpt, ⟨hInitsOpt, ?_⟩, hEOpt, ?_⟩
    · intro c hc
      cases (hPart₂ c).mp hc with
      | inl ho => apply hOptV c ho
      | inr hx => apply hCtxOpt c hx
    · intro p hp t
      apply hEvalPorts envOrig envOpt hAgSym p hp t

/-- **Sequential Inductive-Invariant Subblock Concretisation Theorem** (special case of
    `module_replace_under_inductive_inv_syncEquiv` for `concretiseSubblock m ctxCells optCells`). -/
theorem subblock_replace_under_inductive_inv_syncEquiv
    (m : YosysModule) (subCells ctxCells optCells : List Cell)
    (boundary : Nat → Prop) (EnvAssump : NetEnv → Prop)
    (CycleInv : NetEnv → Nat → Prop)
    (hPart : ∀ c, c ∈ m.cells ↔ c ∈ subCells ∨ c ∈ ctxCells)
    (hPortsCov : ∀ p ∈ m.ports, bitsCovered boundary p.bits)
    (hInvBase : ∀ env, initsValid m.inits env → cellsValid ctxCells env → EnvAssump env →
      CycleInv env 0)
    (hInvStep : ∀ env, initsValid m.inits env → cellsValid ctxCells env → EnvAssump env →
      ∀ t, CycleInv env t → CycleInv env (t + 1))
    (hCtxPres : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      (cellsValid ctxCells env₁ ↔ cellsValid ctxCells env₂))
    (hInitsPres : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      (initsValid m.inits env₁ ↔ initsValid m.inits env₂))
    (hEnvPres : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      (EnvAssump env₁ ↔ EnvAssump env₂))
    (hFwd : ∀ env, (∀ t, CycleInv env t) → EnvAssump env → cellsValid subCells env →
      ∃ env', envAgreeOn boundary env' env ∧ cellsValid optCells env')
    (hBwd : ∀ env, (∀ t, CycleInv env t) → EnvAssump env → cellsValid optCells env →
      ∃ env', envAgreeOn boundary env' env ∧ cellsValid subCells env') :
    (concretiseSubblock m ctxCells optCells).toStreamModuleUnder EnvAssump ≃_sync
      m.toStreamModuleUnder EnvAssump :=
  module_replace_under_inductive_inv_syncEquiv m (concretiseSubblock m ctxCells optCells)
    subCells ctxCells optCells boundary EnvAssump CycleInv
    rfl rfl hPart (fun c => by simp [concretiseSubblock]) hPortsCov
    hInvBase hInvStep hCtxPres hInitsPres hEnvPres hFwd hBwd

/-- Architectural / interface observational refinement under protocol assumption `EnvAssump`
    and observable interface relation `Obs` (e.g., exact equality on all active Wishbone bus
    transactions and all committed Register File writes, abstracting dead ungated ports). -/
def obsRefinesUnder (m₁ m₂ : YosysModule) (EnvAssump : NetEnv → Prop)
    (Obs : NetEnv → NetEnv → Prop) : Prop :=
  ∀ env₁, m₁.valid env₁ → EnvAssump env₁ →
    ∃ env₂, m₂.valid env₂ ∧ EnvAssump env₂ ∧ Obs env₁ env₂

/-- Bidirectional architectural observational equivalence under `EnvAssump` and `Obs`. -/
def obsEquivUnder (m₁ m₂ : YosysModule) (EnvAssump : NetEnv → Prop)
    (Obs : NetEnv → NetEnv → Prop) : Prop :=
  obsRefinesUnder m₁ m₂ EnvAssump Obs ∧ obsRefinesUnder m₂ m₁ EnvAssump (fun e₂ e₁ => Obs e₁ e₂)

theorem obsEquivUnder_trans {m₁ m₂ m₃ : YosysModule} {EnvAssump : NetEnv → Prop}
    {Obs : NetEnv → NetEnv → Prop}
    (hTrans : ∀ a b c, Obs a b → Obs b c → Obs a c)
    (h₁₂ : obsEquivUnder m₁ m₂ EnvAssump Obs)
    (h₂₃ : obsEquivUnder m₂ m₃ EnvAssump Obs) :
    obsEquivUnder m₁ m₃ EnvAssump Obs := by
  constructor
  · intro e₁ hv₁ hE₁
    obtain ⟨e₂, hv₂, hE₂, hO₁₂⟩ := h₁₂.1 e₁ hv₁ hE₁
    obtain ⟨e₃, hv₃, hE₃, hO₂₃⟩ := h₂₃.1 e₂ hv₂ hE₂
    refine ⟨e₃, hv₃, hE₃, hTrans e₁ e₂ e₃ hO₁₂ hO₂₃⟩
  · intro e₃ hv₃ hE₃
    obtain ⟨e₂, hv₂, hE₂, hO₂₃⟩ := h₂₃.2 e₃ hv₃ hE₃
    obtain ⟨e₁, hv₁, hE₁, hO₁₂⟩ := h₁₂.2 e₂ hv₂ hE₂
    refine ⟨e₁, hv₁, hE₁, hTrans e₁ e₂ e₃ hO₁₂ hO₂₃⟩

/-- **Sequential Inductive-Invariant Architectural Observational Equivalence Theorem**:
    Composes a modular subblock rewrite under temporal invariant `CycleInv` into bidirectional
    `obsEquivUnder m₂ m₁ EnvAssump Obs` (for architectural ODCs such as Wishbone+RF equivalence). -/
theorem module_replace_under_inductive_inv_obsEquiv
    (m₁ m₂ : YosysModule) (subCells ctxCells optCells : List Cell)
    (boundary : Nat → Prop) (EnvAssump : NetEnv → Prop)
    (Obs : NetEnv → NetEnv → Prop) (CycleInv : NetEnv → Nat → Prop)
    (hInits : m₂.inits = m₁.inits)
    (hPart₁ : ∀ c, c ∈ m₁.cells ↔ c ∈ subCells ∨ c ∈ ctxCells)
    (hPart₂ : ∀ c, c ∈ m₂.cells ↔ c ∈ optCells ∨ c ∈ ctxCells)
    (hInvBase : ∀ env, initsValid m₁.inits env → cellsValid ctxCells env → EnvAssump env →
      CycleInv env 0)
    (hInvStep : ∀ env, initsValid m₁.inits env → cellsValid ctxCells env → EnvAssump env →
      ∀ t, CycleInv env t → CycleInv env (t + 1))
    (hCtxPres : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      (cellsValid ctxCells env₁ ↔ cellsValid ctxCells env₂))
    (hInitsPres : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      (initsValid m₁.inits env₁ ↔ initsValid m₁.inits env₂))
    (hEnvPres : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      (EnvAssump env₁ ↔ EnvAssump env₂))
    (hObsOfAgree : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ → Obs env₁ env₂)
    (hFwd : ∀ env, (∀ t, CycleInv env t) → EnvAssump env → cellsValid subCells env →
      ∃ env', envAgreeOn boundary env' env ∧ cellsValid optCells env')
    (hBwd : ∀ env, (∀ t, CycleInv env t) → EnvAssump env → cellsValid optCells env →
      ∃ env', envAgreeOn boundary env' env ∧ cellsValid subCells env') :
    obsEquivUnder m₂ m₁ EnvAssump Obs := by
  constructor
  · intro envOpt hvOpt hEOpt
    have hInitsOpt : initsValid m₁.inits envOpt := by rw [← hInits]; apply hvOpt.1
    have hOptV : cellsValid optCells envOpt := fun c hc => hvOpt.2 c ((hPart₂ c).mpr (Or.inl hc))
    have hCtxV : cellsValid ctxCells envOpt := fun c hc => hvOpt.2 c ((hPart₂ c).mpr (Or.inr hc))
    have hInv : ∀ t, CycleInv envOpt t :=
      cycleInv_by_induction CycleInv (hInvBase envOpt hInitsOpt hCtxV hEOpt)
        (hInvStep envOpt hInitsOpt hCtxV hEOpt)
    rcases hBwd envOpt hInv hEOpt hOptV with ⟨envOrig, hAg, hSubV⟩
    have hAgSym : envAgreeOn boundary envOpt envOrig := fun nid hn t => (hAg nid hn t).symm
    have hCtxOrig : cellsValid ctxCells envOrig := (hCtxPres envOrig envOpt hAg).mpr hCtxV
    have hInitsOrig : initsValid m₁.inits envOrig := (hInitsPres envOrig envOpt hAg).mpr hInitsOpt
    have hEOrig : EnvAssump envOrig := (hEnvPres envOrig envOpt hAg).mpr hEOpt
    refine ⟨envOrig, ⟨hInitsOrig, ?_⟩, hEOrig, hObsOfAgree envOpt envOrig hAgSym⟩
    intro c hc
    cases (hPart₁ c).mp hc with
    | inl hs => apply hSubV c hs
    | inr hx => apply hCtxOrig c hx
  · intro envOrig hvOrig hEOrig
    have hInitsOrig : initsValid m₁.inits envOrig := hvOrig.1
    have hSubV : cellsValid subCells envOrig := fun c hc => hvOrig.2 c ((hPart₁ c).mpr (Or.inl hc))
    have hCtxV : cellsValid ctxCells envOrig := fun c hc => hvOrig.2 c ((hPart₁ c).mpr (Or.inr hc))
    have hInv : ∀ t, CycleInv envOrig t :=
      cycleInv_by_induction CycleInv (hInvBase envOrig hInitsOrig hCtxV hEOrig)
        (hInvStep envOrig hInitsOrig hCtxV hEOrig)
    rcases hFwd envOrig hInv hEOrig hSubV with ⟨envOpt, hAg, hOptV⟩
    have hCtxOpt : cellsValid ctxCells envOpt := (hCtxPres envOpt envOrig hAg).mpr hCtxV
    have hInitsOpt : initsValid m₂.inits envOpt := by rw [hInits]; apply (hInitsPres envOpt envOrig hAg).mpr hInitsOrig
    have hEOpt : EnvAssump envOpt := (hEnvPres envOpt envOrig hAg).mpr hEOrig
    refine ⟨envOpt, ⟨hInitsOpt, ?_⟩, hEOpt, hObsOfAgree envOpt envOrig hAg⟩
    intro c hc
    cases (hPart₂ c).mp hc with
    | inl ho => apply hOptV c ho
    | inr hx => apply hCtxOpt c hx

/-! ## 2. Literal, Clause, and Tseitin CNF Encoding for Combinational RTLIL -/

/-- Evaluate literal `l` under boolean variable valuation `val`. -/
@[inline] def evalLit (val : Nat → Bool) (l : Lit) : Bool :=
  if l % 2 == 1 then !(val (l / 2)) else val (l / 2)

/-- Evaluate disjunctive clause `cl` under `val`. -/
def evalClause (val : Nat → Bool) (cl : Clause) : Bool :=
  cl.any (evalLit val)

theorem evalLit_posLit (val : Nat → Bool) (v : Nat) :
    evalLit val (posLit v) = val v := by
  simp only [evalLit, posLit]; grind

theorem evalLit_negLit (val : Nat → Bool) (v : Nat) :
    evalLit val (negLit v) = !(val v) := by
  simp only [evalLit, negLit]; grind

theorem evalLit_negateLit (val : Nat → Bool) (l : Lit) :
    evalLit val (negateLit l) = !(evalLit val l) := by
  simp only [evalLit, negateLit]; grind

theorem evalClause_cons (val : Nat → Bool) (l : Lit) (ls : Clause) :
    evalClause val (l :: ls) = (evalLit val l || evalClause val ls) := by
  rfl

/-- Combined valuation over `mSrc` (`v < shift`) and `mDst` (`v ≥ shift`), with variable `0`
    permanently pinned to `false`. -/
def combVal (shift : Nat) (stSrc stDst : Nat → Bool) (v : Nat) : Bool :=
  if v == 0 then false
  else if v < shift then stSrc v
  else stDst (v - shift)

theorem evalLit_bitToLit_src {shift : Nat} {stSrc stDst : Nat → Bool} {b : Bit} {l : Lit}
    (h : bitToLit shift false b = some l) :
    evalLit (combVal shift stSrc stDst) l = evalBitAt stSrc b := by
  cases b with
  | zero =>
    simp only [bitToLit, Option.some.injEq] at h
    subst h; simp [evalLit, combVal, evalBitAt]
  | one =>
    simp only [bitToLit, Option.some.injEq] at h
    subst h; simp [evalLit, combVal, evalBitAt]
  | x | z => simp [bitToLit] at h
  | net nid =>
    simp only [bitToLit, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i hlt
      simp only [Option.some.injEq] at h
      subst h
      rw [evalLit_posLit]
      simp only [combVal, evalBitAt]
      have hne : (nid == 0) = false := by grind
      have hlt' : nid < shift := hlt.2
      simp [hne, hlt']
    · simp at h

theorem evalLit_bitToLit_dst {shift : Nat} {stSrc stDst : Nat → Bool} {b : Bit} {l : Lit}
    (h : bitToLit shift true b = some l) :
    evalLit (combVal shift stSrc stDst) l = evalBitAt stDst b := by
  cases b with
  | zero =>
    simp only [bitToLit, Option.some.injEq] at h
    subst h; simp [evalLit, combVal, evalBitAt]
  | one =>
    simp only [bitToLit, Option.some.injEq] at h
    subst h; simp [evalLit, combVal, evalBitAt]
  | x | z => simp [bitToLit] at h
  | net nid =>
    simp only [bitToLit, ↓reduceIte] at h
    split at h
    · rename_i hge
      simp only [Option.some.injEq] at h
      subst h
      rw [evalLit_posLit]
      simp only [combVal, evalBitAt]
      have hne : (shift + nid == 0) = false := by grind
      have hnotlt : ¬(shift + nid < shift) := by omega
      have hsub : shift + nid - shift = nid := by omega
      simp [hne, hnotlt, hsub]
    · simp at h

private theorem evalLit_bitToLit_gen {shift : Nat} {isDst : Bool} {stSrc stDst : Nat → Bool}
    {b : Bit} {l : Lit} (h : bitToLit shift isDst b = some l) :
    evalLit (combVal shift stSrc stDst) l = evalBitAt (if isDst then stDst else stSrc) b := by
  cases isDst
  · simp only [Bool.false_eq_true, ↓reduceIte]; apply evalLit_bitToLit_src h
  · simp only [↓reduceIte]; apply evalLit_bitToLit_dst h

private theorem lutGuardLits_or_bitsVal_eq (val : Nat → Bool) (st : Nat → Bool)
    (a : List Bit) (aLits : List Lit) (idx : Nat)
    (hLen : aLits.length = a.length)
    (hEq : ∀ k (hk : k < a.length), evalLit val (aLits[k]'(by omega)) = evalBitAt st a[k]) :
    (evalClause val (lutGuardLits idx aLits) = true) ∨
    (bitsVal st a = idx % (2 ^ a.length)) := by
  induction a generalizing aLits idx with
  | nil =>
    cases aLits with
    | nil => right; simp [bitsVal, Nat.mod_one]
    | cons _ _ => simp at hLen
  | cons b bs ih =>
    cases aLits with
    | nil => simp at hLen
    | cons l ls =>
      simp only [List.length_cons] at hLen
      have hHead : evalLit val l = evalBitAt st b := by
        have h0 := hEq 0 (by simp)
        simpa using h0
      have hTail : ∀ k (hk : k < bs.length), evalLit val (ls[k]'(by omega)) = evalBitAt st bs[k] := by
        intro k hk
        have hk' := hEq (k + 1) (by simp; omega)
        simpa using hk'
      simp only [lutGuardLits, evalClause_cons]
      by_cases hbit : evalBitAt st b = (idx % 2 == 1)
      · cases ih ls (idx / 2) (by omega) hTail with
        | inl hcl =>
          left; rw [hcl]; simp
        | inr hbv =>
          right
          have hModPow : idx % (2 ^ (bs.length + 1)) =
              idx % 2 + 2 * ((idx / 2) % (2 ^ bs.length)) := by
            have h1 := Nat.div_add_mod idx 2
            have h2 := Nat.div_add_mod (idx / 2) (2 ^ bs.length)
            have hlt1 : idx % 2 < 2 := Nat.mod_lt _ (by omega)
            have hlt2 : (idx / 2) % (2 ^ bs.length) < 2 ^ bs.length := Nat.mod_lt _ (Nat.two_pow_pos _)
            have hlt : idx % 2 + 2 * ((idx / 2) % (2 ^ bs.length)) < 2 * 2 ^ bs.length := by omega
            have hmul : (2 * 2 ^ bs.length) * (idx / 2 / 2 ^ bs.length) =
                2 * (2 ^ bs.length * (idx / 2 / 2 ^ bs.length)) := Nat.mul_assoc _ _ _
            have heq : idx = (idx % 2 + 2 * ((idx / 2) % (2 ^ bs.length))) +
                (2 * 2 ^ bs.length) * (idx / 2 / 2 ^ bs.length) := by omega
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ bs.length) 2]
            conv => lhs; rw [heq]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
          simp only [bitsVal, b2n, List.length_cons, hbv, hbit, hModPow]
          cases h2 : (idx % 2 == 1) <;> grind
      · left
        have hLTrue : evalLit val (if idx % 2 == 1 then negateLit l else l) = true := by
          cases ht : (idx % 2 == 1) <;> simp [evalLit_negateLit, hHead] at hbit ⊢ <;> grind
        rw [hLTrue]; simp

private theorem bitsToLits_length {shift : Nat} {isDst : Bool}
    {bs : List Bit} {ls : List Lit}
    (h : bitsToLits shift isDst bs = some ls) : ls.length = bs.length := by
  induction bs generalizing ls with
  | nil => simp only [bitsToLits, Option.some.injEq] at h; subst h; rfl
  | cons b bs ih =>
    simp only [bitsToLits, Option.bind_eq_bind] at h
    cases hb : bitToLit shift isDst b with
    | none => rw [hb] at h; simp at h
    | some l =>
      rw [hb] at h
      cases hbs : bitsToLits shift isDst bs with
      | none => rw [hbs] at h; simp at h
      | some ls' =>
        rw [hbs] at h
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h; simp [ih hbs]

private theorem bitsToLits_sound {shift : Nat} {isDst : Bool} {stSrc stDst : Nat → Bool}
    {bs : List Bit} {ls : List Lit}
    (h : bitsToLits shift isDst bs = some ls) :
    ∀ k (hk : k < bs.length),
      evalLit (combVal shift stSrc stDst) (ls[k]'(by rw [bitsToLits_length h]; apply hk)) =
        evalBitAt (if isDst then stDst else stSrc) bs[k] := by
  induction bs generalizing ls with
  | nil => intro k hk; simp at hk
  | cons b bs ih =>
    simp only [bitsToLits, Option.bind_eq_bind] at h
    cases hb : bitToLit shift isDst b with
    | none => rw [hb] at h; simp at h
    | some l =>
      rw [hb] at h
      cases hbs : bitsToLits shift isDst bs with
      | none => rw [hbs] at h; simp at h
      | some ls' =>
        rw [hbs] at h
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        intro k hk
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero]
          apply evalLit_bitToLit_gen hb
        | succ k' =>
          simp only [List.getElem_cons_succ]
          apply ih hbs k' (by simp only [List.length_cons] at hk; omega)

private theorem lutAllClausesAux_sound (val : Nat → Bool) (st : Nat → Bool)
    (yLit : Lit) (mask : Nat) (a : List Bit) (aLits : List Lit)
    (hLen : aLits.length = a.length)
    (hEq : ∀ k (hk : k < a.length), evalLit val (aLits[k]'(by omega)) = evalBitAt st a[k])
    (hY : evalLit val yLit = mask.testBit (bitsVal st a))
    (n : Nat) (hn : n ≤ 2 ^ a.length) :
    ∀ cl ∈ lutAllClausesAux yLit mask aLits n, evalClause val cl = true := by
  induction n with
  | zero => intro cl hcl; simp [lutAllClausesAux] at hcl
  | succ m ih =>
    intro cl hcl
    simp only [lutAllClausesAux, List.mem_cons] at hcl
    cases hcl with
    | inr htl => apply ih (by omega) cl htl
    | inl hhd =>
      subst hhd
      simp only [lutRowClause, evalClause_cons]
      cases lutGuardLits_or_bitsVal_eq val st a aLits m hLen hEq with
      | inl hg => rw [hg]; simp
      | inr hbv =>
        have hm : m < 2 ^ a.length := by omega
        have hbv' : bitsVal st a = m := by
          rw [Nat.mod_eq_of_lt hm] at hbv
          apply hbv
        rw [hbv'] at hY
        have hYTrue : evalLit val (if mask.testBit m then yLit else negateLit yLit) = true := by
          cases ht : mask.testBit m <;> simp [evalLit_negateLit, hY, ht]
        rw [hYTrue]; simp

/-- Soundness of Tseitin CNF generation for every supported combinational RTLIL cell. -/
theorem cellToCnf_sound (shift : Nat) (isDst : Bool) (envSrc envDst : NetEnv) (t : Nat)
    (c : Cell) (cls : List Clause)
    (hVal : cellValid (if isDst then envDst else envSrc) c)
    (hCnf : cellToCnf shift isDst c.spec = some cls) :
    ∀ cl ∈ cls, evalClause (combVal shift (envSrc t) (envDst t)) cl = true := by
  set st := if isDst then envDst t else envSrc t
  have hstEq : (if isDst then envDst else envSrc) t = st := by cases isDst <;> rfl
  cases hsp : c.spec with
  | unary op aS wA wY a yd =>
    rw [hsp] at hCnf
    cases op <;> cases aS <;> rcases wA with _ | _ | _ <;> rcases wY with _ | _ | _ <;> simp [cellToCnf] at hCnf
    all_goals
      cases a with
      | nil => simp [cellToCnf] at hCnf
      | cons a0 ar =>
        cases ar with
        | cons _ _ => simp [cellToCnf] at hCnf
        | nil =>
          cases yd with
          | nil => simp [cellToCnf] at hCnf
          | cons y0 yr =>
            cases y0 with
            | zero | one | x | z => simp [cellToCnf] at hCnf
            | net yn =>
              cases yr with
              | cons _ _ => simp [cellToCnf] at hCnf
              | nil =>
                have hinfo : combGateInfo c.spec = some (yn, [a0]) := by rw [hsp]; rfl
                have hGate := (cellValid_iff_evalCombGate _ c yn [a0] hinfo).mp hVal t
                rw [hstEq, hsp] at hGate
                simp only [cellToCnf, Option.bind_eq_bind] at hCnf
                cases hla : bitToLit shift isDst a0 with
                | none => rw [hla] at hCnf; simp at hCnf
                | some la =>
                  rw [hla] at hCnf
                  cases hly : bitToLit shift isDst (.net yn) with
                  | none => rw [hly] at hCnf; simp at hCnf
                  | some ly =>
                    rw [hly] at hCnf
                    simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hCnf
                    subst hCnf
                    have hEa := evalLit_bitToLit_gen (stSrc := envSrc t) (stDst := envDst t) hla
                    have hEy := evalLit_bitToLit_gen (stSrc := envSrc t) (stDst := envDst t) hly
                    simp only [evalBitAt] at hEy
                    intro cl hcl
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
                    rcases hcl with rfl | rfl <;>
                      simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_negateLit] <;>
                      simp only [evalCombGate] at hGate <;>
                      grind
  | binary op aS bS wA wB wY a b yd =>
    rw [hsp] at hCnf
    cases op <;> cases aS <;> cases bS <;> rcases wA with _ | _ | _ <;> rcases wB with _ | _ | _ <;> rcases wY with _ | _ | _ <;> simp [cellToCnf] at hCnf
    all_goals
      cases a with
      | nil => simp [cellToCnf] at hCnf
      | cons a0 ar =>
        cases ar with
        | cons _ _ => simp [cellToCnf] at hCnf
        | nil =>
          cases b with
          | nil => simp [cellToCnf] at hCnf
          | cons b0 br =>
            cases br with
            | cons _ _ => simp [cellToCnf] at hCnf
            | nil =>
              cases yd with
              | nil => simp [cellToCnf] at hCnf
              | cons y0 yr =>
                cases y0 with
                | zero | one | x | z => simp [cellToCnf] at hCnf
                | net yn =>
                  cases yr with
                  | cons _ _ => simp [cellToCnf] at hCnf
                  | nil =>
                    have hinfo : combGateInfo c.spec = some (yn, [a0, b0]) := by rw [hsp]; rfl
                    have hGate := (cellValid_iff_evalCombGate _ c yn [a0, b0] hinfo).mp hVal t
                    rw [hstEq, hsp] at hGate
                    simp only [cellToCnf, Option.bind_eq_bind] at hCnf
                    cases hla : bitToLit shift isDst a0 with
                    | none => rw [hla] at hCnf; simp at hCnf
                    | some la =>
                      rw [hla] at hCnf
                      cases hlb : bitToLit shift isDst b0 with
                      | none => rw [hlb] at hCnf; simp at hCnf
                      | some lb =>
                        rw [hlb] at hCnf
                        cases hly : bitToLit shift isDst (.net yn) with
                        | none => rw [hly] at hCnf; simp at hCnf
                        | some ly =>
                          rw [hly] at hCnf
                          simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hCnf
                          subst hCnf
                          have hEa := evalLit_bitToLit_gen (stSrc := envSrc t) (stDst := envDst t) hla
                          have hEb := evalLit_bitToLit_gen (stSrc := envSrc t) (stDst := envDst t) hlb
                          have hEy := evalLit_bitToLit_gen (stSrc := envSrc t) (stDst := envDst t) hly
                          simp only [evalBitAt] at hEy
                          intro cl hcl
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
                          rcases hcl with rfl | rfl | rfl | rfl <;>
                            simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_negateLit] <;>
                            simp only [evalCombGate] at hGate <;>
                            grind
  | lut w mask a yd =>
    rw [hsp] at hCnf
    cases yd with
    | nil => simp [cellToCnf] at hCnf
    | cons y0 yr =>
      cases y0 with
      | zero | one | x | z => simp [cellToCnf] at hCnf
      | net yn =>
        cases yr with
        | cons _ _ => simp [cellToCnf] at hCnf
        | nil =>
          simp only [cellToCnf] at hCnf
          split at hCnf
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            rcases hcond with ⟨haLen, hwLe⟩
            have hinfo : combGateInfo c.spec = some (yn, a) := by
              rw [hsp]; simp [combGateInfo, haLen]
            have hGate := (cellValid_iff_evalCombGate _ c yn a hinfo).mp hVal t
            rw [hstEq, hsp] at hGate
            simp only [evalCombGate] at hGate
            simp only [Option.bind_eq_bind] at hCnf
            cases hal : bitsToLits shift isDst a with
            | none => rw [hal] at hCnf; simp at hCnf
            | some aLits =>
              rw [hal] at hCnf
              cases hly : bitToLit shift isDst (.net yn) with
              | none => rw [hly] at hCnf; simp at hCnf
              | some ly =>
                rw [hly] at hCnf
                simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hCnf
                subst hCnf
                have hLenA := bitsToLits_length hal
                have hEqA := bitsToLits_sound (stSrc := envSrc t) (stDst := envDst t) hal
                have hEy := evalLit_bitToLit_gen (stSrc := envSrc t) (stDst := envDst t) hly
                simp only [evalBitAt] at hEy
                have hY : evalLit (combVal shift (envSrc t) (envDst t)) ly =
                    mask.testBit (bitsVal st a) := by
                  rw [hEy]
                  change st yn = mask.testBit (bitsVal st a)
                  apply hGate
                have hPow : (1 <<< w) ≤ 2 ^ a.length := by
                  rw [haLen, Nat.shiftLeft_eq]; omega
                apply lutAllClausesAux_sound _ st ly mask a aLits hLenA hEqA hY (1 <<< w) hPow
          · simp at hCnf
  | mux _ _ _ _ _ | pmux _ _ _ _ _ _ | dff _ _ _ _ _ | dffe _ _ _ _ _ _ _
  | sdff _ _ _ _ _ _ _ | sdffe _ _ _ _ _ _ _ _ _ | sdffce _ _ _ _ _ _ _ _ _
  | ff _ _ _ | mem _ _ | unknown _ =>
    rw [hsp] at hCnf; simp [cellToCnf] at hCnf

/-! ## 3. Kernel-Verified Indexed LRAT / RUP Invariant & Derivation Soundness -/

/-- Partial assignment `assign` agrees with total valuation `val`. -/
def assignAgrees (val : Nat → Bool) (assign : Std.HashMap Nat Bool) : Prop :=
  ∀ (v : Nat) (b : Bool), assign[v]? = some b → val v = b

/-- Every clause currently stored in `db` evaluates to `true` under `val`. -/
def dbSatisfied (val : Nat → Bool) (db : ClauseDB) : Prop :=
  ∀ (cid : Nat) (cl : Clause), db[cid]? = some cl → evalClause val cl = true

private theorem assignAgrees_insert {val : Nat → Bool} {assign : Std.HashMap Nat Bool}
    (hAg : assignAgrees val assign) {k : Nat} {w : Bool} (hk : val k = w) :
    assignAgrees val (assign.insert k w) := by
  intro v b hv
  rw [Std.HashMap.getElem?_insert] at hv
  split at hv
  · rename_i heq
    simp only [beq_iff_eq] at heq
    simp only [Option.some.injEq] at hv
    subst heq; subst hv; apply hk
  · apply hAg v b hv

private theorem dbSatisfied_insert {val : Nat → Bool} {db : ClauseDB}
    (hDb : dbSatisfied val db) {cid : Nat} {cl : Clause} (hcl : evalClause val cl = true) :
    dbSatisfied val (db.insert cid cl) := by
  intro k c hget
  rw [Std.HashMap.getElem?_insert] at hget
  split at hget
  · simp only [Option.some.injEq] at hget
    subst hget; apply hcl
  · apply hDb k c hget

private theorem dbSatisfied_erase {val : Nat → Bool} {db : ClauseDB}
    (hDb : dbSatisfied val db) (id : Nat) :
    dbSatisfied val (db.erase id) := by
  intro k c hget
  rw [Std.HashMap.getElem?_erase] at hget
  split at hget
  · simp at hget
  · apply hDb k c hget

private theorem assumeNegClause_sound (val : Nat → Bool) (cl : Clause)
    (assign : Std.HashMap Nat Bool)
    (hAg : assignAgrees val assign)
    (hFalse : evalClause val cl = false) :
    ∃ a', assumeNegClause cl assign = some a' ∧ assignAgrees val a' := by
  induction cl generalizing assign with
  | nil =>
    refine ⟨assign, rfl, hAg⟩
  | cons l ls ih =>
    simp only [evalClause_cons, Bool.or_eq_false_iff] at hFalse
    rcases hFalse with ⟨hlF, hlsF⟩
    have hValV : val (l / 2) = (l % 2 == 1) := by
      simp only [evalLit] at hlF; grind
    simp only [assumeNegClause]
    cases hget : assign[l / 2]? with
    | some b =>
      have hb : b = (l % 2 == 1) := by
        rw [← hValV]; apply (hAg (l / 2) b hget).symm
      simp only [hb, beq_self_eq_true, ↓reduceIte]
      apply ih assign hAg hlsF
    | none =>
      apply ih _ (assignAgrees_insert hAg hValV) hlsF

private theorem scanClauseAux_some_ne_conflict (assign : Std.HashMap Nat Bool)
    (rs : List Lit) (u : Lit) :
    scanClauseAux assign rs (some u) ≠ .conflict := by
  induction rs with
  | nil => simp [scanClauseAux]
  | cons r rs' ih =>
    simp only [scanClauseAux]
    cases assign[r / 2]? with
    | none => simp
    | some b =>
      dsimp only
      by_cases hlt : (if r % 2 == 1 then !b else b) = true
      · grind
      · simp only [hlt, ↓reduceIte]; apply ih

private theorem scanClauseAux_conflict_false (val : Nat → Bool) (assign : Std.HashMap Nat Bool)
    (hAg : assignAgrees val assign) (ls : List Lit) :
    scanClauseAux assign ls none = .conflict → evalClause val ls = false := by
  induction ls with
  | nil => intro _; rfl
  | cons l rest ih =>
    intro hscan
    simp only [scanClauseAux] at hscan
    cases hget : assign[l / 2]? with
    | none =>
      rw [hget] at hscan
      exfalso; apply scanClauseAux_some_ne_conflict assign rest l hscan
    | some b =>
      rw [hget] at hscan
      dsimp only at hscan
      have hvb : val (l / 2) = b := hAg (l / 2) b hget
      by_cases hlt : (if l % 2 == 1 then !b else b) = true
      · grind
      · simp only [hlt, ↓reduceIte] at hscan
        have hlF : evalLit val l = false := by
          simp only [evalLit, hvb]; grind
        rw [evalClause_cons, hlF, Bool.false_or]
        apply ih hscan

private theorem scanClauseAux_unit_implies (val : Nat → Bool) (assign : Std.HashMap Nat Bool)
    (hAg : assignAgrees val assign) (ls : List Lit) (acc : Option Lit) (u : Lit) :
    scanClauseAux assign ls acc = .unit u →
    (evalClause val ls = true ∨ (∃ a, acc = some a ∧ evalLit val a = true)) →
    evalLit val u = true := by
  induction ls generalizing acc with
  | nil =>
    intro hscan hOr
    cases acc with
    | none => simp [scanClauseAux] at hscan
    | some a =>
      simp only [scanClauseAux, ClauseScan.unit.injEq] at hscan
      subst hscan
      cases hOr with
      | inl hc => simp [evalClause] at hc
      | inr ha => rcases ha with ⟨_, heq, htrue⟩; simp at heq; subst heq; apply htrue
  | cons l rest ih =>
    intro hscan hOr
    simp only [scanClauseAux] at hscan
    cases hget : assign[l / 2]? with
    | some b =>
      rw [hget] at hscan
      dsimp only at hscan
      have hvb : val (l / 2) = b := hAg (l / 2) b hget
      by_cases hlt : (if l % 2 == 1 then !b else b) = true
      · grind
      · simp only [hlt, ↓reduceIte] at hscan
        have hlF : evalLit val l = false := by
          simp only [evalLit, hvb]; grind
        apply ih acc hscan
        cases hOr with
        | inl hc =>
          rw [evalClause_cons, hlF, Bool.false_or] at hc
          left; apply hc
        | inr ha => right; apply ha
    | none =>
      rw [hget] at hscan
      cases acc with
      | some _ => simp at hscan
      | none =>
        apply ih (some l) hscan
        cases hOr with
        | inl hc =>
          rw [evalClause_cons, Bool.or_eq_true] at hc
          cases hc with
          | inl hlt => right; refine ⟨l, rfl, hlt⟩
          | inr hrt => left; apply hrt
        | inr ha => rcases ha with ⟨_, heq, _⟩; simp at heq

private theorem checkRupHints_unsat (val : Nat → Bool) (db : ClauseDB)
    (hDb : dbSatisfied val db) (hints : List Nat) :
    ∀ assign, assignAgrees val assign → checkRupHints db assign hints = true → False := by
  induction hints with
  | nil => intro _ _ h; simp [checkRupHints] at h
  | cons hid rest ih =>
    intro assign hAg hchk
    simp only [checkRupHints] at hchk
    cases hget : db[hid]? with
    | none => rw [hget] at hchk; simp at hchk
    | some hcl =>
      rw [hget] at hchk
      dsimp only at hchk
      have hClTrue : evalClause val hcl = true := hDb hid hcl hget
      cases hsc : scanClause assign hcl with
      | sat | multi => rw [hsc] at hchk; simp at hchk
      | conflict =>
        have hClFalse := scanClauseAux_conflict_false val assign hAg hcl hsc
        rw [hClTrue] at hClFalse; simp at hClFalse
      | unit u =>
        rw [hsc] at hchk
        have huTrue : evalLit val u = true :=
          scanClauseAux_unit_implies val assign hAg hcl none u hsc (Or.inl hClTrue)
        have hValU : val (u / 2) = !(u % 2 == 1) := by
          simp only [evalLit] at huTrue; grind
        apply ih _ (assignAgrees_insert hAg hValU) hchk

/-- **Soundness of a single RUP derivation step**: if `checkRupStep db cl hints = true`,
    then every valuation satisfying `db` also satisfies `cl`. -/
theorem checkRupStep_sound (val : Nat → Bool) (db : ClauseDB) (cl : Clause) (hints : List Nat)
    (hDb : dbSatisfied val db) (hchk : checkRupStep db cl hints = true) :
    evalClause val cl = true := by
  cases hEv : evalClause val cl with
  | true => rfl
  | false =>
    exfalso
    have hEmpty : assignAgrees val (∅ : Std.HashMap Nat Bool) := by
      intro v b hv; simp at hv
    rcases assumeNegClause_sound val cl ∅ hEmpty hEv with ⟨a0, ha0, hAg0⟩
    simp only [checkRupStep, ha0] at hchk
    apply checkRupHints_unsat val db hDb hints a0 hAg0 hchk

private theorem foldl_erase_dbSatisfied (val : Nat → Bool) (cids : List Nat) (db : ClauseDB)
    (hDb : dbSatisfied val db) :
    dbSatisfied val (cids.foldl (fun d id => d.erase id) db) := by
  induction cids generalizing db with
  | nil => apply hDb
  | cons id rest ih =>
    simp only [List.foldl_cons]
    apply ih _ (dbSatisfied_erase hDb id)

/-- **Soundness of indexed LRAT derivation sequences** (with clause additions & deletions). -/
theorem runLratSteps_sound (val : Nat → Bool) (steps : List LratStep) (db db' : ClauseDB)
    (hDb : dbSatisfied val db) (hRun : runLratSteps db steps = some db') :
    dbSatisfied val db' := by
  induction steps generalizing db with
  | nil =>
    simp only [runLratSteps, Option.some.injEq] at hRun
    subst hRun; apply hDb
  | cons st rest ih =>
    cases st with
    | add cid cl hints =>
      simp only [runLratSteps] at hRun
      split at hRun
      · rename_i hchk
        have hClTrue := checkRupStep_sound val db cl hints hDb hchk
        apply ih _ (dbSatisfied_insert hDb hClTrue) hRun
      · simp at hRun
    | del cids =>
      simp only [runLratSteps] at hRun
      apply ih _ (foldl_erase_dbSatisfied val cids db hDb) hRun

/-! ## 4. Initial CNF Builder, Circuit Invariant Verifier & Whole-Circuit `≃_sync` Master Theorem -/

private theorem addClauses_sound (val : Nat → Bool) (cls : List Clause)
    (db : ClauseDB) (nextCid : Nat)
    (hDb : dbSatisfied val db) (hCls : ∀ cl ∈ cls, evalClause val cl = true) :
    dbSatisfied val (addClauses db nextCid cls).1 := by
  induction cls generalizing db nextCid with
  | nil => apply hDb
  | cons cl rest ih =>
    simp only [addClauses]
    apply ih _ (nextCid + 1) (dbSatisfied_insert hDb (hCls cl (by simp)))
      (fun c hc => hCls c (by simp [hc]))

private theorem addModuleCellsCnf_sound (shift : Nat) (isDst : Bool)
    (envSrc envDst : NetEnv) (t : Nat) (cells : List Cell)
    (hCells : cellsValid cells (if isDst then envDst else envSrc)) :
    ∀ db nextCid db' nextCid',
      dbSatisfied (combVal shift (envSrc t) (envDst t)) db →
      addModuleCellsCnf shift isDst cells db nextCid = some (db', nextCid') →
      dbSatisfied (combVal shift (envSrc t) (envDst t)) db' := by
  induction cells with
  | nil =>
    intro db nextCid db' nextCid' hDb hRun
    simp only [addModuleCellsCnf, Option.some.injEq, Prod.mk.injEq] at hRun
    rcases hRun with ⟨rfl, _⟩; apply hDb
  | cons c cs ih =>
    intro db nextCid db' nextCid' hDb hRun
    simp only [addModuleCellsCnf, Option.bind_eq_bind] at hRun
    cases hcnf : cellToCnf shift isDst c.spec with
    | none => rw [hcnf] at hRun; simp at hRun
    | some cls =>
      rw [hcnf] at hRun
      simp only [Option.bind_some] at hRun
      have hClsSound := cellToCnf_sound shift isDst envSrc envDst t c cls
        (hCells c (by simp)) hcnf
      have hDbMid := addClauses_sound _ cls db nextCid hDb hClsSound
      apply ih (fun x hx => hCells x (by simp [hx])) _ _ db' nextCid' hDbMid hRun

private theorem addInputEquivCnf_sound (shift : Nat) (stSrc stDst : Nat → Bool)
    (pairs : List (Bit × Bit))
    (hAgree : ∀ q ∈ pairs, evalBitAt stSrc q.1 = evalBitAt stDst q.2) :
    ∀ db nextCid db' nextCid',
      dbSatisfied (combVal shift stSrc stDst) db →
      addInputEquivCnf shift pairs db nextCid = some (db', nextCid') →
      dbSatisfied (combVal shift stSrc stDst) db' := by
  induction pairs with
  | nil =>
    intro db nextCid db' nextCid' hDb hRun
    simp only [addInputEquivCnf, Option.some.injEq, Prod.mk.injEq] at hRun
    rcases hRun with ⟨rfl, _⟩; apply hDb
  | cons q rest ih =>
    intro db nextCid db' nextCid' hDb hRun
    simp only [addInputEquivCnf, Option.bind_eq_bind] at hRun
    cases hlS : bitToLit shift false q.1 with
    | none => rw [hlS] at hRun; simp at hRun
    | some lS =>
      rw [hlS] at hRun
      cases hlD : bitToLit shift true q.2 with
      | none => rw [hlD] at hRun; simp at hRun
      | some lD =>
        rw [hlD] at hRun
        simp only [Option.bind_some] at hRun
        have hES := evalLit_bitToLit_src (stSrc := stSrc) (stDst := stDst) hlS
        have hED := evalLit_bitToLit_dst (stSrc := stSrc) (stDst := stDst) hlD
        have hEq := hAgree q (by simp)
        have hCls : ∀ cl ∈ [[negateLit lS, lD], [lS, negateLit lD]],
            evalClause (combVal shift stSrc stDst) cl = true := by
          intro cl hcl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
          rcases hcl with rfl | rfl <;>
            simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_negateLit] <;>
            grind
        have hDbMid := addClauses_sound _ _ db nextCid hDb hCls
        apply ih (fun x hx => hAgree x (by simp [hx])) _ _ db' nextCid' hDbMid hRun

private theorem db0_satisfied (shift : Nat) (stSrc stDst : Nat → Bool) :
    dbSatisfied (combVal shift stSrc stDst) ((∅ : ClauseDB).insert 0 [1]) := by
  have hEmpty : dbSatisfied (combVal shift stSrc stDst) (∅ : ClauseDB) := by
    intro cid cl hget; simp at hget
  apply dbSatisfied_insert hEmpty
  simp [evalClause, evalLit, combVal]

/-- **Circuit Invariant Certification Theorem (`checkInvProof_sound`)**:
    Any invariant clause certified by `checkInvProof` holds at every cycle `t` of every
    valid execution of `mSrc`! -/
theorem checkInvProof_sound (mSrc : YosysModule) (shift : Nat) (steps : List LratStep)
    (invCid : Nat) (invCl : Clause)
    (hchk : checkInvProof mSrc shift steps invCid invCl = true)
    (env : NetEnv) (hv : mSrc.valid env) (t : Nat) :
    evalClause (combVal shift (env t) (env t)) invCl = true := by
  simp only [checkInvProof, buildInvInitDB] at hchk
  cases hInit : addModuleCellsCnf shift false mSrc.cells ((∅ : ClauseDB).insert 0 [1]) 1 with
  | none => rw [hInit] at hchk; simp at hchk
  | some p =>
    rw [hInit] at hchk
    dsimp only at hchk
    cases hRun : runLratSteps p.1 steps with
    | none => rw [hRun] at hchk; simp at hchk
    | some dbFinal =>
      rw [hRun] at hchk
      dsimp only at hchk
      simp only [beq_iff_eq] at hchk
      have hDb0 := db0_satisfied shift (env t) (env t)
      have hDbMid := addModuleCellsCnf_sound shift false env env t mSrc.cells hv.2 _ _ p.1 p.2 hDb0 hInit
      have hDbFin := runLratSteps_sound _ steps p.1 dbFinal hDbMid hRun
      apply hDbFin invCid invCl hchk

private theorem checkOutputsProven_sound (shift : Nat) (stSrc stDst : Nat → Bool)
    (dbFinal : ClauseDB)
    (hDb : dbSatisfied (combVal shift stSrc stDst) dbFinal) :
    ∀ pairs cids,
      checkOutputsProven shift dbFinal pairs cids = true →
      ∀ q ∈ pairs, evalBitAt stSrc q.1 = evalBitAt stDst q.2 := by
  intro pairs
  induction pairs with
  | nil => intro cids _ q hq; simp at hq
  | cons p rest ih =>
    intro cids hchk q hq
    cases cids with
    | nil => simp [checkOutputsProven] at hchk
    | cons c cre =>
      simp only [checkOutputsProven] at hchk
      cases hlS : bitToLit shift false p.1 with
      | none => rw [hlS] at hchk; simp at hchk
      | some lS =>
        rw [hlS] at hchk
        cases hlD : bitToLit shift true p.2 with
        | none => rw [hlD] at hchk; simp at hchk
        | some lD =>
          rw [hlD] at hchk
          dsimp only at hchk
          split at hchk
          · rename_i hok
            simp only [List.mem_cons] at hq
            cases hq with
            | inr htl => apply ih cre hchk q htl
            | inl hhd =>
              subst hhd
              have hES := evalLit_bitToLit_src (stSrc := stSrc) (stDst := stDst) hlS
              have hED := evalLit_bitToLit_dst (stSrc := stSrc) (stDst := stDst) hlD
              rw [← hES, ← hED]
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
              cases hok with
              | inl heq => rw [heq]
              | inr hboth =>
                rcases hboth with ⟨hF, hB⟩
                have hClF := hDb c.1 [negateLit lS, lD] hF
                have hClB := hDb c.2 [lS, negateLit lD] hB
                simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit_negateLit] at hClF hClB
                grind
          · simp at hchk

private theorem checkLratEquiv_outputs_agree (mSrc mDst : YosysModule) (cert : LratEquivCert)
    (hchk : checkLratEquiv mSrc mDst cert = true)
    (envSrc envDst : NetEnv)
    (hSrcV : mSrc.valid envSrc) (hDstV : mDst.valid envDst)
    (hInAgree : ∀ p ∈ mSrc.inputPorts, ∀ b ∈ p.bits, ∀ t,
      evalBitAt (envSrc t) b = evalBitAt (envDst t) b) :
    ∀ q ∈ pairPortBits mSrc.outputPorts mDst.outputPorts, ∀ t,
      evalBitAt (envSrc t) q.1 = evalBitAt (envDst t) q.2 := by
  simp only [checkLratEquiv, lrat_checkCombDagOrder_eq, lrat_pairPortBits_eq] at hchk
  cases hIf : mDst.sameInterface mSrc with
  | false => rw [hIf] at hchk; simp at hchk
  | true =>
    rw [hIf] at hchk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hInEq : mDst.inputPorts = mSrc.inputPorts
    · simp only [hInEq, ne_eq, not_true_eq_false, ↓reduceIte] at hchk
      cases hDagS : checkCombDagOrder mSrc cert.srcOrder with
      | false => rw [hDagS] at hchk; simp at hchk
      | true =>
        cases hDagD : checkCombDagOrder mDst cert.dstOrder with
        | false => rw [hDagS, hDagD] at hchk; simp at hchk
        | true =>
          rw [hDagS, hDagD] at hchk
          simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hchk
          cases hInit : buildEquivInitDB mSrc mDst cert.shift with
          | none => rw [hInit] at hchk; simp at hchk
          | some db0 =>
            rw [hInit] at hchk
            dsimp only at hchk
            cases hRun : runLratSteps db0.1 cert.steps with
            | none => rw [hRun] at hchk; simp at hchk
            | some dbFinal =>
              rw [hRun] at hchk
              dsimp only at hchk
              intro q hq t
              simp only [buildEquivInitDB, lrat_pairPortBits_eq, Option.bind_eq_bind] at hInit
              cases h1 : addInputEquivCnf cert.shift (pairPortBits mSrc.inputPorts mDst.inputPorts)
                  ((∅ : ClauseDB).insert 0 [1]) 1 with
              | none => rw [h1] at hInit; simp at hInit
              | some p1 =>
                rw [h1] at hInit
                simp only [Option.bind_some] at hInit
                cases h2 : addModuleCellsCnf cert.shift false mSrc.cells p1.1 p1.2 with
                | none => rw [h2] at hInit; simp at hInit
                | some p2 =>
                  rw [h2] at hInit
                  simp only [Option.bind_some] at hInit
                  have hDb0 := db0_satisfied cert.shift (envSrc t) (envDst t)
                  have hInPairAgree : ∀ r ∈ pairPortBits mSrc.inputPorts mDst.inputPorts,
                      evalBitAt (envSrc t) r.1 = evalBitAt (envDst t) r.2 := by
                    intro r hr
                    rw [hInEq] at hr
                    rcases pairPortBits_self_mem hr with ⟨heq, port, hport, hb⟩
                    rw [← heq]
                    apply hInAgree port hport r.1 hb t
                  have hDb1 := addInputEquivCnf_sound cert.shift (envSrc t) (envDst t)
                    _ hInPairAgree _ _ p1.1 p1.2 hDb0 h1
                  have hDb2 := addModuleCellsCnf_sound cert.shift false envSrc envDst t mSrc.cells
                    hSrcV.2 p1.1 p1.2 p2.1 p2.2 hDb1 h2
                  have hDb3 := addModuleCellsCnf_sound cert.shift true envSrc envDst t mDst.cells
                    hDstV.2 p2.1 p2.2 db0.1 db0.2 hDb2 hInit
                  have hDbFin := runLratSteps_sound _ cert.steps db0.1 dbFinal hDb3 hRun
                  apply checkOutputsProven_sound cert.shift (envSrc t) (envDst t) dbFinal hDbFin
                    _ cert.outProofCids hchk q hq
    · simp only [hInEq, ne_eq, not_false_eq_true, ↓reduceIte] at hchk; simp at hchk

/-- **Master Full-Circuit / Cross-Module Equivalence Theorem (`checkLratEquiv_syncEquiv`)**:
    For ANY two combinational RTLIL modules `mSrc` and `mDst` certified by an LRAT
    invariant-and-equivalence certificate `cert`, unconditionally proves Graphiti
    synchronous behavioral equivalence:

      `mDst.toStreamModule ≃_sync mSrc.toStreamModule`! -/
theorem checkLratEquiv_syncEquiv (mSrc mDst : YosysModule) (cert : LratEquivCert)
    (hchk : checkLratEquiv mSrc mDst cert = true) :
    mDst.toStreamModule ≃_sync mSrc.toStreamModule := by
  have hMeta : mDst.sameInterface mSrc = true ∧ mDst.inputPorts = mSrc.inputPorts ∧
      checkCombDagOrder mSrc cert.srcOrder = true ∧ checkCombDagOrder mDst cert.dstOrder = true := by
    have h := hchk
    simp only [checkLratEquiv, lrat_checkCombDagOrder_eq, lrat_pairPortBits_eq] at h
    cases hIf : mDst.sameInterface mSrc with
    | false => rw [hIf] at h; simp at h
    | true =>
      rw [hIf] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hIn : mDst.inputPorts = mSrc.inputPorts
      · simp only [hIn, ne_eq, not_true_eq_false, ↓reduceIte] at h
        cases hS : checkCombDagOrder mSrc cert.srcOrder with
        | false => rw [hS] at h; simp at h
        | true =>
          cases hD : checkCombDagOrder mDst cert.dstOrder with
          | false => rw [hS, hD] at h; simp at h
          | true => refine ⟨rfl, hIn, rfl, rfl⟩
      · simp only [hIn, ne_eq, not_false_eq_true, ↓reduceIte] at h; simp at h
  rcases hMeta with ⟨hIface, hInEq, hDagSrc, hDagDst⟩
  have hIfaceSym : mSrc.sameInterface mDst = true := sameInterface_symm hIface
  have hIfaceParts :
      (mDst.inputPorts.map fun p => (p.name, p.bits.length)) = (mSrc.inputPorts.map fun p => (p.name, p.bits.length)) ∧
      (mDst.outputPorts.map fun p => (p.name, p.bits.length)) = (mSrc.outputPorts.map fun p => (p.name, p.bits.length)) := by
    simpa [YosysModule.sameInterface, Bool.and_eq_true, beq_iff_eq] using hIface
  have hF2InDS  := sameInterface_forall2_ports mDst.inputPorts mSrc.inputPorts hIfaceParts.1
  have hF2OutDS := sameInterface_forall2_ports mDst.outputPorts mSrc.outputPorts hIfaceParts.2
  have hF2InSD  := sameInterface_forall2_ports mSrc.inputPorts mDst.inputPorts hIfaceParts.1.symm
  have hF2OutSD := sameInterface_forall2_ports mSrc.outputPorts mDst.outputPorts hIfaceParts.2.symm
  constructor
  · -- Direction 1: `mDst ⊑_sync mSrc`
    apply toStreamModule_syncRefines mDst mSrc hIface
    intro envDst hvDst
    rcases evalCombDagOrder_valid_bits mSrc cert.srcOrder hDagSrc envDst with ⟨envSrc, hSrcV, hInSrc⟩
    have hOutAgree := checkLratEquiv_outputs_agree mSrc mDst cert hchk envSrc envDst hSrcV hvDst hInSrc
    refine ⟨envSrc, hSrcV, ?_, ?_⟩
    · apply forall2_outputs_of_pairPortBits mDst.inputPorts mSrc.inputPorts envDst envSrc hF2InDS
      intro q hq t
      rw [hInEq] at hq
      rcases pairPortBits_self_mem hq with ⟨heq, p, hp, hb⟩
      rw [← heq]
      apply (hInSrc p hp q.1 hb t).symm
    · have hSwap : ∀ (ps₁ ps₂ : List Port) (q : Bit × Bit),
          q ∈ pairPortBits ps₁ ps₂ → (q.2, q.1) ∈ pairPortBits ps₂ ps₁ := by
        intro ps₁
        induction ps₁ with
        | nil => intro ps₂ q hq; cases ps₂ <;> simp [pairPortBits] at hq
        | cons p₁ ps₁ ih =>
          intro ps₂ q hq
          cases ps₂ with
          | nil => simp [pairPortBits] at hq
          | cons p₂ ps₂ =>
            simp only [pairPortBits, List.mem_append] at hq ⊢
            cases hq with
            | inl hz =>
              left
              have hZipSwap : ∀ (l₁ l₂ : List Bit) (x : Bit × Bit),
                  x ∈ l₁.zip l₂ → (x.2, x.1) ∈ l₂.zip l₁ := by
                intro l₁
                induction l₁ with
                | nil => intro l₂ x hx; simp at hx
                | cons a l₁ ihl =>
                  intro l₂ x hx
                  cases l₂ with
                  | nil => simp at hx
                  | cons b l₂ =>
                    simp only [List.zip_cons_cons, List.mem_cons] at hx ⊢
                    cases hx with
                    | inl heq => subst heq; left; rfl
                    | inr htl => right; apply ihl l₂ x htl
              apply hZipSwap p₁.bits p₂.bits q hz
            | inr htl => right; apply ih ps₂ q htl
      apply forall2_outputs_of_pairPortBits mDst.outputPorts mSrc.outputPorts envDst envSrc hF2OutDS
      intro q hq t
      apply (hOutAgree (q.2, q.1) (hSwap mDst.outputPorts mSrc.outputPorts q hq) t).symm
  · -- Direction 2: `mSrc ⊑_sync mDst`
    apply toStreamModule_syncRefines mSrc mDst hIfaceSym
    intro envSrc hvSrc
    rcases evalCombDagOrder_valid_bits mDst cert.dstOrder hDagDst envSrc with ⟨envDst, hDstV, hInDst⟩
    have hInAgree : ∀ p ∈ mSrc.inputPorts, ∀ b ∈ p.bits, ∀ t,
        evalBitAt (envSrc t) b = evalBitAt (envDst t) b := by
      intro p hp b hb t
      rw [← hInEq] at hp
      apply (hInDst p hp b hb t).symm
    have hOutAgree := checkLratEquiv_outputs_agree mSrc mDst cert hchk envSrc envDst hvSrc hDstV hInAgree
    refine ⟨envDst, hDstV, ?_, ?_⟩
    · apply forall2_outputs_of_pairPortBits mSrc.inputPorts mDst.inputPorts envSrc envDst hF2InSD
      intro q hq t
      rw [hInEq] at hq
      rcases pairPortBits_self_mem hq with ⟨heq, p, hp, hb⟩
      rw [← heq]
      apply hInAgree p hp q.1 hb t
    · apply forall2_outputs_of_pairPortBits mSrc.outputPorts mDst.outputPorts envSrc envDst hF2OutSD hOutAgree

/-! ## 5. Certified 3-Phase Abstraction-Lifting Flow (`Reverse-Engineer & Lift → Invariant Opt → Lower`) -/

/-- Cell-level invariant soundness: `checkInvProof` depends only on `cellsValid mCtx.cells env`,
    so any context subblock `ctxCells` can certify an interface invariant clause locally without
    requiring module-level initializers. -/
theorem checkInvProof_cells_sound (mCtx : YosysModule) (shift : Nat) (steps : List LratStep)
    (invCid : Nat) (invCl : Clause)
    (hchk : checkInvProof mCtx shift steps invCid invCl = true)
    (env : NetEnv) (hv : cellsValid mCtx.cells env) (t : Nat) :
    evalClause (combVal shift (env t) (env t)) invCl = true := by
  simp only [checkInvProof, buildInvInitDB] at hchk
  cases hInit : addModuleCellsCnf shift false mCtx.cells ((∅ : ClauseDB).insert 0 [1]) 1 with
  | none => rw [hInit] at hchk; simp at hchk
  | some p =>
    rw [hInit] at hchk
    dsimp only at hchk
    cases hRun : runLratSteps p.1 steps with
    | none => rw [hRun] at hchk; simp at hchk
    | some dbFinal =>
      rw [hRun] at hchk
      dsimp only at hchk
      simp only [beq_iff_eq] at hchk
      have hDb0 := db0_satisfied shift (env t) (env t)
      have hDbMid := addModuleCellsCnf_sound shift false env env t mCtx.cells hv _ _ p.1 p.2 hDb0 hInit
      have hDbFin := runLratSteps_sound _ steps p.1 dbFinal hDbMid hRun
      apply hDbFin invCid invCl hchk

/-- **Local LRAT Context-Invariant + Modular Subblock Replacement Theorem**:
    Certifies an interface invariant clause `invCl` on the abstracted context `ctxCells` via
    local `LratChecker.checkInvProof`, then discharges `subblock_replace_under_inv_syncEquiv`
    so the active subblock `subCells` can be redesigned into `optCells` using clean custom
    algebraic Lean 4 proofs assuming `invCl`. -/
theorem lrat_ctx_inv_subblock_replace_syncEquiv
    (m mCtx : YosysModule) (subCells ctxCells optCells : List Cell)
    (boundary : Nat → Prop) (shift : Nat) (steps : List LratStep)
    (invCid : Nat) (invCl : Clause)
    (hCtxEq : mCtx.cells = ctxCells)
    (hInvChk : checkInvProof mCtx shift steps invCid invCl = true)
    (hPart : ∀ c, c ∈ m.cells ↔ c ∈ subCells ∨ c ∈ ctxCells)
    (hPortsCov : ∀ p ∈ m.ports, bitsCovered boundary p.bits)
    (hCtxPres : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      (cellsValid ctxCells env₁ ↔ cellsValid ctxCells env₂))
    (hInitsPres : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      (initsValid m.inits env₁ ↔ initsValid m.inits env₂))
    (hFwd : ∀ env,
      (∀ t, evalClause (combVal shift (env t) (env t)) invCl = true) →
      cellsValid subCells env →
      ∃ env', envAgreeOn boundary env' env ∧ cellsValid optCells env')
    (hBwd : ∀ env,
      (∀ t, evalClause (combVal shift (env t) (env t)) invCl = true) →
      cellsValid optCells env →
      ∃ env', envAgreeOn boundary env' env ∧ cellsValid subCells env') :
    (concretiseSubblock m ctxCells optCells).toStreamModule ≃_sync m.toStreamModule := by
  apply subblock_replace_under_inv_syncEquiv m subCells ctxCells optCells boundary
    (fun env => ∀ t, evalClause (combVal shift (env t) (env t)) invCl = true)
    hPart hPortsCov _ hCtxPres hInitsPres hFwd hBwd
  intro env hCtxV t
  apply checkInvProof_cells_sound mCtx shift steps invCid invCl hInvChk env (by rw [hCtxEq]; apply hCtxV) t

/-- **Certified 3-Phase Abstraction-Lifting Pipeline Theorem (`Reverse-Engineer & Lift → Opt → Lower`)**:
    1. **Phase 1 (Reverse-Engineering & Certified Lifting):** Local/modular `LratChecker` raises a
       flattened gate-level netlist `mRaw` into a structured high-level operator netlist `mLifted`.
    2. **Phase 2 (Raised-Abstraction Invariant Redesign):** Clean algebraic / modular Graphiti
       Lean 4 proofs transform `mLifted` into `mArch` (`mArch ≃_sync mLifted`).
    3. **Phase 3 (Certified Lowering & Local 6-LUT Compression):** `LratChecker` certifies the final
       native `WIDTH ≤ 6` `$lut` lowering `mArch → mFinal`.
    Yields unconditional end-to-end `mFinal.toStreamModule ≃_sync mRaw.toStreamModule`. -/
theorem three_phase_lift_opt_lower_syncEquiv
    (mRaw mLifted mArch mFinal : YosysModule)
    (certLift certLower : LratEquivCert)
    (hLift : checkLratEquiv mRaw mLifted certLift = true)
    (hArch : mArch.toStreamModule ≃_sync mLifted.toStreamModule)
    (hLower : checkLratEquiv mArch mFinal certLower = true) :
    mFinal.toStreamModule ≃_sync mRaw.toStreamModule := by
  have h1 : mLifted.toStreamModule ≃_sync mRaw.toStreamModule :=
    checkLratEquiv_syncEquiv mRaw mLifted certLift hLift
  have h3 : mFinal.toStreamModule ≃_sync mArch.toStreamModule :=
    checkLratEquiv_syncEquiv mArch mFinal certLower hLower
  apply syncEquiv_trans h3 (syncEquiv_trans hArch h1)

#print axioms subblock_replace_under_inv_syncEquiv
#print axioms crossModule_inv_chain_syncEquiv
#print axioms module_replace_under_inductive_inv_syncEquiv
#print axioms subblock_replace_under_inductive_inv_syncEquiv
#print axioms module_replace_under_inductive_inv_obsEquiv
#print axioms checkInvProof_sound
#print axioms checkLratEquiv_syncEquiv
#print axioms checkInvProof_cells_sound
#print axioms lrat_ctx_inv_subblock_replace_syncEquiv
#print axioms three_phase_lift_opt_lower_syncEquiv

end Graphiti.RTLIL.Abstractor
