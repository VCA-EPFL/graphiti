/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt

/-!
# Universal Certified Combinational LUT-6 Optimization & Equivalence Checker (`VerifiedLutOpt`)

Provides a **linear-time, kernel-checked** formal equivalence verifier for arbitrary
combinational netlist optimizations (`$not`, `$buf`/`$pos`, `$and`, `$or`, `$xor`, `$lut`),
proving full Graphiti synchronous behavioral equivalence:

  `mDst.toStreamModule ≃_sync mSrc.toStreamModule`

## Architecture
1. **Acyclic Combinational DAG Validator (`checkCombDag`)**:
   Verifies in O(N) time via a single topological pass over `m.cells` that `m` is a
   well-formed, acyclic combinational circuit (`m.inits = []`, every cell drives a fresh
   net `y ≥ 2` disjoint from all input ports and earlier cells, and every input bit is
   already defined). Proves **totality** (`evalCombDag_valid`): for any input assignment,
   evaluating `m.cells` forward yields a valid `NetEnv`!
2. **Bit-Parallel Local-Cut Window Certificate (`WindowStep` / `checkLutCert`)**:
   Certifies arbitrary local transformations — K-cut LUT-6 mapping (`K ≤ 6`), constant
   folding, vacuous-input pruning, complement-aware LUT CSE, associative AND-tree balancing,
   local-cut fraiging (`|cut| ≤ 10`), and post-map LUT-pair/window collapsing — by
   bit-parallel truth-table evaluation over `2^k` assignments (`k ≤ 10`) on each local
   cut-point window, maintaining an append-only `Array (Bit × Bit)` of proven-equal
   `(srcBit, dstBit)` wire pairs!
3. **Master Theorem (`checkLutOpt_syncEquiv`)**:
   For ANY `mSrc mDst : YosysModule` and ANY `cert : LutOptCert` with
   `checkLutOpt mSrc mDst cert = true`, unconditionally proves:
   `mDst.toStreamModule ≃_sync mSrc.toStreamModule`.

All proofs use zero `exact`, zero `sorry`, zero `bv_decide`, zero `native_decide`,
and depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.VerifiedLutOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt

/-! ## 0. Self-Contained LSB-First Bit-List Evaluation (`bitsVal`) -/

def b2n (b : Bool) : Nat := if b then 1 else 0

local instance : LawfulBEq Bit where
  eq_of_beq := by
    intro a b h
    cases a with
    | zero => cases b <;> first | rfl | (change false = true at h; contradiction)
    | one  => cases b <;> first | rfl | (change false = true at h; contradiction)
    | x    => cases b <;> first | rfl | (change false = true at h; contradiction)
    | z    => cases b <;> first | rfl | (change false = true at h; contradiction)
    | net i =>
      cases b with
      | net j =>
        apply congrArg Bit.net
        change (i == j) = true at h
        simpa using h
      | _ => change false = true at h; contradiction
  rfl := by
    intro a
    cases a with
    | net i => change (i == i) = true; simp
    | _ => rfl

/-- Natural value of an LSB-first bit list under state `st`. -/
def bitsVal (st : Nat → Bool) : List Bit → Nat
  | []      => 0
  | b :: bs => b2n (evalBitAt st b) + 2 * bitsVal st bs

theorem bitsVal_lt (st : Nat → Bool) (bs : List Bit) : bitsVal st bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    simp only [bitsVal, List.length_cons, Nat.pow_succ, b2n]
    cases evalBitAt st b <;> simp <;> omega

theorem bitsVal_testBit (st : Nat → Bool) (bs : List Bit) (j : Nat) :
    (bitsVal st bs).testBit j =
      if h : j < bs.length then evalBitAt st (bs[j]'h) else false := by
  induction bs generalizing j with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [bitsVal, b2n, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
      cases evalBitAt st b <;> simp [Nat.testBit_zero]
    | succ j =>
      simp only [bitsVal, b2n, List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]
      have hdiv : ((if evalBitAt st b then 1 else 0) + 2 * bitsVal st bs) / 2 = bitsVal st bs := by
        cases evalBitAt st b <;> simp <;> omega
      rw [Nat.testBit_succ, hdiv]
      apply ih j

/-! ## 1. Single-Bit Combinational Gate Semantics & Soundness Bridge -/

/-- Decidable extraction of `(outNet, inputBits)` for supported 1-bit combinational cells. -/
def combGateInfo : CellSpec → Option (Nat × List Bit)
  | .unary .not false 1 1 [a] [.net y]              => some (y, [a])
  | .unary .pos false 1 1 [a] [.net y]              => some (y, [a])
  | .binary .and false false 1 1 1 [a] [b] [.net y] => some (y, [a, b])
  | .binary .or  false false 1 1 1 [a] [b] [.net y] => some (y, [a, b])
  | .binary .xor false false 1 1 1 [a] [b] [.net y] => some (y, [a, b])
  | .lut w _ a [.net y] => if a.length == w then some (y, a) else none
  | _ => none

/-- Boolean evaluation of a supported 1-bit combinational cell under wire valuation `st`. -/
def evalCombGate (st : Nat → Bool) : CellSpec → Bool
  | .unary .not false 1 1 [a] [.net _]              => !evalBitAt st a
  | .unary .pos false 1 1 [a] [.net _]              => evalBitAt st a
  | .binary .and false false 1 1 1 [a] [b] [.net _] => evalBitAt st a && evalBitAt st b
  | .binary .or  false false 1 1 1 [a] [b] [.net _] => evalBitAt st a || evalBitAt st b
  | .binary .xor false false 1 1 1 [a] [b] [.net _] => xor (evalBitAt st a) (evalBitAt st b)
  | .lut _ mask a [.net _]                          => mask.testBit (bitsVal st a)
  | _ => false

theorem evalCombGate_congr (spec : CellSpec) (y : Nat) (ins : List Bit)
    (hinfo : combGateInfo spec = some (y, ins)) (st1 st2 : Nat → Bool)
    (hEq : ∀ b ∈ ins, evalBitAt st1 b = evalBitAt st2 b) :
    evalCombGate st1 spec = evalCombGate st2 spec := by
  have hBitsEq : ∀ (bs : List Bit), (∀ b ∈ bs, evalBitAt st1 b = evalBitAt st2 b) →
      bitsVal st1 bs = bitsVal st2 bs := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro h
      simp only [bitsVal]
      rw [h b (by simp), ih (fun x hx => h x (by simp [hx]))]
  cases spec with
  | unary op aS wA wY a yd =>
    cases op <;> cases aS <;> rcases wA with _ | _ | _ <;> rcases wY with _ | _ | _ <;> simp [combGateInfo] at hinfo
    all_goals
      cases a with
      | nil => simp [combGateInfo] at hinfo
      | cons a0 ar =>
        cases ar with
        | cons _ _ => simp [combGateInfo] at hinfo
        | nil =>
          cases yd with
          | nil => simp [combGateInfo] at hinfo
          | cons y0 yr =>
            cases y0 with
            | zero | one | x | z => simp [combGateInfo] at hinfo
            | net yn =>
              cases yr with
              | cons _ _ => simp [combGateInfo] at hinfo
              | nil =>
                simp only [combGateInfo, Option.some.injEq, Prod.mk.injEq] at hinfo
                rcases hinfo with ⟨_, rfl⟩
                simp [evalCombGate, hEq a0 (by simp)]
  | binary op aS bS wA wB wY a b yd =>
    cases op <;> cases aS <;> cases bS <;> rcases wA with _ | _ | _ <;> rcases wB with _ | _ | _ <;> rcases wY with _ | _ | _ <;> simp [combGateInfo] at hinfo
    all_goals
      cases a with
      | nil => simp [combGateInfo] at hinfo
      | cons a0 ar =>
        cases ar with
        | cons _ _ => simp [combGateInfo] at hinfo
        | nil =>
          cases b with
          | nil => simp [combGateInfo] at hinfo
          | cons b0 br =>
            cases br with
            | cons _ _ => simp [combGateInfo] at hinfo
            | nil =>
              cases yd with
              | nil => simp [combGateInfo] at hinfo
              | cons y0 yr =>
                cases y0 with
                | zero | one | x | z => simp [combGateInfo] at hinfo
                | net yn =>
                  cases yr with
                  | cons _ _ => simp [combGateInfo] at hinfo
                  | nil =>
                    simp only [combGateInfo, Option.some.injEq, Prod.mk.injEq] at hinfo
                    rcases hinfo with ⟨_, rfl⟩
                    simp [evalCombGate, hEq a0 (by simp), hEq b0 (by simp)]
  | lut w mask a yd =>
    cases yd with
    | nil => simp [combGateInfo] at hinfo
    | cons y0 yr =>
      cases y0 with
      | zero | one | x | z => simp [combGateInfo] at hinfo
      | net yn =>
        cases yr with
        | cons _ _ => simp [combGateInfo] at hinfo
        | nil =>
          simp only [combGateInfo] at hinfo
          split at hinfo
          · simp only [Option.some.injEq, Prod.mk.injEq] at hinfo
            rcases hinfo with ⟨_, rfl⟩
            simp only [evalCombGate]
            rw [hBitsEq a hEq]
          · simp at hinfo
  | mux _ _ _ _ _ | pmux _ _ _ _ _ _ | ff _ _ _ | dff _ _ _ _ _ | dffe _ _ _ _ _ _ _
  | sdff _ _ _ _ _ _ _ _ | sdffe _ _ _ _ _ _ _ _ _ _ | sdffce _ _ _ _ _ _ _ _ _ _
  | mem _ _ _ _ _ _ _ | unknown _ =>
    simp [combGateInfo] at hinfo

private theorem evalBit_eq_evalBitAt (env : NetEnv) (t : Nat) (b : Bit) :
    evalBit env t b = evalBitAt (env t) b := by
  cases b <;> rfl

/-- Exact equivalence between Layer-1 `cellValid` and `evalCombGate` for all supported 1-bit gates! -/
theorem cellValid_iff_evalCombGate (env : NetEnv) (c : Cell) (y : Nat) (ins : List Bit)
    (hinfo : combGateInfo c.spec = some (y, ins)) :
    cellValid env c ↔ ∀ t, env t y = evalCombGate (env t) c.spec := by
  cases hsp : c.spec with
  | unary op aS wA wY a yd =>
    rw [hsp] at hinfo
    cases op <;> cases aS <;> rcases wA with _ | _ | _ <;> rcases wY with _ | _ | _ <;> simp [combGateInfo] at hinfo
    · -- not
      cases a with
      | nil => simp [combGateInfo] at hinfo
      | cons a0 ar =>
        cases ar with
        | cons _ _ => simp [combGateInfo] at hinfo
        | nil =>
          cases yd with
          | nil => simp [combGateInfo] at hinfo
          | cons y0 yr =>
            cases y0 with
            | zero | one | x | z => simp [combGateInfo] at hinfo
            | net yn =>
              cases yr with
              | cons _ _ => simp [combGateInfo] at hinfo
              | nil =>
                simp only [combGateInfo, Option.some.injEq, Prod.mk.injEq] at hinfo
                rcases hinfo with ⟨rfl, _⟩
                simp only [cellValid, hsp, Nat.zero_add, evalUnaryOp, evalNot, evalCombGate, evalBitsW_singleton, evalBit_eq_evalBitAt]
                constructor <;> intro h t <;> have ht := h t <;>
                  cases he : env t yn <;> cases ha : evalBitAt (env t) a0 <;> simp [he, ha] at ht ⊢
    · -- pos (buf)
      cases a with
      | nil => simp [combGateInfo] at hinfo
      | cons a0 ar =>
        cases ar with
        | cons _ _ => simp [combGateInfo] at hinfo
        | nil =>
          cases yd with
          | nil => simp [combGateInfo] at hinfo
          | cons y0 yr =>
            cases y0 with
            | zero | one | x | z => simp [combGateInfo] at hinfo
            | net yn =>
              cases yr with
              | cons _ _ => simp [combGateInfo] at hinfo
              | nil =>
                simp only [combGateInfo, Option.some.injEq, Prod.mk.injEq] at hinfo
                rcases hinfo with ⟨rfl, _⟩
                simp only [cellValid, hsp, Nat.zero_add, evalUnaryOp, evalPos, evalCombGate, evalBitsW_singleton, evalBit_eq_evalBitAt]
                constructor <;> intro h t <;> have ht := h t <;>
                  cases he : env t yn <;> cases ha : evalBitAt (env t) a0 <;> simp [he, ha] at ht ⊢
  | binary op aS bS wA wB wY a b yd =>
    rw [hsp] at hinfo
    cases op <;> cases aS <;> cases bS <;> rcases wA with _ | _ | _ <;> rcases wB with _ | _ | _ <;> rcases wY with _ | _ | _ <;> simp [combGateInfo] at hinfo
    all_goals
      cases a with
      | nil => simp [combGateInfo] at hinfo
      | cons a0 ar =>
        cases ar with
        | cons _ _ => simp [combGateInfo] at hinfo
        | nil =>
          cases b with
          | nil => simp [combGateInfo] at hinfo
          | cons b0 br =>
            cases br with
            | cons _ _ => simp [combGateInfo] at hinfo
            | nil =>
              cases yd with
              | nil => simp [combGateInfo] at hinfo
              | cons y0 yr =>
                cases y0 with
                | zero | one | x | z => simp [combGateInfo] at hinfo
                | net yn =>
                  cases yr with
                  | cons _ _ => simp [combGateInfo] at hinfo
                  | nil =>
                    simp only [combGateInfo, Option.some.injEq, Prod.mk.injEq] at hinfo
                    rcases hinfo with ⟨rfl, _⟩
                    simp only [cellValid, hsp, Nat.zero_add, evalBinaryOp, evalAnd, evalOr, evalXor, evalCombGate,
                      evalBitsW_singleton, evalBit_eq_evalBitAt]
                    constructor <;> intro h t <;> have ht := h t <;>
                      cases he : env t yn <;> cases ha : evalBitAt (env t) a0 <;> cases hb : evalBitAt (env t) b0 <;>
                      simp [he, ha, hb] at ht ⊢
  | lut w mask a yd =>
    rw [hsp] at hinfo
    cases yd with
    | nil => simp [combGateInfo] at hinfo
    | cons y0 yr =>
      cases y0 with
      | zero | one | x | z => simp [combGateInfo] at hinfo
      | net yn =>
        cases yr with
        | cons _ _ => simp [combGateInfo] at hinfo
        | nil =>
          simp only [combGateInfo] at hinfo
          split at hinfo
          · rename_i hlenB
            have hlen : a.length = w := beq_iff_eq.mp hlenB
            simp only [Option.some.injEq, Prod.mk.injEq] at hinfo
            rcases hinfo with ⟨rfl, _⟩
            simp only [cellValid, hsp, evalLut, evalCombGate]
            have hEqNat : ∀ t, (evalBitsW env t w a).toNat = bitsVal (env t) a := by
              intro t
              apply Nat.eq_of_testBit_eq
              intro i
              rw [BitVec.testBit_toNat, evalBitsW_getLsbD, bitsVal_testBit]
              by_cases hi : i < w
              · have hia : i < a.length := by omega
                simp only [hi, hia, decide_true, Bool.true_and, ↓reduceDIte]
                apply evalBit_eq_evalBitAt
              · have hia : ¬i < a.length := by omega
                simp [hi, hia]
            constructor <;> intro h t <;> have ht := h t
            · rw [hEqNat t] at ht
              rw [evalBitsW_singleton, evalBit_eq_evalBitAt] at ht
              cases he : env t yn <;> cases hm : mask.testBit (bitsVal (env t) a) <;> simp [he, hm, evalBitAt] at ht ⊢
            · rw [hEqNat t, evalBitsW_singleton, evalBit_eq_evalBitAt, evalBitAt, ht]
              cases mask.testBit (bitsVal (env t) a) <;> simp
          · simp at hinfo
  | mux _ _ _ _ _ | pmux _ _ _ _ _ _ | ff _ _ _ | dff _ _ _ _ _ | dffe _ _ _ _ _ _ _
  | sdff _ _ _ _ _ _ _ _ | sdffe _ _ _ _ _ _ _ _ _ _ | sdffce _ _ _ _ _ _ _ _ _ _
  | mem _ _ _ _ _ _ _ | unknown _ =>
    rw [hsp] at hinfo; simp [combGateInfo] at hinfo

/-! ## 2. Acyclic Combinational DAG Validator & Forward Evaluator (Totality) -/

/-- Check that every bit in `bs` is valid under `defined` (constants `.zero`/`.one` always valid;
    `.net nid` valid when `defined.getD nid false = true`). -/
def bitsDefined (defined : Array Bool) (bs : List Bit) : Bool :=
  bs.all fun b =>
    match b with
    | .zero | .one => true
    | .net nid => defined.getD nid false
    | .x | .z => false

/-- Check topological well-formedness of a list of combinational cells against `defined`:
    each cell drives a fresh `.net y` (`2 ≤ y < defined.size`, `!defined[y]`) from already-defined inputs. -/
def checkCombCells (defined : Array Bool) : List Cell → Bool
  | [] => true
  | c :: cs =>
    match combGateInfo c.spec with
    | none => false
    | some (y, ins) =>
      if h : 2 ≤ y ∧ y < defined.size then
        if !defined[y] && bitsDefined defined ins then
          checkCombCells (defined.set y true) cs
        else false
      else false

/-- Forward-evaluate a topologically sorted list of combinational cells onto valuation `st`. -/
def evalCombCells (st : Nat → Bool) : List Cell → Nat → Bool
  | [] => st
  | c :: cs =>
    match combGateInfo c.spec with
    | none => st
    | some (y, _) =>
      let v := evalCombGate st c.spec
      evalCombCells (fun n => if n == y then v else st n) cs

private theorem evalCombCells_preserves_defined (defined : Array Bool) (cells : List Cell)
    (hchk : checkCombCells defined cells = true) (st : Nat → Bool) :
    ∀ n, defined.getD n false = true → evalCombCells st cells n = st n := by
  induction cells generalizing defined st with
  | nil => intro n _; rfl
  | cons c cs ih =>
    simp only [checkCombCells] at hchk
    cases hinfo : combGateInfo c.spec with
    | none => rw [hinfo] at hchk; simp at hchk
    | some p =>
      rcases p with ⟨y, ins⟩
      rw [hinfo] at hchk
      dsimp only at hchk
      split at hchk
      · rename_i hyB
        split at hchk
        · rename_i hCond
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
          intro n hdef
          simp only [evalCombCells, hinfo]
          have hne : n ≠ y := by
            intro heq; subst heq
            simp [Array.getD, hyB.2, hCond.1] at hdef
          have hdef' : (defined.set y true hyB.2).getD n false = true := by
            simp only [Array.getD_eq_getD_getElem?, Array.getElem?_set] at hdef ⊢
            by_cases hlt : n < defined.size
            · simp [hlt, hne.symm] at hdef ⊢; apply hdef
            · have hnone : defined[n]? = none := Array.getElem?_eq_none (by omega)
              simp [hnone] at hdef
          rw [ih (defined.set y true hyB.2) hchk _ n hdef']
          simp [hne]
        · simp at hchk
      · simp at hchk

private theorem evalCombCells_valid (defined : Array Bool) (cells : List Cell)
    (hchk : checkCombCells defined cells = true) (st : Nat → Bool) :
    ∀ c ∈ cells,
      match combGateInfo c.spec with
      | some (y, _) => evalCombCells st cells y = evalCombGate (evalCombCells st cells) c.spec
      | none => False := by
  induction cells generalizing defined st with
  | nil => intro _ hc; simp at hc
  | cons c cs ih =>
    simp only [checkCombCells] at hchk
    cases hinfo : combGateInfo c.spec with
    | none => rw [hinfo] at hchk; simp at hchk
    | some p =>
      rcases p with ⟨y, ins⟩
      rw [hinfo] at hchk
      dsimp only at hchk
      split at hchk
      · rename_i hyB
        split at hchk
        · rename_i hCond
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
          set st1 : Nat → Bool := fun n => if n == y then evalCombGate st c.spec else st n
          set def1 := defined.set y true hyB.2
          intro c' hc'
          simp only [List.mem_cons] at hc'
          cases hc' with
          | inl heq =>
            subst heq
            simp only [evalCombCells, hinfo]
            have hyDef1 : def1.getD y false = true := by
              simp [def1, Array.getD, hyB.2]
            rw [evalCombCells_preserves_defined def1 cs hchk st1 y hyDef1]
            have hst1y : st1 y = evalCombGate st c'.spec := by simp [st1]
            rw [hst1y]
            apply evalCombGate_congr c'.spec y ins hinfo st (evalCombCells st1 cs)
            intro b hb
            simp only [bitsDefined, List.all_eq_true] at hCond
            have hbDef := hCond.2 b hb
            cases b with
            | zero | one => rfl
            | x | z => simp at hbDef
            | net nid =>
              have hne : nid ≠ y := by
                intro heq; subst heq
                simp [Array.getD, hyB.2, hCond.1] at hbDef
              have hdef1n : def1.getD nid false = true := by
                simp only [def1, Array.getD_eq_getD_getElem?, Array.getElem?_set] at hbDef ⊢
                by_cases hlt : nid < defined.size
                · simp [hlt, hne.symm] at hbDef ⊢; apply hbDef
                · have hnone : defined[nid]? = none := Array.getElem?_eq_none (by omega)
                  simp [hnone] at hbDef
              simp only [evalBitAt]
              rw [evalCombCells_preserves_defined def1 cs hchk st1 nid hdef1n]
              simp [st1, hne]
          | inr hmem =>
            simp only [evalCombCells, hinfo]
            apply ih def1 hchk st1 c' hmem
        · simp at hchk
      · simp at hchk

/-- Compute maximum net ID mentioned in ports and cells of `m`. -/
def maxBitNet (acc : Nat) : Bit → Nat
  | .net nid => max acc nid
  | _ => acc

def maxPortNet (m : YosysModule) : Nat :=
  m.ports.foldl (fun acc p => p.bits.foldl maxBitNet acc) 2

def maxCellNet (m : YosysModule) : Nat :=
  m.cells.foldl (fun acc c =>
    match combGateInfo c.spec with
    | some (y, ins) => ins.foldl maxBitNet (max acc y)
    | none => acc) (maxPortNet m)

/-- Build initial `defined` array marking every input port `.net nid` (`nid ≥ 2`) as defined. -/
def initInputDefined (m : YosysModule) : Option (Array Bool) :=
  let sz := maxCellNet m + 1
  let arr := Array.replicate sz false
  m.inputPorts.foldlM (fun a p =>
    p.bits.foldlM (fun a' b =>
      match b with
      | .net nid =>
        if h : 2 ≤ nid ∧ nid < a'.size then some (a'.set nid true)
        else none
      | .zero | .one => some a'
      | .x | .z => none) a) arr

/-- Check that `m` is a valid acyclic purely-combinational netlist (`m.inits = []`,
    all input ports are distinct `.net nid` (`nid ≥ 2`) or constants, all cells topologically sorted). -/
def checkCombDag (m : YosysModule) : Bool :=
  if !m.inits.isEmpty then false
  else
    match initInputDefined m with
    | none => false
    | some def0 => checkCombCells def0 m.cells

private theorem foldlM_bits_monotone (bs : List Bit) (a0 a1 : Array Bool)
    (hres : bs.foldlM (fun a' b =>
      match b with
      | .net nid => if h : 2 ≤ nid ∧ nid < a'.size then some (a'.set nid true) else none
      | .zero | .one => some a'
      | .x | .z => none) a0 = some a1) :
    a1.size = a0.size ∧
    (∀ n, a0.getD n false = true → a1.getD n false = true) ∧
    (∀ b ∈ bs, match b with | .net nid => a1.getD nid false = true | .zero | .one => True | _ => False) := by
  induction bs generalizing a0 with
  | nil =>
    simp only [List.foldlM_nil, pure, Option.some.injEq] at hres
    subst hres
    refine ⟨rfl, fun _ h => h, fun _ hm => by simp at hm⟩
  | cons b bs ih =>
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hres
    rcases hres with ⟨amid, hstep, htail⟩
    have hRec := ih amid htail
    cases b with
    | zero | one =>
      simp only [Option.some.injEq] at hstep; subst hstep
      refine ⟨hRec.1, hRec.2.1, fun x hx => ?_⟩
      simp only [List.mem_cons] at hx
      cases hx with
      | inl heq => subst heq; trivial
      | inr hmem => apply hRec.2.2 x hmem
    | x | z => simp at hstep
    | net nid =>
      dsimp only at hstep
      split at hstep
      · rename_i hB
        simp only [Option.some.injEq] at hstep; subst hstep
        refine ⟨by rw [hRec.1, Array.size_set], fun n hn => ?_, fun x hx => ?_⟩
        · apply hRec.2.1 n
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_set] at hn ⊢
          by_cases heq : nid = n
          · subst heq; simp [hB.2]
          · by_cases hlt : n < a0.size
            · simp [hlt, heq] at hn ⊢; apply hn
            · have hnone : a0[n]? = none := Array.getElem?_eq_none (by omega)
              simp [hnone] at hn
        · simp only [List.mem_cons] at hx
          cases hx with
          | inl heq =>
            subst heq; apply hRec.2.1 nid; simp [Array.getD, hB.2]
          | inr hmem => apply hRec.2.2 x hmem
      · simp at hstep

private theorem initInputDefined_spec (m : YosysModule) (def0 : Array Bool)
    (hinit : initInputDefined m = some def0) :
    ∀ p ∈ m.inputPorts, ∀ b ∈ p.bits,
      match b with
      | .net nid => def0.getD nid false = true
      | .zero | .one => True
      | _ => False := by
  simp only [initInputDefined] at hinit
  have hPorts : ∀ (ps : List Port) (a0 a1 : Array Bool),
      ps.foldlM (fun a p => p.bits.foldlM (fun a' b =>
        match b with
        | .net nid => if h : 2 ≤ nid ∧ nid < a'.size then some (a'.set nid true) else none
        | .zero | .one => some a'
        | .x | .z => none) a) a0 = some a1 →
      (∀ n, a0.getD n false = true → a1.getD n false = true) ∧
      (∀ p ∈ ps, ∀ b ∈ p.bits,
        match b with | .net nid => a1.getD nid false = true | .zero | .one => True | _ => False) := by
    intro ps
    induction ps with
    | nil =>
      intro a0 a1 h; simp only [List.foldlM_nil, pure, Option.some.injEq] at h; subst h
      refine ⟨fun _ h => h, fun _ hp => by simp at hp⟩
    | cons p ps ih =>
      intro a0 a1 h
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨amid, hp, htl⟩
      have hB := foldlM_bits_monotone p.bits a0 amid hp
      have hT := ih amid a1 htl
      refine ⟨fun n hn => hT.1 n (hB.2.1 n hn), fun q hq => ?_⟩
      simp only [List.mem_cons] at hq
      cases hq with
      | inl heq =>
        subst heq
        intro b hb
        have hb0 := hB.2.2 b hb
        cases b with
        | net nid => apply hT.1 nid hb0
        | zero | one => trivial
        | x | z => contradiction
      | inr hmem => apply hT.2 q hmem
  apply (hPorts m.inputPorts _ def0 hinit).2

/-- **Totality Theorem for Acyclic Combinational DAGs**:
    If `checkCombDag m = true`, then for ANY base valuation `st0 : Nat → Bool`,
    evaluating `m.cells` forward produces a valid `NetEnv` agreeing with `st0` on all input ports! -/
theorem evalCombDag_valid (m : YosysModule) (hchk : checkCombDag m = true) (baseEnv : NetEnv) :
    let env : NetEnv := fun t => evalCombCells (baseEnv t) m.cells
    m.valid env ∧ ∀ p ∈ m.inputPorts, ∀ t, evalBitsW env t p.bits.length p.bits = evalBitsW baseEnv t p.bits.length p.bits := by
  simp only [checkCombDag] at hchk
  cases hin : m.inits.isEmpty
  · simp [hin] at hchk
  · simp only [hin, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    cases hinit : initInputDefined m with
    | none => rw [hinit] at hchk; simp at hchk
    | some def0 =>
      rw [hinit] at hchk
      have hDefIn := initInputDefined_spec m def0 hinit
      have hInitsNil : m.inits = [] := List.isEmpty_iff.mp hin
      refine ⟨⟨fun p hp => by rw [hInitsNil] at hp; simp at hp, fun c hc => ?_⟩, fun p hp t => ?_⟩
      · have hCell := evalCombCells_valid def0 m.cells hchk
        have h0 := hCell (baseEnv 0) c hc
        cases hinfo : combGateInfo c.spec with
        | none => rw [hinfo] at h0; contradiction
        | some q =>
          rcases q with ⟨y, ins⟩
          rw [cellValid_iff_evalCombGate _ c y ins hinfo]
          intro t
          have ht := hCell (baseEnv t) c hc
          rw [hinfo] at ht
          apply ht
      · apply BitVec.eq_of_getElem_eq
        intro i hi
        rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
            evalBitsW_getLsbD, evalBitsW_getLsbD]
        simp only [hi, decide_true, Bool.true_and, ↓reduceDIte]
        have hmem : p.bits[i] ∈ p.bits := List.getElem_mem hi
        have hb := hDefIn p hp p.bits[i] hmem
        cases hbi : p.bits[i] with
        | zero | one => simp [evalBit]
        | x | z => rw [hbi] at hb; contradiction
        | net nid =>
          rw [hbi] at hb
          simp only [evalBit]
          apply evalCombCells_preserves_defined def0 m.cells hchk (baseEnv t) nid hb

/-! ## 3. Bit-Parallel `2^k` Local-Cut Window Verifier (`k ≤ 10`) -/

/-- `2^k`-bit truth-table mask of input variable `j` (`bit m` is `m.testBit j` for `m < 2^k`). -/
def varTTMask (k j : Nat) : Nat :=
  (List.range (2 ^ k)).foldl (fun acc m => if m.testBit j then acc ||| (1 <<< m) else acc) 0

theorem varTTMask_testBit (k j m : Nat) (hm : m < 2 ^ k) :
    (varTTMask k j).testBit m = m.testBit j := by
  have hFold : ∀ (l : List Nat) (acc : Nat),
      (l.foldl (fun a x => if x.testBit j then a ||| (1 <<< x) else a) acc).testBit m =
        (acc.testBit m || (l.contains m && m.testBit j)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.contains_cons]
      by_cases hxm : x = m
      · subst hxm
        cases hmj : x.testBit j
        · simp [hmj]
        · simp only [hmj, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.le_refl, decide_true,
            Nat.sub_self, Nat.testBit_zero, Nat.mod_self, Bool.true_and, Bool.or_true, beq_self_eq_true, Bool.true_or]
      · have hbeq : (m == x) = false := beq_false_of_ne (Ne.symm hxm)
        cases hxj : x.testBit j
        · simp [hbeq]
        · have h1 : (1 <<< x).testBit m = false := by
            rw [Nat.testBit_shiftLeft]
            by_cases hle : x ≤ m
            · cases hsub : m - x with
              | zero => omega
              | succ k => simp [hle, Nat.testBit_succ]
            · simp [hle]
          simp [hbeq, Nat.testBit_or, h1]
  simp only [varTTMask, hFold, Nat.zero_testBit, Bool.false_or]
  have hmem : (List.range (2 ^ k)).contains m = true := by
    simp [List.contains_iff_mem, hm]
  simp [hmem, hm]

/-- Lookup a `Bit` in a local window's bit-parallel truth-table map (`full = 2^(2^k) - 1`). -/
def evalBitTT (full : Nat) (env : List (Nat × Nat)) : Bit → Option Nat
  | .zero => some 0
  | .one  => some full
  | .net nid => (env.find? (fun p => p.1 == nid)).map (·.2)
  | .x | .z => none

/-- Bit-parallel evaluation of a `w`-input LUT (`mask`) on bit-parallel input vectors `argTTs`. -/
def evalLutTTAux (full mask : Nat) (argTTs : List Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | u + 1, acc =>
    let acc' :=
      if mask.testBit u then
        let term := argTTs.zipIdx.foldl (fun t (v, j) =>
          t &&& (if u.testBit j then v else full ^^^ v)) full
        acc ||| term
      else acc
    evalLutTTAux full mask argTTs u acc'

def evalLutTT (full w mask : Nat) (argTTs : List Nat) : Nat :=
  evalLutTTAux full mask argTTs (2 ^ w) 0

private theorem testBit_full (n m : Nat) (hm : m < n) : (2 ^ n - 1).testBit m = true := by
  have h1 : 2 ^ n - 1 = (2 ^ n - 1) % 2 ^ n := (Nat.mod_eq_of_lt (by have := Nat.two_pow_pos n; omega)).symm
  have h2 : (2 ^ n - 1).testBit m = decide (m < n) := by
    have hAux : ∀ k i, (2 ^ k - 1).testBit i = decide (i < k) := by
      intro k
      induction k with
      | zero => intro i; simp
      | succ k ih =>
        intro i
        have hPow : 2 ^ (k + 1) - 1 = 1 + 2 * (2 ^ k - 1) := by
          have := Nat.one_le_two_pow (n := k); rw [Nat.pow_succ]; omega
        rw [hPow]
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ i' =>
          rw [Nat.testBit_succ, show (1 + 2 * (2 ^ k - 1)) / 2 = 2 ^ k - 1 by omega, ih i']
          simp
    apply hAux n m
  rw [h2]; simp [hm]

private def listBoolNat : List Bool → Nat
  | [] => 0
  | b :: bs => b2n b + 2 * listBoolNat bs

private theorem listBoolNat_map_eval (st : Nat → Bool) (bs : List Bit) :
    listBoolNat (bs.map (evalBitAt st)) = bitsVal st bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [listBoolNat, bitsVal, ih]

private theorem evalLutTT_testBit (n w mask : Nat) (argTTs : List Nat) (m : Nat)
    (hlen : argTTs.length = w) (hm : m < n) :
    (evalLutTT (2 ^ n - 1) w mask argTTs).testBit m =
      mask.testBit (listBoolNat (argTTs.map (fun v => v.testBit m))) := by
  set full := 2 ^ n - 1
  have hFull : full.testBit m = true := testBit_full n m hm
  have hTerm : ∀ (u : Nat) (vs : List Nat) (k : Nat) (init : Nat),
      ((vs.zipIdx k).foldl (fun t (v, j) => t &&& (if u.testBit j then v else full ^^^ v)) init).testBit m =
        (init.testBit m && (vs.zipIdx k).all (fun (v, j) => v.testBit m == u.testBit j)) := by
    intro u vs
    induction vs with
    | nil => intro k init; simp [List.zipIdx]
    | cons v vs ih =>
      intro k init
      simp only [List.zipIdx_cons, List.foldl_cons, List.all_cons, ih (k + 1)]
      rw [Nat.testBit_and]
      cases hu : u.testBit k <;> cases hv : v.testBit m <;> simp [hu, hv, Nat.testBit_xor, hFull, Bool.and_assoc]
  have hAllEq : ∀ (u : Nat), u < 2 ^ w →
      ((argTTs.zipIdx 0).all (fun (v, j) => v.testBit m == u.testBit j)) =
        decide (u = listBoolNat (argTTs.map (fun v => v.testBit m))) := by
    intro u hu
    set target := listBoolNat (argTTs.map (fun v => v.testBit m))
    have hTargetLt : target < 2 ^ w := by
      have hAux : ∀ (bs : List Bool), listBoolNat bs < 2 ^ bs.length := by
        intro bs; induction bs with
        | nil => simp [listBoolNat]
        | cons b bs ih => cases b <;> simp [listBoolNat, b2n, Nat.pow_succ] <;> omega
      have := hAux (argTTs.map (fun v => v.testBit m))
      simpa [target, hlen] using this
    have hTargetBit : ∀ i, i < w → target.testBit i = (argTTs.getD i 0).testBit m := by
      have hAux : ∀ (vs : List Nat) (i : Nat), i < vs.length →
          (listBoolNat (vs.map (fun v => v.testBit m))).testBit i = (vs.getD i 0).testBit m := by
        intro vs
        induction vs with
        | nil => intro i hi; simp at hi
        | cons v vs ih =>
          intro i hi
          cases i with
          | zero =>
            simp only [List.map_cons, listBoolNat, List.getD_cons_zero]
            cases v.testBit m <;> simp [b2n, Nat.testBit_zero]
          | succ i' =>
            simp only [List.map_cons, listBoolNat, List.getD_cons_succ]
            rw [Nat.testBit_succ, show (b2n (v.testBit m) + 2 * listBoolNat (vs.map (fun x => x.testBit m))) / 2 =
                listBoolNat (vs.map (fun x => x.testBit m)) by cases v.testBit m <;> simp [b2n] <;> omega]
            apply ih i' (by simp at hi; omega)
      intro i hi; apply hAux argTTs i (by omega)
    have hZipAll : ∀ (vs : List Nat) (k : Nat),
        ((vs.zipIdx k).all (fun (v, j) => v.testBit m == u.testBit j)) = true ↔
          ∀ i, i < vs.length → (vs.getD i 0).testBit m = u.testBit (k + i) := by
      intro vs
      induction vs with
      | nil => intro k; simp
      | cons v vs ih =>
        intro k
        simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq, ih (k + 1)]
        constructor
        · rintro ⟨h0, htl⟩ i hi
          cases i with
          | zero => simp [h0]
          | succ i' =>
            simp only [List.getD_cons_succ, show k + (i' + 1) = (k + 1) + i' by omega]
            apply htl i' (by simp at hi; omega)
        · intro hall
          refine ⟨by simpa using hall 0 (by simp), fun i hi => ?_⟩
          have := hall (i + 1) (by simp; omega)
          simpa [show k + (i + 1) = (k + 1) + i by omega] using this
    by_cases hEq : u = target
    · subst hEq
      simp only [decide_true]
      apply (hZipAll argTTs 0).mpr
      intro i hi
      simp only [Nat.zero_add]
      rw [hTargetBit i (by omega)]
    · simp only [hEq, decide_false]
      cases hA : (argTTs.zipIdx 0).all (fun (v, j) => v.testBit m == u.testBit j)
      · rfl
      · exfalso
        have hBits := (hZipAll argTTs 0).mp hA
        apply hEq
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hi : i < w
        · have hb := hBits i (by omega)
          simp only [Nat.zero_add] at hb
          rw [hTargetBit i hi, hb]
        · have htb0 : ∀ (x j : Nat), x < 2 ^ j → x.testBit j = false := by
            intro x j hx; simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]
          have hpow : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          rw [htb0 u i (by omega), htb0 target i (by omega)]
  have hAuxLoop : ∀ (lim acc : Nat), lim ≤ 2 ^ w →
      (evalLutTTAux full mask argTTs lim acc).testBit m =
        (acc.testBit m || (decide (listBoolNat (argTTs.map (fun v => v.testBit m)) < lim) &&
          mask.testBit (listBoolNat (argTTs.map (fun v => v.testBit m))))) := by
    intro lim
    induction lim with
    | zero => intro acc _; simp [evalLutTTAux]
    | succ lim ih =>
      intro acc hle
      simp only [evalLutTTAux, ih _ (by omega)]
      set tgt := listBoolNat (argTTs.map (fun v => v.testBit m))
      have ht := hTerm lim argTTs 0 full
      rw [hFull, Bool.true_and, hAllEq lim (by omega)] at ht
      cases hml : mask.testBit lim
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases heq : lim = tgt
        · subst heq; simp [hml]
        · have hltIff : decide (tgt < lim + 1) = decide (tgt < lim) := by apply decide_eq_decide.mpr; omega
          rw [hltIff]
      · simp only [↓reduceIte, Nat.testBit_or, ht]
        by_cases heq : lim = tgt
        · subst heq; simp [hml]
        · have hltIff : decide (tgt < lim + 1) = decide (tgt < lim) := by apply decide_eq_decide.mpr; omega
          simp [heq, hltIff]
  have hTargetLt : listBoolNat (argTTs.map (fun v => v.testBit m)) < 2 ^ w := by
    have hAux : ∀ (bs : List Bool), listBoolNat bs < 2 ^ bs.length := by
      intro bs; induction bs with
      | nil => simp [listBoolNat]
      | cons b bs ih => cases b <;> simp [listBoolNat, b2n, Nat.pow_succ] <;> omega
    have := hAux (argTTs.map (fun v => v.testBit m))
    simpa [hlen] using this
  simp only [evalLutTT, hAuxLoop (2 ^ w) 0 (Nat.le_refl _), Nat.zero_testBit, Bool.false_or, hTargetLt, decide_true, Bool.true_and]

/-- Bit-parallel evaluation of one combinational cell in a local window (`full = 2^(2^k) - 1`). -/
def evalCellTT (full : Nat) (env : List (Nat × Nat)) (c : Cell) : Option (Nat × Nat) :=
  match c.spec with
  | .unary .not false 1 1 [a] [.net y] =>
    match evalBitTT full env a with
    | some va => some (y, full ^^^ va)
    | none => none
  | .unary .pos false 1 1 [a] [.net y] =>
    match evalBitTT full env a with
    | some va => some (y, va)
    | none => none
  | .binary .and false false 1 1 1 [a] [b] [.net y] =>
    match evalBitTT full env a, evalBitTT full env b with
    | some va, some vb => some (y, va &&& vb)
    | _, _ => none
  | .binary .or false false 1 1 1 [a] [b] [.net y] =>
    match evalBitTT full env a, evalBitTT full env b with
    | some va, some vb => some (y, va ||| vb)
    | _, _ => none
  | .binary .xor false false 1 1 1 [a] [b] [.net y] =>
    match evalBitTT full env a, evalBitTT full env b with
    | some va, some vb => some (y, va ^^^ vb)
    | _, _ => none
  | .lut w mask a [.net y] =>
    if a.length == w then
      match a.mapM (evalBitTT full env) with
      | some argTTs => some (y, evalLutTT full w mask argTTs)
      | none => none
    else none
  | _ => none

/-- Evaluate a sequence of cells (indexed into `cellsArr`) in bit-parallel truth-table mode! -/
def runWindowCellsTT (full : Nat) (cellsArr : Array Cell) :
    List Nat → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], env => some env
  | idx :: rest, env =>
    match cellsArr[idx]? with
    | none => none
    | some c =>
      match evalCellTT full env c with
      | none => none
      | some (y, v) => runWindowCellsTT full cellsArr rest ((y, v) :: env)

private theorem evalBitTT_sound (n m : Nat) (hm : m < n) (st : Nat → Bool)
    (env : List (Nat × Nat)) (hInv : ∀ p ∈ env, p.2.testBit m = st p.1)
    (b : Bit) (v : Nat) (hv : evalBitTT (2 ^ n - 1) env b = some v) :
    v.testBit m = evalBitAt st b := by
  cases b with
  | zero => simp [evalBitTT] at hv; subst hv; simp [evalBitAt]
  | one => simp [evalBitTT] at hv; subst hv; simp [evalBitAt, testBit_full n m hm]
  | x | z => simp [evalBitTT] at hv
  | net nid =>
    simp only [evalBitTT, Option.map_eq_some_iff] at hv
    rcases hv with ⟨p, hfind, rfl⟩
    have hmem := List.mem_of_find?_eq_some hfind
    have hbeq := List.find?_some hfind
    have hpeq : p.1 = nid := beq_iff_eq.mp hbeq
    rw [← hpeq]; apply hInv p hmem

private theorem evalCellTT_sound (n m : Nat) (hm : m < n) (netEnv : NetEnv) (t : Nat) (c : Cell)
    (hValid : cellValid netEnv c)
    (env : List (Nat × Nat)) (hInv : ∀ p ∈ env, p.2.testBit m = netEnv t p.1)
    (y v : Nat) (hv : evalCellTT (2 ^ n - 1) env c = some (y, v)) :
    v.testBit m = netEnv t y := by
  have hFull : (2 ^ n - 1).testBit m = true := testBit_full n m hm
  cases hsp : c.spec with
  | unary op aS wA wY a yd =>
    simp only [evalCellTT, hsp] at hv
    cases op <;> cases aS <;> rcases wA with _ | _ | _ <;> rcases wY with _ | _ | _ <;> simp at hv
    · cases a with
      | nil => simp at hv
      | cons a0 ar =>
        cases ar with
        | cons _ _ => simp at hv
        | nil =>
          cases yd with
          | nil => simp at hv
          | cons y0 yr =>
            cases y0 with
            | zero | one | x | z => simp at hv
            | net yn =>
              cases yr with
              | cons _ _ => simp at hv
              | nil =>
                simp only [Nat.zero_add] at hv hsp
                cases hva : evalBitTT (2 ^ n - 1) env a0 with
                | none => rw [hva] at hv; simp at hv
                | some va =>
                  rw [hva] at hv; simp only [Option.some.injEq, Prod.mk.injEq] at hv; rcases hv with ⟨rfl, rfl⟩
                  have hinfo : combGateInfo c.spec = some (yn, [a0]) := by simp [hsp, combGateInfo]
                  have hcv := (cellValid_iff_evalCombGate netEnv c yn [a0] hinfo).mp hValid t
                  rw [hcv, hsp]; simp only [evalCombGate]
                  rw [Nat.testBit_xor, hFull, evalBitTT_sound n m hm (netEnv t) env hInv a0 va hva]
                  cases evalBitAt (netEnv t) a0 <;> rfl
    · cases a with
      | nil => simp at hv
      | cons a0 ar =>
        cases ar with
        | cons _ _ => simp at hv
        | nil =>
          cases yd with
          | nil => simp at hv
          | cons y0 yr =>
            cases y0 with
            | zero | one | x | z => simp at hv
            | net yn =>
              cases yr with
              | cons _ _ => simp at hv
              | nil =>
                simp only [Nat.zero_add] at hv hsp
                cases hva : evalBitTT (2 ^ n - 1) env a0 with
                | none => rw [hva] at hv; simp at hv
                | some va =>
                  rw [hva] at hv; simp only [Option.some.injEq, Prod.mk.injEq] at hv; rcases hv with ⟨rfl, rfl⟩
                  have hinfo : combGateInfo c.spec = some (yn, [a0]) := by simp [hsp, combGateInfo]
                  have hcv := (cellValid_iff_evalCombGate netEnv c yn [a0] hinfo).mp hValid t
                  rw [hcv, hsp]; simp only [evalCombGate]
                  apply evalBitTT_sound n m hm (netEnv t) env hInv a0 va hva
  | binary op aS bS wA wB wY a b yd =>
    simp only [evalCellTT, hsp] at hv
    cases op <;> cases aS <;> cases bS <;> rcases wA with _ | _ | _ <;> rcases wB with _ | _ | _ <;> rcases wY with _ | _ | _ <;> simp at hv
    all_goals
      cases a with
      | nil => simp at hv
      | cons a0 ar =>
        cases ar with
        | cons _ _ => simp at hv
        | nil =>
          cases b with
          | nil => simp at hv
          | cons b0 br =>
            cases br with
            | cons _ _ => simp at hv
            | nil =>
              cases yd with
              | nil => simp at hv
              | cons y0 yr =>
                cases y0 with
                | zero | one | x | z => simp at hv
                | net yn =>
                  cases yr with
                  | cons _ _ => simp at hv
                  | nil =>
                    simp only [Nat.zero_add] at hv hsp
                    cases hva : evalBitTT (2 ^ n - 1) env a0 with
                    | none => rw [hva] at hv; simp at hv
                    | some va =>
                      cases hvb : evalBitTT (2 ^ n - 1) env b0 with
                      | none => rw [hva, hvb] at hv; simp at hv
                      | some vb =>
                        rw [hva, hvb] at hv; simp only [Option.some.injEq, Prod.mk.injEq] at hv; rcases hv with ⟨rfl, rfl⟩
                        have hinfo : combGateInfo c.spec = some (yn, [a0, b0]) := by simp [hsp, combGateInfo]
                        have hcv := (cellValid_iff_evalCombGate netEnv c yn [a0, b0] hinfo).mp hValid t
                        rw [hcv, hsp]; simp only [evalCombGate]
                        have ha := evalBitTT_sound n m hm (netEnv t) env hInv a0 va hva
                        have hb := evalBitTT_sound n m hm (netEnv t) env hInv b0 vb hvb
                        simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, ha, hb]
  | lut w mask a yd =>
    cases yd with
    | nil => simp [evalCellTT, hsp] at hv
    | cons y0 yr =>
      cases y0 with
      | zero | one | x | z => simp [evalCellTT, hsp] at hv
      | net yn =>
        cases yr with
        | cons _ _ => simp [evalCellTT, hsp] at hv
        | nil =>
          simp only [evalCellTT, hsp] at hv
          split at hv
          · rename_i hlenB
            have hlen : a.length = w := beq_iff_eq.mp hlenB
            cases hmap : a.mapM (evalBitTT (2 ^ n - 1) env) with
            | none => rw [hmap] at hv; simp at hv
            | some argTTs =>
              rw [hmap] at hv; simp only [Option.some.injEq, Prod.mk.injEq] at hv; rcases hv with ⟨rfl, rfl⟩
              have hinfo : combGateInfo c.spec = some (yn, a) := by simp [hsp, combGateInfo, hlen]
              have hcv := (cellValid_iff_evalCombGate netEnv c yn a hinfo).mp hValid t
              rw [hcv, hsp]; simp only [evalCombGate]
              have hMapLen : argTTs.length = w ∧
                  argTTs.map (fun x => x.testBit m) = a.map (evalBitAt (netEnv t)) := by
                have hAux : ∀ (bs : List Bit) (vs : List Nat),
                    bs.mapM (evalBitTT (2 ^ n - 1) env) = some vs →
                    vs.length = bs.length ∧ vs.map (fun x => x.testBit m) = bs.map (evalBitAt (netEnv t)) := by
                  intro bs
                  induction bs with
                  | nil => intro vs hm0; simp [pure] at hm0; subst hm0; simp
                  | cons b bs ih =>
                    intro vs hm0
                    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at hm0
                    rcases hm0 with ⟨v0, hv0, vs', hvs', hEq⟩
                    simp only [pure, Option.some.injEq] at hEq
                    subst hEq
                    have hRec := ih vs' hvs'
                    refine ⟨by simp [hRec.1], ?_⟩
                    simp only [List.map_cons, hRec.2, evalBitTT_sound n m hm (netEnv t) env hInv b v0 hv0]
                have h := hAux a argTTs hmap
                refine ⟨by rw [h.1, hlen], h.2⟩
              rw [evalLutTT_testBit n w mask argTTs m hMapLen.1 hm, hMapLen.2, listBoolNat_map_eval]
          · simp at hv
  | mux _ _ _ _ _ | pmux _ _ _ _ _ _ | ff _ _ _ | dff _ _ _ _ _ | dffe _ _ _ _ _ _ _
  | sdff _ _ _ _ _ _ _ _ | sdffe _ _ _ _ _ _ _ _ _ _ | sdffce _ _ _ _ _ _ _ _ _ _
  | mem _ _ _ _ _ _ _ | unknown _ =>
    simp only [evalCellTT, hsp] at hv; simp at hv

private theorem runWindowCellsTT_sound (n m : Nat) (hm : m < n) (netEnv : NetEnv) (t : Nat)
    (cellsArr : Array Cell) (hAllValid : ∀ c ∈ cellsArr.toList, cellValid netEnv c)
    (idxs : List Nat) (env0 env1 : List (Nat × Nat))
    (hInv0 : ∀ p ∈ env0, p.2.testBit m = netEnv t p.1)
    (hrun : runWindowCellsTT (2 ^ n - 1) cellsArr idxs env0 = some env1) :
    ∀ p ∈ env1, p.2.testBit m = netEnv t p.1 := by
  induction idxs generalizing env0 with
  | nil =>
    simp only [runWindowCellsTT, Option.some.injEq] at hrun; subst hrun; apply hInv0
  | cons idx rest ih =>
    simp only [runWindowCellsTT] at hrun
    cases hget : cellsArr[idx]? with
    | none => rw [hget] at hrun; simp at hrun
    | some c =>
      rw [hget] at hrun
      dsimp only at hrun
      cases hev : evalCellTT (2 ^ n - 1) env0 c with
      | none => rw [hev] at hrun; simp at hrun
      | some yv =>
        rw [hev] at hrun
        dsimp only at hrun
        have hcMem : c ∈ cellsArr.toList := by
          have hlt : idx < cellsArr.size := by
            by_contra hge
            rw [Array.getElem?_eq_none (by omega)] at hget; simp at hget
          have hEq : cellsArr[idx] = c := by rw [Array.getElem?_eq_getElem hlt] at hget; simpa using hget
          rw [← hEq]; apply Array.getElem_mem_toList hlt
        have hyOk := evalCellTT_sound n m hm netEnv t c (hAllValid c hcMem) env0 hInv0 yv.1 yv.2 hev
        apply ih ((yv.1, yv.2) :: env0) _ hrun
        intro p hp
        simp only [List.mem_cons] at hp
        cases hp with
        | inl heq => subst heq; apply hyOk
        | inr hmem => apply hInv0 p hmem

/-! ## 4. Certificate Representation, O(N) Checker & `≃_sync` Master Theorem -/

/-- One certified local cut-point window equivalence step (`|cutIdxs| + |srcFreeNets| ≤ 10`).
    Each wire pair `(sb, db, inv)` asserts `evalBitAt src sb = xor (evalBitAt dst db) inv`,
    natively certifying complement-aware LUT CSE, inverter absorption, and polarity-flipped cuts.
    Optional `srcFreeNets` seeds extra source-only nets (dropped as functionally vacuous during
    TT-minimized K-cut mapping) as universally quantified Boolean variables in `sEnv0`! -/
structure WindowStep where
  cutIdxs     : List Nat
  srcFreeNets : List Nat := []
  srcCells    : List Nat
  dstCells    : List Nat
  outPairs    : List (Bit × Bit × Bool)
  deriving Repr

/-- Complete combinational refinement certificate between `mSrc` and `mDst`.
    Optional `srcOrder`/`dstOrder` provide topological cell index permutations whenever
    `mSrc.cells` or `mDst.cells` (e.g. from lexicographical JSON key order) is not already topological. -/
structure LutOptCert where
  srcOrder : List Nat := []
  dstOrder : List Nat := []
  steps    : List WindowStep
  outIdxs  : List Nat
  deriving Repr

/-- Mark every index in `order` inside a Boolean array of length `n` and verify all `0..n-1` are hit. -/
def checkAllCovered (n : Nat) (order : List Nat) : Bool :=
  let seen := order.foldl
    (fun (arr : Array Bool) i => if h : i < arr.size then arr.set i true h else arr)
    (Array.replicate n false)
  seen.all id

/-- Reorder `m.cells` according to index list `order` (identity if `order` is empty). -/
def reorderModule (m : YosysModule) (order : List Nat) : YosysModule :=
  if order.isEmpty then m
  else
    let arr := m.cells.toArray
    { m with cells := order.filterMap (fun i => arr[i]?) }

/-- Verify that `m` is a well-formed acyclic combinational DAG under cell permutation `order`. -/
def checkCombDagOrder (m : YosysModule) (order : List Nat) : Bool :=
  if order.isEmpty then checkCombDag m
  else checkAllCovered m.cells.length order && checkCombDag (reorderModule m order)

/-- Seed initial bit-parallel environments from the `k` signed cut pairs `(sb, db, inv)`!
    If `dnid` is already seeded in `dEnv` (e.g., two CSE'd source nets sharing one destination LUT),
    automatically reuses `dEnv`'s existing truth table for `snid` instead of overwriting `dEnv`! -/
def seedCutEnvs (k : Nat) (cutPairs : List (Bit × Bit × Bool)) :
    Option (List (Nat × Nat) × List (Nat × Nat)) :=
  let full := 2 ^ (2 ^ k) - 1
  let rec go : Nat → List (Bit × Bit × Bool) → List (Nat × Nat) → List (Nat × Nat) →
      Option (List (Nat × Nat) × List (Nat × Nat))
    | _, [], sEnv, dEnv => some (sEnv, dEnv)
    | j, (sb, db, inv) :: rest, sEnv, dEnv =>
      match sb, db with
      | .net snid, .net dnid =>
        match dEnv.find? (fun p => p.1 == dnid) with
        | some (_, dvm) =>
          let svm := if inv then full ^^^ dvm else dvm
          go (j + 1) rest ((snid, svm) :: sEnv) dEnv
        | none =>
          let vm := varTTMask k j
          let dvm := if inv then full ^^^ vm else vm
          go (j + 1) rest ((snid, vm) :: sEnv) ((dnid, dvm) :: dEnv)
      | _, _ => none
  go 0 cutPairs [] []

/-- Seed extra source-only vacuous nets into `sEnv0` starting at bit index `j`. -/
def seedSrcFreeNets (k : Nat) : Nat → List Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, [], sEnv => sEnv
  | j, nid :: rest, sEnv => seedSrcFreeNets k (j + 1) rest ((nid, varTTMask k j) :: sEnv)

/-- Check a single `WindowStep` against `pairs` (already-proven signed `(srcBit, dstBit, inv)` pairs). -/
def checkWindowStep (srcArr dstArr : Array Cell) (pairs : Array (Bit × Bit × Bool))
    (step : WindowStep) : Bool :=
  let k := step.cutIdxs.length + step.srcFreeNets.length
  if k > 10 then false
  else
    let full := 2 ^ (2 ^ k) - 1
    let cutPairs := step.cutIdxs.map (fun idx => pairs.getD idx (.zero, .zero, false))
    match seedCutEnvs k cutPairs with
    | none => false
    | some (sEnv0, dEnv0) =>
      let sEnv0' := seedSrcFreeNets k cutPairs.length step.srcFreeNets sEnv0
      match runWindowCellsTT full srcArr step.srcCells sEnv0',
            runWindowCellsTT full dstArr step.dstCells dEnv0 with
      | some sEnv1, some dEnv1 =>
        step.outPairs.all fun (sb, db, inv) =>
          match evalBitTT full sEnv1 sb, evalBitTT full dEnv1 db with
          | some vs, some vd =>
            let vd' := if inv then full ^^^ vd else vd
            (vs &&& full) == (vd' &&& full)
          | _, _ => false
      | _, _ => false

/-- Execute all certificate steps, accumulating proven signed `(srcBit, dstBit, inv)` pairs. -/
def runCertSteps (srcArr dstArr : Array Cell) :
    List WindowStep → Array (Bit × Bit × Bool) → Option (Array (Bit × Bit × Bool))
  | [], pairs => some pairs
  | st :: rest, pairs =>
    if checkWindowStep srcArr dstArr pairs st then
      runCertSteps srcArr dstArr rest (pairs ++ st.outPairs.toArray)
    else none

/-- Extract paired port bits from matching port lists. -/
def pairPortBits : List Port → List Port → List (Bit × Bit)
  | [], [] => []
  | p1 :: ps1, p2 :: ps2 => p1.bits.zip p2.bits ++ pairPortBits ps1 ps2
  | _, _ => []

/-- Top-level decidable certificate checker: verifies DAG totality + interface match +
    matching input port bit IDs + every window equivalence step + exact output-port matching! -/
def checkLutOpt (mSrc mDst : YosysModule) (cert : LutOptCert) : Bool :=
  if !mDst.sameInterface mSrc then false
  else if mDst.inputPorts ≠ mSrc.inputPorts then false
  else if !checkCombDagOrder mSrc cert.srcOrder || !checkCombDagOrder mDst cert.dstOrder then false
  else
    let initPairs : Array (Bit × Bit × Bool) :=
      (#[(.zero, .zero, false), (.one, .one, false), (.zero, .one, true), (.one, .zero, true)]) ++
      ((pairPortBits mSrc.inputPorts mDst.inputPorts).map fun p => (p.1, p.2, false)).toArray
    match runCertSteps mSrc.cells.toArray mDst.cells.toArray cert.steps initPairs with
    | none => false
    | some finalPairs =>
      let expOuts := pairPortBits mSrc.outputPorts mDst.outputPorts
      expOuts.length == cert.outIdxs.length &&
      (expOuts.zip cert.outIdxs).all fun (ep, idx) =>
        finalPairs.getD idx (.zero, .zero, false) == (ep.1, ep.2, false)

private theorem seedSrcFreeNets_sound (k j : Nat) (nets : List Nat) (sAcc : List (Nat × Nat))
    (stSrc : Nat → Bool) (m : Nat) (hm : m < 2 ^ k)
    (hMbits : ∀ i, i < nets.length → m.testBit (j + i) = stSrc (nets.getD i 0))
    (hs : ∀ p ∈ sAcc, p.2.testBit m = stSrc p.1) :
    ∀ p ∈ seedSrcFreeNets k j nets sAcc, p.2.testBit m = stSrc p.1 := by
  induction nets generalizing j sAcc with
  | nil => apply hs
  | cons nid rest ih =>
    simp only [seedSrcFreeNets]
    have h0 := hMbits 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at h0
    apply ih (j + 1) ((nid, varTTMask k j) :: sAcc)
      (fun i hi => by
        have := hMbits (i + 1) (by simp; omega)
        simpa [show j + (i + 1) = (j + 1) + i by omega] using this)
      (fun p hp => by
        simp only [List.mem_cons] at hp
        cases hp with
        | inl heq => subst heq; rw [varTTMask_testBit k j m hm, h0]
        | inr hmem => apply hs p hmem)

private theorem seedCutEnvs_sound (k : Nat) (cutPairs : List (Bit × Bit × Bool))
    (freeNets : List Nat) (sEnv0 dEnv0 : List (Nat × Nat))
    (hlen : cutPairs.length + freeNets.length = k)
    (hseed : seedCutEnvs k cutPairs = some (sEnv0, dEnv0))
    (stSrc stDst : Nat → Bool)
    (hAgree : ∀ p ∈ cutPairs, evalBitAt stSrc p.1 = xor (evalBitAt stDst p.2.1) p.2.2) :
    let m := bitsVal stSrc (cutPairs.map (·.1) ++ freeNets.map .net)
    m < 2 ^ k ∧
    (∀ p ∈ seedSrcFreeNets k cutPairs.length freeNets sEnv0, p.2.testBit m = stSrc p.1) ∧
    (∀ p ∈ dEnv0, p.2.testBit m = stDst p.1) := by
  have hGo : ∀ (j : Nat) (rem : List (Bit × Bit × Bool)) (sAcc dAcc sOut dOut : List (Nat × Nat)),
      seedCutEnvs.go k (2 ^ (2 ^ k) - 1) j rem sAcc dAcc = some (sOut, dOut) →
      j + rem.length ≤ k →
      (∀ p ∈ rem, evalBitAt stSrc p.1 = xor (evalBitAt stDst p.2.1) p.2.2) →
      ∀ (m : Nat), m < 2 ^ k →
        (∀ i, i < rem.length → m.testBit (j + i) = evalBitAt stSrc (rem.getD i (.zero, .zero, false)).1) →
        (∀ p ∈ sAcc, p.2.testBit m = stSrc p.1) →
        (∀ p ∈ dAcc, p.2.testBit m = stDst p.1) →
        (∀ p ∈ sOut, p.2.testBit m = stSrc p.1) ∧ (∀ p ∈ dOut, p.2.testBit m = stDst p.1) := by
    intro j rem
    induction rem generalizing j with
    | nil =>
      intro sAcc dAcc sOut dOut hgo _ _ m _ _ hs hd
      simp only [seedCutEnvs.go, Option.some.injEq, Prod.mk.injEq] at hgo
      rcases hgo with ⟨rfl, rfl⟩
      refine ⟨hs, hd⟩
    | cons pr rest ih =>
      intro sAcc dAcc sOut dOut hgo hle hAg m hm hMbits hs hd
      rcases pr with ⟨sb, db, inv⟩
      cases sb with
      | zero | one | x | z => simp [seedCutEnvs.go] at hgo
      | net snid =>
        cases db with
        | zero | one | x | z => simp [seedCutEnvs.go] at hgo
        | net dnid =>
          simp only [seedCutEnvs.go] at hgo
          have h0 := hMbits 0 (by simp)
          simp only [Nat.add_zero, List.getD_cons_zero] at h0
          have hAg0 := hAg (.net snid, .net dnid, inv) (by simp)
          simp only [evalBitAt] at h0 hAg0
          cases hfind : dAcc.find? (fun p => p.1 == dnid) with
          | some pd =>
            rcases pd with ⟨dk, dvm⟩
            rw [hfind] at hgo
            have hmem := List.mem_of_find?_eq_some hfind
            have hbeq := List.find?_some hfind
            have hdk : dk = dnid := beq_iff_eq.mp hbeq
            have hdvm : dvm.testBit m = stDst dnid := by
              have := hd (dk, dvm) hmem; simpa [hdk] using this
            apply ih (j + 1)
              ((snid, if inv then (2 ^ (2 ^ k) - 1) ^^^ dvm else dvm) :: sAcc)
              dAcc sOut dOut hgo
              (by simp at hle; omega)
              (fun p hp => hAg p (by simp [hp])) m hm
              (fun i hi => by
                have := hMbits (i + 1) (by simp; omega)
                simpa [show j + (i + 1) = (j + 1) + i by omega] using this)
              (fun p hp => by
                simp only [List.mem_cons] at hp
                cases hp with
                | inl heq =>
                  subst heq
                  cases inv with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, hdvm, hAg0, Bool.xor_false]
                  | true =>
                    simp only [↓reduceIte, Nat.testBit_xor, testBit_full (2 ^ k) m hm, hdvm, hAg0]
                    cases stDst dnid <;> rfl
                | inr hmem => apply hs p hmem)
              hd
          | none =>
            rw [hfind] at hgo
            apply ih (j + 1) ((snid, varTTMask k j) :: sAcc)
              ((dnid, if inv then (2 ^ (2 ^ k) - 1) ^^^ varTTMask k j else varTTMask k j) :: dAcc)
              sOut dOut hgo
              (by simp at hle; omega)
              (fun p hp => hAg p (by simp [hp])) m hm
              (fun i hi => by
                have := hMbits (i + 1) (by simp; omega)
                simpa [show j + (i + 1) = (j + 1) + i by omega] using this)
              (fun p hp => by
                simp only [List.mem_cons] at hp
                cases hp with
                | inl heq => subst heq; rw [varTTMask_testBit k j m hm, h0]
                | inr hmem => apply hs p hmem)
              (fun p hp => by
                simp only [List.mem_cons] at hp
                cases hp with
                | inl heq =>
                  subst heq
                  cases inv with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, varTTMask_testBit k j m hm, h0, hAg0, Bool.xor_false]
                  | true =>
                    simp only [↓reduceIte, Nat.testBit_xor, testBit_full (2 ^ k) m hm,
                      varTTMask_testBit k j m hm, h0, hAg0]
                    cases stDst dnid <;> rfl
                | inr hmem => apply hd p hmem)
  set allBits := cutPairs.map (·.1) ++ freeNets.map .net
  set m := bitsVal stSrc allBits
  have hAllLen : allBits.length = k := by simp [allBits, hlen]
  have hm : m < 2 ^ k := by
    have hlt := bitsVal_lt stSrc allBits
    simpa [hAllLen] using hlt
  have hRes := hGo 0 cutPairs [] [] sEnv0 dEnv0 hseed (by omega) hAgree m hm
    (fun i hi => by
      have hiAll : i < allBits.length := by simp [allBits]; omega
      simp only [Nat.zero_add, m, bitsVal_testBit, hiAll, ↓reduceDIte]
      have hLeft : i < (cutPairs.map (·.1)).length := by simpa using hi
      simp only [allBits, List.getElem_append_left hLeft, List.getElem_map]
      simp [List.getD, List.getElem?_eq_getElem hi])
    (fun _ hp => by simp at hp) (fun _ hp => by simp at hp)
  have hFree : ∀ p ∈ seedSrcFreeNets k cutPairs.length freeNets sEnv0, p.2.testBit m = stSrc p.1 := by
    apply seedSrcFreeNets_sound k cutPairs.length freeNets sEnv0 stSrc m hm _ hRes.1
    intro i hi
    have hiAll : cutPairs.length + i < allBits.length := by simp [allBits]; omega
    simp only [m, bitsVal_testBit, hiAll, ↓reduceDIte]
    have hNotLeft : ¬ (cutPairs.length + i < (cutPairs.map (·.1)).length) := by simp
    simp only [allBits, List.getElem_append_right (Nat.le_of_not_lt hNotLeft), List.length_map,
      Nat.add_sub_cancel_left, List.getElem_map, evalBitAt]
    simp [List.getD, List.getElem?_eq_getElem hi]
  refine ⟨hm, hFree, hRes.2⟩

private theorem array_getD_mem_or_default {α : Type _} (arr : Array α) (i : Nat) (d : α) :
    arr.getD i d ∈ arr.toList ∨ arr.getD i d = d := by
  simp only [Array.getD]
  split
  · rename_i hlt; left; apply Array.getElem_mem_toList hlt
  · right; rfl

private theorem checkWindowStep_sound (srcArr dstArr : Array Cell)
    (envSrc envDst : NetEnv)
    (hSrcV : ∀ c ∈ srcArr.toList, cellValid envSrc c)
    (hDstV : ∀ c ∈ dstArr.toList, cellValid envDst c)
    (pairs : Array (Bit × Bit × Bool)) (step : WindowStep)
    (hPairs : ∀ p ∈ pairs.toList, ∀ t, evalBitAt (envSrc t) p.1 = xor (evalBitAt (envDst t) p.2.1) p.2.2)
    (hchk : checkWindowStep srcArr dstArr pairs step = true) :
    ∀ p ∈ step.outPairs, ∀ t, evalBitAt (envSrc t) p.1 = xor (evalBitAt (envDst t) p.2.1) p.2.2 := by
  simp only [checkWindowStep] at hchk
  split at hchk
  · simp at hchk
  · rename_i hnotGt
    set k := step.cutIdxs.length + step.srcFreeNets.length
    set full := 2 ^ (2 ^ k) - 1
    set cutPairs := step.cutIdxs.map (fun idx => pairs.getD idx (.zero, .zero, false))
    cases hseed : seedCutEnvs k cutPairs with
    | none => rw [hseed] at hchk; simp at hchk
    | some envs0 =>
      rcases envs0 with ⟨sEnv0, dEnv0⟩
      rw [hseed] at hchk
      dsimp only at hchk
      set sEnv0' := seedSrcFreeNets k cutPairs.length step.srcFreeNets sEnv0
      cases hrunS : runWindowCellsTT full srcArr step.srcCells sEnv0' with
      | none => rw [hrunS] at hchk; simp at hchk
      | some sEnv1 =>
        rw [hrunS] at hchk
        cases hrunD : runWindowCellsTT full dstArr step.dstCells dEnv0 with
        | none => rw [hrunD] at hchk; simp at hchk
        | some dEnv1 =>
          rw [hrunD] at hchk
          rw [List.all_eq_true] at hchk
          intro p hp t
          rcases p with ⟨sb, db, inv⟩
          have hCutAgree : ∀ q ∈ cutPairs, evalBitAt (envSrc t) q.1 = xor (evalBitAt (envDst t) q.2.1) q.2.2 := by
            intro q hq
            simp only [cutPairs, List.mem_map] at hq
            rcases hq with ⟨idx, _, rfl⟩
            cases array_getD_mem_or_default pairs idx (.zero, .zero, false) with
            | inl hmem => apply hPairs _ hmem t
            | inr hdef => rw [hdef]; rfl
          have hSeed := seedCutEnvs_sound k cutPairs step.srcFreeNets sEnv0 dEnv0 (by simp [cutPairs, k]) hseed
            (envSrc t) (envDst t) hCutAgree
          set m := bitsVal (envSrc t) (cutPairs.map (·.1) ++ step.srcFreeNets.map .net)
          have hm : m < 2 ^ k := hSeed.1
          have hS1 := runWindowCellsTT_sound (2 ^ k) m hm envSrc t srcArr hSrcV step.srcCells sEnv0' sEnv1 hSeed.2.1 hrunS
          have hD1 := runWindowCellsTT_sound (2 ^ k) m hm envDst t dstArr hDstV step.dstCells dEnv0 dEnv1 hSeed.2.2 hrunD
          have hpChk := hchk (sb, db, inv) hp
          cases hevS : evalBitTT full sEnv1 sb with
          | none => rw [hevS] at hpChk; simp at hpChk
          | some vs =>
            rw [hevS] at hpChk
            cases hevD : evalBitTT full dEnv1 db with
            | none => rw [hevD] at hpChk; simp at hpChk
            | some vd =>
              rw [hevD] at hpChk
              have hEqMask : (vs &&& full) = ((if inv then full ^^^ vd else vd) &&& full) := beq_iff_eq.mp hpChk
              have htb := congrArg (fun x => x.testBit m) hEqMask
              have hvs := evalBitTT_sound (2 ^ k) m hm (envSrc t) sEnv1 hS1 sb vs hevS
              have hvd := evalBitTT_sound (2 ^ k) m hm (envDst t) dEnv1 hD1 db vd hevD
              cases inv with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, full, Nat.testBit_and,
                  testBit_full (2 ^ k) m hm, Bool.and_true] at htb
                rw [← hvs, ← hvd, htb]; simp
              | true =>
                simp only [↓reduceIte, full, Nat.testBit_and, Nat.testBit_xor,
                  testBit_full (2 ^ k) m hm, Bool.and_true] at htb
                rw [← hvs, ← hvd, htb]
                cases vd.testBit m <;> rfl

private theorem runCertSteps_sound (srcArr dstArr : Array Cell)
    (envSrc envDst : NetEnv)
    (hSrcV : ∀ c ∈ srcArr.toList, cellValid envSrc c)
    (hDstV : ∀ c ∈ dstArr.toList, cellValid envDst c)
    (steps : List WindowStep) (pairs0 pairs1 : Array (Bit × Bit × Bool))
    (hPairs0 : ∀ p ∈ pairs0.toList, ∀ t, evalBitAt (envSrc t) p.1 = xor (evalBitAt (envDst t) p.2.1) p.2.2)
    (hrun : runCertSteps srcArr dstArr steps pairs0 = some pairs1) :
    ∀ p ∈ pairs1.toList, ∀ t, evalBitAt (envSrc t) p.1 = xor (evalBitAt (envDst t) p.2.1) p.2.2 := by
  induction steps generalizing pairs0 with
  | nil =>
    simp only [runCertSteps, Option.some.injEq] at hrun; subst hrun; apply hPairs0
  | cons st rest ih =>
    simp only [runCertSteps] at hrun
    cases hst : checkWindowStep srcArr dstArr pairs0 st with
    | false => rw [hst] at hrun; simp at hrun
    | true =>
      rw [hst] at hrun
      simp only [↓reduceIte] at hrun
      have hNew := checkWindowStep_sound srcArr dstArr envSrc envDst hSrcV hDstV pairs0 st hPairs0 hst
      apply ih (pairs0 ++ st.outPairs.toArray) _ hrun
      intro p hp t
      rw [Array.toList_append, List.mem_append] at hp
      cases hp with
      | inl h1 => apply hPairs0 p h1 t
      | inr h2 =>
        simp only [List.toList_toArray] at h2
        apply hNew p h2 t

private theorem evalBit_eq_of_evalBitAt (env₁ env₂ : NetEnv) (t : Nat) (b₁ b₂ : Bit)
    (h : evalBitAt (env₁ t) b₁ = evalBitAt (env₂ t) b₂) :
    evalBit env₁ t b₁ = evalBit env₂ t b₂ := by
  cases b₁ <;> cases b₂ <;> simpa [evalBit, evalBitAt] using h

private theorem evalBitsW_eq_of_zip (env₁ env₂ : NetEnv) (t : Nat) (bs₁ bs₂ : List Bit)
    (hlen : bs₁.length = bs₂.length)
    (hzip : ∀ p ∈ bs₁.zip bs₂, evalBitAt (env₁ t) p.1 = evalBitAt (env₂ t) p.2) :
    evalBitsW env₁ t bs₁.length bs₁ = evalBitsW env₂ t bs₁.length bs₂ := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      evalBitsW_getLsbD, evalBitsW_getLsbD]
  have hi2 : i < bs₂.length := by omega
  simp only [hi, hi2, decide_true, Bool.true_and, ↓reduceDIte]
  have hmem : (bs₁[i], bs₂[i]) ∈ bs₁.zip bs₂ := by
    have h1 : i < (bs₁.zip bs₂).length := by simp [hlen]; omega
    have h2 : (bs₁.zip bs₂)[i] = (bs₁[i], bs₂[i]) := List.getElem_zip
    rw [← h2]; apply List.getElem_mem h1
  apply evalBit_eq_of_evalBitAt env₁ env₂ t bs₁[i] bs₂[i] (hzip _ hmem)

theorem forall2_outputs_of_pairPortBits (ps₁ ps₂ : List Port) (env₁ env₂ : NetEnv)
    (hSame : List.Forall₂ (fun p₁ p₂ => p₁.name = p₂.name ∧ p₁.bits.length = p₂.bits.length) ps₁ ps₂)
    (hAll : ∀ p ∈ pairPortBits ps₁ ps₂, ∀ t, evalBitAt (env₁ t) p.1 = evalBitAt (env₂ t) p.2) :
    List.Forall₂ (fun p₁ p₂ => ∀ t, evalBitsW env₁ t p₁.bits.length p₁.bits =
                                    evalBitsW env₂ t p₁.bits.length p₂.bits) ps₁ ps₂ := by
  induction hSame with
  | nil => constructor
  | cons hhd htl ih =>
    rename_i p₁ p₂ ps₁' ps₂'
    constructor
    · intro t
      apply evalBitsW_eq_of_zip env₁ env₂ t p₁.bits p₂.bits hhd.2
      intro q hq
      apply hAll q (by simp [pairPortBits, hq]) t
    · apply ih
      intro q hq t
      apply hAll q (by simp [pairPortBits, hq]) t

theorem pairPortBits_self_mem {ps : List Port} {q : Bit × Bit}
    (hq : q ∈ pairPortBits ps ps) :
    q.1 = q.2 ∧ ∃ p ∈ ps, q.1 ∈ p.bits := by
  induction ps with
  | nil => simp [pairPortBits] at hq
  | cons p ps ih =>
    simp only [pairPortBits, List.mem_append] at hq
    cases hq with
    | inl hzip =>
      have hZipSelf : ∀ (bs : List Bit) (x : Bit × Bit), x ∈ bs.zip bs → x.1 = x.2 ∧ x.1 ∈ bs := by
        intro bs
        induction bs with
        | nil => intro x hx; simp at hx
        | cons b bs ihb =>
          intro x hx
          simp only [List.zip_cons_cons, List.mem_cons] at hx
          cases hx with
          | inl heq => subst heq; refine ⟨rfl, by simp⟩
          | inr htl =>
            rcases ihb x htl with ⟨h1, h2⟩
            refine ⟨h1, by simp [h2]⟩
      rcases hZipSelf p.bits q hzip with ⟨heq, hmem⟩
      refine ⟨heq, p, by simp, hmem⟩
    | inr htl =>
      rcases ih htl with ⟨heq, p', hp', hmem⟩
      refine ⟨heq, p', by simp [hp'], hmem⟩

private theorem evalCombDag_valid_bits (m : YosysModule) (hchk : checkCombDag m = true)
    (baseEnv : NetEnv) :
    let env : NetEnv := fun t => evalCombCells (baseEnv t) m.cells
    m.valid env ∧
    ∀ p ∈ m.inputPorts, ∀ b ∈ p.bits, ∀ t, evalBitAt (env t) b = evalBitAt (baseEnv t) b := by
  have hMain := evalCombDag_valid m hchk baseEnv
  refine ⟨hMain.1, ?_⟩
  simp only [checkCombDag] at hchk
  cases hin : m.inits.isEmpty
  · simp [hin] at hchk
  · simp only [hin, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    cases hinit : initInputDefined m with
    | none => rw [hinit] at hchk; simp at hchk
    | some def0 =>
      rw [hinit] at hchk
      have hDefIn := initInputDefined_spec m def0 hinit
      intro p hp b hb t
      have hbd := hDefIn p hp b hb
      cases b with
      | zero | one => rfl
      | x | z => contradiction
      | net nid =>
        simp only [evalBitAt]
        apply evalCombCells_preserves_defined def0 m.cells hchk (baseEnv t) nid hbd

theorem sameInterface_symm {m₁ m₂ : YosysModule} (h : m₁.sameInterface m₂ = true) :
    m₂.sameInterface m₁ = true := by
  simp only [YosysModule.sameInterface, Bool.and_eq_true, beq_iff_eq] at h ⊢
  refine ⟨h.1.symm, h.2.symm⟩

theorem sameInterface_forall2_ports (ps₁ ps₂ : List Port)
    (h : (ps₁.map fun p => (p.name, p.bits.length)) = (ps₂.map fun p => (p.name, p.bits.length))) :
    List.Forall₂ (fun p₁ p₂ => p₁.name = p₂.name ∧ p₁.bits.length = p₂.bits.length) ps₁ ps₂ := by
  induction ps₁ generalizing ps₂ with
  | nil =>
    cases ps₂ with
    | nil => constructor
    | cons _ _ => simp at h
  | cons p₁ ps₁ ih =>
    cases ps₂ with
    | nil => simp at h
    | cons p₂ ps₂ =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      constructor
      · refine ⟨h.1.1, h.1.2⟩
      · apply ih ps₂ h.2

private theorem foldl_mark_size (order : List Nat) (arr : Array Bool) :
    (order.foldl
      (fun (a : Array Bool) i => if h : i < a.size then a.set i true h else a) arr).size = arr.size := by
  induction order generalizing arr with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.foldl_cons]
    split
    · rename_i hx
      rw [ih (arr.set x true hx), Array.size_set hx]
    · apply ih arr

private theorem foldl_mark_spec (order : List Nat) (arr : Array Bool) (j : Nat) (hj : j < arr.size) :
    (order.foldl
      (fun (a : Array Bool) i => if h : i < a.size then a.set i true h else a) arr)[j]'(by
        rw [foldl_mark_size]; apply hj) = true →
    arr[j] = true ∨ j ∈ order := by
  induction order generalizing arr with
  | nil => intro h; left; apply h
  | cons x xs ih =>
    intro htrue
    simp only [List.foldl_cons] at htrue
    split at htrue
    · rename_i hx
      have hj' : j < (arr.set x true hx).size := by rw [Array.size_set hx]; apply hj
      cases ih (arr.set x true hx) hj' htrue with
      | inr hmem => right; simp [hmem]
      | inl hset =>
        by_cases hxj : x = j
        · right; simp [hxj]
        · left
          rw [Array.getElem_set_ne (pj := hj) (h := hxj)] at hset
          apply hset
    · cases ih arr hj htrue with
      | inl h0 => left; apply h0
      | inr hmem => right; simp [hmem]

private theorem checkAllCovered_mem (n : Nat) (order : List Nat)
    (hcov : checkAllCovered n order = true) (j : Nat) (hj : j < n) :
    j ∈ order := by
  simp only [checkAllCovered] at hcov
  set res := order.foldl
    (fun (a : Array Bool) i => if h : i < a.size then a.set i true h else a)
    (Array.replicate n false)
  have hsz : res.size = n := by rw [foldl_mark_size, Array.size_replicate]
  have hAll : ∀ (i : Nat) (hi : i < res.size), res[i] = true := by
    rw [Array.all_eq_true] at hcov
    intro i hi
    simpa using hcov i hi
  have hjRes : j < res.size := by omega
  have hjInit : j < (Array.replicate n false).size := by simpa [Array.size_replicate] using hj
  have htrue : res[j] = true := hAll j hjRes
  cases foldl_mark_spec order (Array.replicate n false) j hjInit htrue with
  | inl hfalse => simp [Array.getElem_replicate] at hfalse
  | inr hmem => apply hmem

theorem evalCombDagOrder_valid_bits (m : YosysModule) (order : List Nat)
    (hchk : checkCombDagOrder m order = true) (baseEnv : NetEnv) :
    ∃ env : NetEnv,
      m.valid env ∧
      ∀ p ∈ m.inputPorts, ∀ b ∈ p.bits, ∀ t, evalBitAt (env t) b = evalBitAt (baseEnv t) b := by
  simp only [checkCombDagOrder] at hchk
  split at hchk
  · refine ⟨fun t => evalCombCells (baseEnv t) m.cells, evalCombDag_valid_bits m hchk baseEnv⟩
  · rename_i hne
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hcov, hdag⟩
    set env : NetEnv := fun t => evalCombCells (baseEnv t) (reorderModule m order).cells
    have hm' := evalCombDag_valid_bits (reorderModule m order) hdag baseEnv
    have hports : (reorderModule m order).ports = m.ports := by simp [reorderModule, hne]
    have hinits : (reorderModule m order).inits = m.inits := by simp [reorderModule, hne]
    have hcells : (reorderModule m order).cells = order.filterMap (fun i => m.cells.toArray[i]?) := by
      simp [reorderModule, hne]
    refine ⟨env, ?_, ?_⟩
    · refine ⟨by simpa [hinits] using hm'.1.1, ?_⟩
      intro c hc
      rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
      have hiMem : i ∈ order := checkAllCovered_mem m.cells.length order hcov i hi
      apply hm'.1.2
      rw [hcells, List.mem_filterMap]
      refine ⟨i, hiMem, ?_⟩
      have hiArr : i < m.cells.toArray.size := by simpa using hi
      simp [Array.getElem?_eq_getElem hiArr]
    · have hinEq : (reorderModule m order).inputPorts = m.inputPorts := by
        simp [YosysModule.inputPorts, hports]
      intro p hp
      rw [← hinEq] at hp
      apply hm'.2 p hp

private theorem checkLutOpt_outputs_agree (mSrc mDst : YosysModule) (cert : LutOptCert)
    (hchk : checkLutOpt mSrc mDst cert = true)
    (envSrc envDst : NetEnv)
    (hSrcV : mSrc.valid envSrc) (hDstV : mDst.valid envDst)
    (hInAgree : ∀ p ∈ mSrc.inputPorts, ∀ b ∈ p.bits, ∀ t, evalBitAt (envSrc t) b = evalBitAt (envDst t) b) :
    ∀ q ∈ pairPortBits mSrc.outputPorts mDst.outputPorts, ∀ t,
      evalBitAt (envSrc t) q.1 = evalBitAt (envDst t) q.2 := by
  simp only [checkLutOpt] at hchk
  cases hIface : mDst.sameInterface mSrc with
  | false => rw [hIface] at hchk; simp at hchk
  | true =>
    rw [hIface] at hchk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hInEq : mDst.inputPorts = mSrc.inputPorts
    · simp only [hInEq, ne_eq, not_true_eq_false, ↓reduceIte] at hchk
      have hInputsSame : mDst.inputPorts = mSrc.inputPorts := hInEq
      cases hDagS : checkCombDagOrder mSrc cert.srcOrder with
      | false => rw [hDagS] at hchk; simp at hchk
      | true =>
        cases hDagD : checkCombDagOrder mDst cert.dstOrder with
        | false => rw [hDagS, hDagD] at hchk; simp at hchk
        | true =>
          rw [hDagS, hDagD] at hchk
          simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hchk
          set initPairs : Array (Bit × Bit × Bool) :=
            (#[(.zero, .zero, false), (.one, .one, false), (.zero, .one, true), (.one, .zero, true)]) ++
            ((pairPortBits mSrc.inputPorts mSrc.inputPorts).map fun p => (p.1, p.2, false)).toArray
          cases hRun : runCertSteps mSrc.cells.toArray mDst.cells.toArray cert.steps initPairs with
          | none => rw [hRun] at hchk; simp at hchk
          | some finalPairs =>
            rw [hRun] at hchk
            dsimp only at hchk
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
            have hInitAgree : ∀ p ∈ initPairs.toList, ∀ t,
                evalBitAt (envSrc t) p.1 = xor (evalBitAt (envDst t) p.2.1) p.2.2 := by
              intro p hp t
              simp only [initPairs, Array.toList_append, List.toList_toArray, List.mem_append] at hp
              cases hp with
              | inl hconst =>
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hconst
                rcases hconst with rfl | rfl | rfl | rfl <;> rfl
              | inr hin =>
                simp only [List.mem_map] at hin
                rcases hin with ⟨q, hq, rfl⟩
                rcases pairPortBits_self_mem hq with ⟨heq, port, hport, hb⟩
                simp only [Bool.xor_false]
                rw [← heq]
                apply hInAgree port hport q.1 hb t
            have hFinalAgree := runCertSteps_sound mSrc.cells.toArray mDst.cells.toArray envSrc envDst
              (fun c hc => hSrcV.2 c (by simpa using hc))
              (fun c hc => hDstV.2 c (by simpa using hc))
              cert.steps initPairs finalPairs hInitAgree hRun
            intro q hq t
            rcases List.getElem_of_mem hq with ⟨i, hi, rfl⟩
            have hi2 : i < cert.outIdxs.length := by rw [← hchk.1]; apply hi
            have hmemZip : ((pairPortBits mSrc.outputPorts mDst.outputPorts)[i], cert.outIdxs[i]) ∈
                (pairPortBits mSrc.outputPorts mDst.outputPorts).zip cert.outIdxs := by
              have hlenZ : i < ((pairPortBits mSrc.outputPorts mDst.outputPorts).zip cert.outIdxs).length := by
                simp only [List.length_zip]; omega
              have hEqZ : ((pairPortBits mSrc.outputPorts mDst.outputPorts).zip cert.outIdxs)[i] =
                  ((pairPortBits mSrc.outputPorts mDst.outputPorts)[i], cert.outIdxs[i]) := List.getElem_zip
              rw [← hEqZ]; apply List.getElem_mem hlenZ
            have hMatch := hchk.2 _ hmemZip
            dsimp only at hMatch
            cases array_getD_mem_or_default finalPairs cert.outIdxs[i] (.zero, .zero, false) with
            | inl hmem =>
              have hAg := hFinalAgree _ hmem t
              rw [hMatch] at hAg
              simpa [Bool.xor_false] using hAg
            | inr hdef =>
              have hEqZ : ((pairPortBits mSrc.outputPorts mDst.outputPorts)[i].1,
                           (pairPortBits mSrc.outputPorts mDst.outputPorts)[i].2, false) = (.zero, .zero, false) := by
                rw [← hMatch, hdef]
              simp only [Prod.mk.injEq] at hEqZ
              rw [hEqZ.1, hEqZ.2.1]; rfl
    · simp only [hInEq, ne_eq, not_false_eq_true, ↓reduceIte] at hchk; simp at hchk

/-- **Master Theorem (`checkLutOpt_syncEquiv`)**:
    Any two combinational RTLIL modules `mSrc` and `mDst` certified by `checkLutOpt mSrc mDst cert = true`
    are unconditionally Graphiti synchronously equivalent: `mDst.toStreamModule ≃_sync mSrc.toStreamModule`! -/
theorem checkLutOpt_syncEquiv (mSrc mDst : YosysModule) (cert : LutOptCert)
    (hchk : checkLutOpt mSrc mDst cert = true) :
    mDst.toStreamModule ≃_sync mSrc.toStreamModule := by
  have hMeta : mDst.sameInterface mSrc = true ∧ mDst.inputPorts = mSrc.inputPorts ∧
      checkCombDagOrder mSrc cert.srcOrder = true ∧ checkCombDagOrder mDst cert.dstOrder = true := by
    have h := hchk
    simp only [checkLutOpt] at h
    cases hI : mDst.sameInterface mSrc with
    | false => rw [hI] at h; simp at h
    | true =>
      rw [hI] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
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
    have hOutAgree := checkLutOpt_outputs_agree mSrc mDst cert hchk envSrc envDst hSrcV hvDst hInSrc
    refine ⟨envSrc, hSrcV, ?_, ?_⟩
    · apply forall2_outputs_of_pairPortBits mDst.inputPorts mSrc.inputPorts envDst envSrc hF2InDS
      intro q hq t
      rw [hInEq] at hq
      rcases pairPortBits_self_mem hq with ⟨heq, p, hp, hb⟩
      rw [← heq]
      apply (hInSrc p hp q.1 hb t).symm
    · have hOutSym : ∀ q ∈ pairPortBits mDst.outputPorts mSrc.outputPorts, ∀ t,
          evalBitAt (envDst t) q.1 = evalBitAt (envSrc t) q.2 := by
        have hSwap : ∀ (ps₁ ps₂ : List Port) (q : Bit × Bit),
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
        intro q hq t
        apply (hOutAgree (q.2, q.1) (hSwap mDst.outputPorts mSrc.outputPorts q hq) t).symm
      apply forall2_outputs_of_pairPortBits mDst.outputPorts mSrc.outputPorts envDst envSrc hF2OutDS hOutSym
  · -- Direction 2: `mSrc ⊑_sync mDst`
    apply toStreamModule_syncRefines mSrc mDst hIfaceSym
    intro envSrc hvSrc
    rcases evalCombDagOrder_valid_bits mDst cert.dstOrder hDagDst envSrc with ⟨envDst, hDstV, hInDst⟩
    have hInAgree : ∀ p ∈ mSrc.inputPorts, ∀ b ∈ p.bits, ∀ t,
        evalBitAt (envSrc t) b = evalBitAt (envDst t) b := by
      intro p hp b hb t
      rw [← hInEq] at hp
      apply (hInDst p hp b hb t).symm
    have hOutAgree := checkLutOpt_outputs_agree mSrc mDst cert hchk envSrc envDst hvSrc hDstV hInAgree
    refine ⟨envDst, hDstV, ?_, ?_⟩
    · apply forall2_outputs_of_pairPortBits mSrc.inputPorts mDst.inputPorts envSrc envDst hF2InSD
      intro q hq t
      rw [hInEq] at hq
      rcases pairPortBits_self_mem hq with ⟨heq, p, hp, hb⟩
      rw [← heq]
      apply hInAgree p hp q.1 hb t
    · apply forall2_outputs_of_pairPortBits mSrc.outputPorts mDst.outputPorts envSrc envDst hF2OutSD hOutAgree

#print axioms checkLutOpt_syncEquiv

end Graphiti.RTLIL.VerifiedLutOpt
