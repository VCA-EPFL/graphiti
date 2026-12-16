/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt

/-!
# Verified Native `$lut` Size & Depth Optimization on EPFL Benchmark `ctrl`

- **Benchmark:** EPFL Random/Control `ctrl` (`7` inputs, `26` outputs = `25` non-constant +
  constant `sign = 1`; `409` RTLIL cells).
- **2026 EPFL World Records:** Size `25/2`, Depth `25/2` (information-theoretic optimum: `25`
  non-constant outputs, `3` of which have full `7`-input support requiring depth `≥ 2`).
- **Verified Native `$lut` Optimization (`optimizeEpflCtrlLut`):**
  Emits **25 native `$lut` cells (`WIDTH ≤ 6`), depth 2**:
  - `22` level-1 `$lut` cells directly realizing all `22` outputs with support `≤ 6` inputs.
  - `3` level-2 `$lut` cells realizing the `3` `7`-input outputs via cross-output decomposition:
    - `invA` on `(Cin, opcode[2], alu_op[1])` (`3`-LUT)
    - `invB` on `(Cin, opcode[2], alu_op[1])` (`3`-LUT)
    - `alu_op[0]` on `(opcode[0], opcode[2], opcode[4], op_ext[0], sel_reg_dst[0], alu_op[1])` (`6`-LUT)
- **Reusable Verification Kit (`combDag_syncEquiv_bitParallelLut`):**
  Extends bit-parallel `Nat` word-level combinational DAG simulation to natively support
  `$lut` cells alongside `$not`/`$and`/`$or`/`$xor`, proving unconditional `≃_sync` over
  all `2^N` input vectors in a single kernel pass.
- **Formal Proof:** Unconditional `epfl_ctrl_base.toStreamModule ≃_sync epfl_ctrl_size_opt.toStreamModule`
  and `epfl_ctrl_base.toStreamModule ≃_sync epfl_ctrl_depth_opt.toStreamModule` directly against
  `ctrl_base.json`, with strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflCtrlSizeDepthOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt

/-! ## 1. Reusable Bit-Parallel `Nat` Word-Level `$lut` + Gate DAG Equivalence Prover -/

def inWord : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i =>
    if i == n then (2 ^ (2 ^ n) - 1) <<< (2 ^ n)
    else
      let w := inWord n i
      w ||| (w <<< (2 ^ n))

private theorem inWord_lt (n i : Nat) : inWord n i < 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp [inWord]
  | succ n ih =>
    simp only [inWord]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by grind
    rw [hpow]
    split
    · rw [Nat.pow_add]
      simp only [Nat.shiftLeft_eq]
      have h1 : 2 ^ 2 ^ n - 1 < 2 ^ 2 ^ n := Nat.sub_lt (Nat.two_pow_pos _) (by omega)
      apply Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
    · apply Nat.or_lt_two_pow
      · rw [Nat.pow_add]
        calc inWord n i < 2 ^ 2 ^ n := ih
          _ ≤ 2 ^ 2 ^ n * 2 ^ 2 ^ n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      · rw [Nat.pow_add]
        simp only [Nat.shiftLeft_eq]
        apply Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private theorem testBit_sub_two_pow {k n i : Nat} (hi : i < n) (hk : 2 ^ n ≤ k) :
    (k - 2 ^ n).testBit i = k.testBit i := by
  have h1 : k = (k - 2 ^ n) + 2 ^ n := by omega
  have h2 : 2 ^ n = 2 ^ (n - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
  have heven : 2 ∣ 2 ^ (n - i) := by
    have hpos : n - i = (n - i - 1) + 1 := by omega
    rw [hpos, Nat.pow_succ]; omega
  obtain ⟨m, hm⟩ := heven
  have hd : k / 2 ^ i = (k - 2 ^ n) / 2 ^ i + 2 * m := by
    rw [← hm]; conv_lhs => rw [h1, h2]
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), ← h2]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hd, Nat.one_and_eq_mod_two, Nat.add_mul_mod_self_left]

private theorem inWord_testBit (n i k : Nat) (hk : k < 2 ^ n) :
    (inWord n i).testBit k = k.testBit i := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp [inWord]
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by grind
    simp only [inWord]
    split
    · next heq =>
      simp only [beq_iff_eq] at heq
      rw [heq, Nat.testBit_shiftLeft]
      by_cases hlt : k < 2 ^ n
      · have hge : ¬(2 ^ n ≤ k) := by omega
        have hk0 : k.testBit n = false := Nat.testBit_lt_two_pow hlt
        simp [hge, hk0]
      · have hge : 2 ^ n ≤ k := by omega
        have hsub : k - 2 ^ n < 2 ^ n := by omega
        have htb : (2 ^ 2 ^ n - 1).testBit (k - 2 ^ n) = true := by
          rw [Nat.testBit_two_pow_sub_one]; simp [hsub]
        have hkn : k.testBit n = true := by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
          have hd : k / 2 ^ n = 1 := by
            apply Nat.div_eq_of_lt_le <;> omega
          simp [hd]
        simp [hge, htb, hkn]
    · next hne =>
      simp only [beq_iff_eq] at hne
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hlt : k < 2 ^ n
      · have hge : ¬(2 ^ n ≤ k) := by omega
        simp [hge, ih k hlt]
      · have hge : 2 ^ n ≤ k := by omega
        have hsub : k - 2 ^ n < 2 ^ n := by omega
        have hzero : (inWord n i).testBit k = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (inWord_lt n i) (Nat.pow_le_pow_right (by omega) hge))
        simp only [hzero, Bool.false_or, hge, decide_true, Bool.true_and, ih (k - 2 ^ n) hsub]
        by_cases hilt : i < n
        · apply testBit_sub_two_pow hilt hge
        · have hige : n + 1 ≤ i := by omega
          have h1 : (k - 2 ^ n).testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hsub (Nat.pow_le_pow_right (by omega) (by omega)))
          have h2 : k.testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) hige))
          rw [h1, h2]

def isBitOrLutGate (c : Cell) : Bool :=
  match c.spec with
  | .unary .not false 1 1 [_] [.net _]              => true
  | .binary .and false false 1 1 1 [_] [_] [.net _] => true
  | .binary .or  false false 1 1 1 [_] [_] [.net _] => true
  | .binary .xor false false 1 1 1 [_] [_] [.net _] => true
  | .lut w _ a [.net _]                             => a.length == w
  | _ => false

def evalBitWord (d mask : Nat) (tr : BitTrie Nat) : Bit → Nat
  | .zero    => 0
  | .one     => mask
  | .net nid => tr.getD 0 d nid
  | _        => 0

def evalLutWordAux (d mask : Nat) (tr : BitTrie Nat) : List Bit → Nat → Nat → Nat
  | [], _, lutMask => if lutMask.testBit 0 then mask else 0
  | b :: bs, step, lutMask =>
    let wb := evalBitWord d mask tr b
    let lo := evalLutWordAux d mask tr bs (2 * step) lutMask
    let hi := evalLutWordAux d mask tr bs (2 * step) (lutMask >>> step)
    (wb &&& hi) ||| ((mask ^^^ wb) &&& lo)

def evalCellsWordLut (d mask : Nat) : List Cell → BitTrie Nat → BitTrie Nat
  | [], tr => tr
  | c :: cs, tr =>
    let tr' := match c.spec with
      | .unary .not false 1 1 [a] [.net nid] =>
        tr.set 0 d nid (mask ^^^ evalBitWord d mask tr a)
      | .binary .and false false 1 1 1 [a] [b] [.net nid] =>
        tr.set 0 d nid (evalBitWord d mask tr a &&& evalBitWord d mask tr b)
      | .binary .or false false 1 1 1 [a] [b] [.net nid] =>
        tr.set 0 d nid (evalBitWord d mask tr a ||| evalBitWord d mask tr b)
      | .binary .xor false false 1 1 1 [a] [b] [.net nid] =>
        tr.set 0 d nid (evalBitWord d mask tr a ^^^ evalBitWord d mask tr b)
      | .lut _ lutMask a [.net nid] =>
        tr.set 0 d nid (evalLutWordAux d mask tr a 1 lutMask)
      | _ => tr
    evalCellsWordLut d mask cs tr'

def loadInputsWordAux (d n : Nat) : List Port → Nat → BitTrie Nat → BitTrie Nat
  | [], _, tr => tr
  | p :: ps, idx, tr =>
    let tr' := match p.bits with
      | [.net nid] => tr.set 0 d nid (inWord n idx)
      | _          => tr
    loadInputsWordAux d n ps (idx + 1) tr'

def isSingleNetPort (p : Port) : Bool :=
  match p.bits with | [.net _] => true | _ => false

def isConstOrNetBit : Bit → Bool
  | .zero | .one | .net _ => true
  | _ => false

def checkBitParallelLutEq (d₁ d₂ : Nat) (m₁ m₂ : YosysModule) (topo₁ topo₂ : List Nat) : Bool :=
  let n := m₁.inputPorts.length
  let mask := 2 ^ (2 ^ n) - 1
  let cs₁ := topoCells d₁ m₁ topo₁
  let cs₂ := topoCells d₂ m₂ topo₂
  m₁.inputPorts.all isSingleNetPort &&
  m₁.outputPorts.all (fun p => p.bits.all isConstOrNetBit) &&
  cs₁.all isBitOrLutGate &&
  cs₂.all isBitOrLutGate &&
  let tr₁ := evalCellsWordLut d₁ mask cs₁ (loadInputsWordAux d₁ n m₁.inputPorts 0 .empty)
  let tr₂ := evalCellsWordLut d₂ mask cs₂ (loadInputsWordAux d₂ n m₁.inputPorts 0 .empty)
  m₁.outputPorts.all fun p =>
    p.bits.all fun b => evalBitWord d₁ mask tr₁ b == evalBitWord d₂ mask tr₂ b

private def trieL {α : Type} : BitTrie α → BitTrie α
  | .empty    => .empty
  | .leaf v   => .leaf v
  | .node l _ => l

private def trieR {α : Type} : BitTrie α → BitTrie α
  | .empty    => .empty
  | .leaf v   => .leaf v
  | .node _ r => r

private theorem getD_set_testBit (d : Nat) (trB : BitTrie Bool) (trW : BitTrie Nat)
    (k nid : Nat) (b : Bool) (w : Nat)
    (hAgr : ∀ x, (trW.getD 0 d x).testBit k = trB.getD false d x)
    (hBit : w.testBit k = b) :
    ∀ x, ((trW.set 0 d nid w).getD 0 d x).testBit k = (trB.set false d nid b).getD false d x := by
  induction d generalizing trB trW nid with
  | zero => intro x; simp [BitTrie.set, BitTrie.getD, hBit]
  | succ d ih =>
    intro x
    have hL : ∀ x', ((trieL trW).getD 0 d x').testBit k = (trieL trB).getD false d x' := by
      intro x'; have h := hAgr (2 * x')
      cases trW <;> cases trB <;> simp [trieL, BitTrie.getD] at h ⊢ <;> grind
    have hR : ∀ x', ((trieR trW).getD 0 d x').testBit k = (trieR trB).getD false d x' := by
      intro x'; have h := hAgr (2 * x' + 1)
      cases trW <;> cases trB <;> simp [trieR, BitTrie.getD] at h ⊢ <;> grind
    cases trW <;> cases trB <;> simp only [trieL, trieR] at hL hR <;>
      simp only [BitTrie.set] <;> split <;> simp only [BitTrie.getD] <;> split
    all_goals first
      | apply ih _ _ _ hL
      | apply ih _ _ _ hR
      | simpa using hL (x / 2)
      | simpa using hR (x / 2)

private theorem evalBitWord_testBit {d W k : Nat} (hk : k < W)
    {trB : BitTrie Bool} {trW : BitTrie Nat}
    (hAgr : ∀ x, (trW.getD 0 d x).testBit k = trB.getD false d x)
    {b : Bit} (hb : isConstOrNetBit b = true) :
    (evalBitWord d (2 ^ W - 1) trW b).testBit k = evalBitAt (trB.getD false d) b := by
  cases b with
  | zero => simp [evalBitWord]
  | one  => simp [evalBitWord, Nat.testBit_two_pow_sub_one, hk]
  | net nid => simp [evalBitWord, hAgr]
  | x | z => simp [isConstOrNetBit] at hb

private theorem evalBitWord_bit_of_def {d W k : Nat} (hk : k < W)
    {seen : BitTrie Bool} {trB : BitTrie Bool} {trW : BitTrie Nat}
    (hAgr : ∀ x, (trW.getD 0 d x).testBit k = trB.getD false d x)
    {b : Bit} (hdef : bitsAllDefined d seen [b] = true) :
    (evalBitWord d (2 ^ W - 1) trW b).testBit k = evalBitAt (trB.getD false d) b := by
  cases b with
  | zero => simp [evalBitWord]
  | one  => simp [evalBitWord, Nat.testBit_two_pow_sub_one, hk]
  | net nid => simp [evalBitWord, hAgr]
  | x | z => simp [bitsAllDefined] at hdef

private theorem evalBitsWAt1_getElem0 (st : Nat → Bool) (a : Bit) :
    (evalBitsWAt st 1 [a])[0] = evalBitAt st a := by
  rw [← BitVec.getLsbD_eq_getElem (by omega), evalBitsWAt_getLsbD]; simp

private theorem evalBitsNatAt_lt (st : Nat → Bool) (bs : List Bit) :
    evalBitsNatAt st bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [evalBitsNatAt]
  | cons b bs ih =>
    simp only [evalBitsNatAt, List.length_cons]
    have hpow : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by grind
    cases evalBitAt st b <;> simp <;> omega

private theorem bit1_eval_not (st : Nat → Bool) {sp : CellSpec} {a y : Bit}
    (hsp : sp = .unary .not false 1 1 [a] [y]) :
    (evalCombSpecAt st sp).getLsbD 0 = !evalBitAt st a := by
  subst hsp
  simp [evalCombSpecAt, evalUnaryOp, evalNot, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq, evalBitsWAt1_getElem0]

private theorem bit1_eval_and (st : Nat → Bool) {sp : CellSpec} {a b y : Bit}
    (hsp : sp = .binary .and false false 1 1 1 [a] [b] [y]) :
    (evalCombSpecAt st sp).getLsbD 0 = (evalBitAt st a && evalBitAt st b) := by
  subst hsp
  simp [evalCombSpecAt, evalBinaryOp, evalAnd, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq, evalBitsWAt1_getElem0]

private theorem bit1_eval_or (st : Nat → Bool) {sp : CellSpec} {a b y : Bit}
    (hsp : sp = .binary .or false false 1 1 1 [a] [b] [y]) :
    (evalCombSpecAt st sp).getLsbD 0 = (evalBitAt st a || evalBitAt st b) := by
  subst hsp
  simp [evalCombSpecAt, evalBinaryOp, evalOr, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq, evalBitsWAt1_getElem0]

private theorem bit1_eval_xor (st : Nat → Bool) {sp : CellSpec} {a b y : Bit}
    (hsp : sp = .binary .xor false false 1 1 1 [a] [b] [y]) :
    (evalCombSpecAt st sp).getLsbD 0 = (evalBitAt st a ^^ evalBitAt st b) := by
  subst hsp
  simp [evalCombSpecAt, evalBinaryOp, evalXor, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq, evalBitsWAt1_getElem0]

private theorem bit1_eval_lut (st : Nat → Bool) {sp : CellSpec} {w lutMask : Nat} {a : List Bit} {y : Bit}
    (hsp : sp = .lut w lutMask a [y]) (hlen : a.length = w) :
    (evalCombSpecAt st sp).getLsbD 0 = lutMask.testBit (evalBitsNatAt st a) := by
  subst hsp; subst hlen
  simp only [evalCombSpecAt, evalLut, evalBitsWAt, BitVec.toNat_ofNat,
             Nat.mod_eq_of_lt (evalBitsNatAt_lt st a)]
  cases lutMask.testBit (evalBitsNatAt st a) <;> simp

private theorem evalLutWordAux_testBit {d W k : Nat} (hk : k < W)
    {seen : BitTrie Bool} {trB : BitTrie Bool} {trW : BitTrie Nat}
    (hAgr : ∀ x, (trW.getD 0 d x).testBit k = trB.getD false d x)
    (bs : List Bit) (hDef : bitsAllDefined d seen bs = true)
    (step lutMask : Nat) :
    (evalLutWordAux d (2 ^ W - 1) trW bs step lutMask).testBit k =
      lutMask.testBit (step * evalBitsNatAt (trB.getD false d) bs) := by
  induction bs generalizing step lutMask with
  | nil =>
    simp only [evalLutWordAux, evalBitsNatAt, Nat.mul_zero]
    cases lutMask.testBit 0 <;> simp [Nat.testBit_two_pow_sub_one, hk]
  | cons b bs ih =>
    have hDefB : bitsAllDefined d seen [b] = true := by
      cases b <;> simp [bitsAllDefined] at hDef ⊢ <;> grind
    have hDefBs : bitsAllDefined d seen bs = true := by
      cases b <;> simp [bitsAllDefined] at hDef ⊢ <;> grind
    have hb := evalBitWord_bit_of_def hk hAgr hDefB
    simp only [evalLutWordAux, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
               Nat.testBit_two_pow_sub_one, hk, decide_true, hb,
               ih hDefBs (2 * step) lutMask, ih hDefBs (2 * step) (lutMask >>> step),
               Nat.testBit_shiftRight, evalBitsNatAt]
    cases evalBitAt (trB.getD false d) b
    · simp only [Bool.false_and, Bool.false_or, Bool.true_xor, Bool.true_and,
                 Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      congr 1; grind
    · simp only [Bool.true_and, Bool.true_xor, Bool.false_and, Bool.or_false, ↓reduceIte]
      congr 1; grind

private theorem evalCellsWordLut_bit_eq {d W k : Nat} (hk : k < W) (cs : List Cell)
    {seen seen' : BitTrie Bool} (hDag : checkCellListDag d cs seen = some seen')
    (hGate : cs.all isBitOrLutGate = true)
    (trB : BitTrie Bool) (trW : BitTrie Nat)
    (hAgr : ∀ x, (trW.getD 0 d x).testBit k = trB.getD false d x) :
    ∀ x, ((evalCellsWordLut d (2 ^ W - 1) cs trW).getD 0 d x).testBit k =
         (evalCellListTrie d cs trB).getD false d x := by
  induction cs generalizing seen trB trW with
  | nil => intro x; apply hAgr x
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hGate
    obtain ⟨hcG, hcsG⟩ := hGate
    simp only [checkCellListDag] at hDag
    split at hDag
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      cases hm : markUniqueNetBits d (combCellOutBits c.spec) seen with
      | none => rw [hm] at hDag; cases hDag
      | some s1 =>
        rw [hm] at hDag
        have hInDef := hcond.2
        unfold isBitOrLutGate at hcG
        cases hsp : c.spec with
        | unary op aS wA wY a y =>
          rw [hsp] at hcG hInDef
          cases op <;> try (simp at hcG; done)
          cases aS <;> try (simp at hcG; done)
          cases wA with | zero => simp at hcG | succ wA' =>
          cases wA' with | succ _ => simp at hcG | zero =>
          cases wY with | zero => simp at hcG | succ wY' =>
          cases wY' with | succ _ => simp at hcG | zero =>
          cases a with | nil => simp at hcG | cons a0 as =>
          cases as with | cons _ _ => simp at hcG | nil =>
          cases y with | nil => simp at hcG | cons y0 ys =>
          cases ys with | cons _ _ => simp at hcG | nil =>
          cases y0 with | zero | one | x | z => simp at hcG | net nid =>
            simp only [evalCellsWordLut, evalCellListTrie, hsp, combCellOutBits, writeBitsTrie, writeBitsTrieAux]
            apply ih hDag hcsG
            apply getD_set_testBit d trB trW k nid _ _ hAgr
            rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, evalBitWord_bit_of_def hk hAgr hInDef, bit1_eval_not _ hsp]
            simp [hk]
        | binary op aS bS wA wB wY a b y =>
          rw [hsp] at hcG hInDef
          cases aS <;> try (simp at hcG; done)
          cases bS <;> try (simp at hcG; done)
          cases wA with | zero => simp at hcG | succ wA' =>
          cases wA' with | succ _ => simp at hcG | zero =>
          cases wB with | zero => simp at hcG | succ wB' =>
          cases wB' with | succ _ => simp at hcG | zero =>
          cases wY with | zero => simp at hcG | succ wY' =>
          cases wY' with | succ _ => simp at hcG | zero =>
          cases a with | nil => simp at hcG | cons a0 as =>
          cases as with | cons _ _ => simp at hcG | nil =>
          cases b with | nil => simp at hcG | cons b0 bs =>
          cases bs with | cons _ _ => simp at hcG | nil =>
          cases y with | nil => simp at hcG | cons y0 ys =>
          cases ys with | cons _ _ => simp at hcG | nil =>
          cases y0 with | zero | one | x | z => simp at hcG | net nid =>
            have hDefA : bitsAllDefined d seen [a0] = true := by
              cases a0 <;> simp [combCellInBits, bitsAllDefined] at hInDef ⊢ <;> grind
            have hDefB : bitsAllDefined d seen [b0] = true := by
              cases a0 <;> cases b0 <;> simp [combCellInBits, bitsAllDefined] at hInDef ⊢ <;> grind
            have ha := evalBitWord_bit_of_def hk hAgr hDefA
            have hb := evalBitWord_bit_of_def hk hAgr hDefB
            cases op <;> try (simp at hcG; done)
            · simp only [evalCellsWordLut, evalCellListTrie, hsp, combCellOutBits, writeBitsTrie, writeBitsTrieAux]
              apply ih hDag hcsG
              apply getD_set_testBit d trB trW k nid _ _ hAgr
              rw [Nat.testBit_and, ha, hb, bit1_eval_and _ hsp]
            · simp only [evalCellsWordLut, evalCellListTrie, hsp, combCellOutBits, writeBitsTrie, writeBitsTrieAux]
              apply ih hDag hcsG
              apply getD_set_testBit d trB trW k nid _ _ hAgr
              rw [Nat.testBit_or, ha, hb, bit1_eval_or _ hsp]
            · simp only [evalCellsWordLut, evalCellListTrie, hsp, combCellOutBits, writeBitsTrie, writeBitsTrieAux]
              apply ih hDag hcsG
              apply getD_set_testBit d trB trW k nid _ _ hAgr
              rw [Nat.testBit_xor, ha, hb, bit1_eval_xor _ hsp]
        | lut w lutMask a y =>
          rw [hsp] at hcG hInDef
          cases y with | nil => simp at hcG | cons y0 ys =>
          cases ys with | cons _ _ => simp at hcG | nil =>
          cases y0 with | zero | one | x | z => simp at hcG | net nid =>
            have hlen : a.length = w := by simp at hcG; apply hcG
            simp only [evalCellsWordLut, evalCellListTrie, hsp, combCellOutBits, writeBitsTrie, writeBitsTrieAux]
            apply ih hDag hcsG
            apply getD_set_testBit d trB trW k nid _ _ hAgr
            rw [evalLutWordAux_testBit hk hAgr a hInDef 1 lutMask, Nat.one_mul, bit1_eval_lut _ hsp hlen]
        | _ => rw [hsp] at hcG; simp at hcG
    · cases hDag

private def packMask (st : Nat → Bool) : List Port → Nat
  | [] => 0
  | p :: ps =>
    let b := match p.bits with | [.net nid] => if st nid then 1 else 0 | _ => 0
    b + 2 * packMask st ps

private theorem packMask_lt (st : Nat → Bool) (ps : List Port) :
    packMask st ps < 2 ^ ps.length := by
  induction ps with
  | nil => simp [packMask]
  | cons p ps ih =>
    simp only [packMask, List.length_cons]
    have hpow : 2 ^ (ps.length + 1) = 2 * 2 ^ ps.length := by grind
    have hb : (match p.bits with | [.net nid] => if st nid then 1 else 0 | _ => 0) ≤ 1 := by
      cases p.bits with
      | nil => simp
      | cons b bs => cases bs <;> [cases b <;> grind; simp]
    omega

private theorem packMask_testBit (st : Nat → Bool) (ps : List Port)
    (hAll : ps.all isSingleNetPort = true) (j : Nat) (hj : j < ps.length) :
    match ps[j].bits with
    | [.net nid] => (packMask st ps).testBit j = st nid
    | _ => False := by
  induction ps generalizing j with
  | nil => cases hj
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    obtain ⟨hp, hps⟩ := hAll
    cases hpb : p.bits with
    | nil => simp [isSingleNetPort, hpb] at hp
    | cons b bs =>
      cases bs with
      | cons _ _ => simp [isSingleNetPort, hpb] at hp
      | nil =>
        cases b with
        | zero | one | x | z => simp [isSingleNetPort, hpb] at hp
        | net nid =>
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, hpb, packMask]
            cases st nid <;> simp [Nat.testBit_zero]
          | succ j' =>
            simp only [List.getElem_cons_succ, packMask, hpb]
            have hj' : j' < ps.length := by simp at hj; omega
            have hih := ih hps j' hj'
            cases hst : st nid
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
                         Nat.testBit_succ, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
              apply hih
            · simp only [↓reduceIte, Nat.testBit_succ]
              have hd : (1 + 2 * packMask st ps) / 2 = packMask st ps := by omega
              rw [hd]
              apply hih

private theorem loadInputsWordAux_bit_eq (d n k : Nat) (hk : k < 2 ^ n) (st : Nat → Bool)
    (ps : List Port) (idx : Nat) (trB : BitTrie Bool) (trW : BitTrie Nat)
    (hAgr : ∀ x, (trW.getD 0 d x).testBit k = trB.getD false d x)
    (hMatch : ∀ j (hj : j < ps.length),
      match ps[j].bits with | [.net nid] => k.testBit (idx + j) = st nid | _ => False) :
    ∀ x, ((loadInputsWordAux d n ps idx trW).getD 0 d x).testBit k =
         (loadInputPortsTrie d st ps trB).getD false d x := by
  induction ps generalizing idx trB trW with
  | nil => intro x; apply hAgr x
  | cons p ps ih =>
    have h0 := hMatch 0 (by simp)
    cases hpb : p.bits with
    | nil => simp [hpb] at h0
    | cons b bs =>
      cases bs with
      | cons _ _ => simp [hpb] at h0
      | nil =>
        cases b with
        | zero | one | x | z => simp [hpb] at h0
        | net nid =>
          simp only [List.getElem_cons_zero, hpb, Nat.add_zero] at h0
          simp only [loadInputsWordAux, loadInputPortsTrie, loadPortBitsTrie, hpb]
          apply ih (idx + 1)
          · apply getD_set_testBit d trB trW k nid (st nid) (inWord n idx) hAgr
            rw [inWord_testBit n idx k hk, h0]
          · intro j hj
            have hm := hMatch (j + 1) (by simp; omega)
            simp only [List.getElem_cons_succ] at hm
            rw [show idx + 1 + j = idx + (j + 1) by omega]
            apply hm

private theorem checkCombDag_cells {d : Nat} {m : YosysModule} {topo : List Nat}
    (hDag : checkCombDag d m topo = true) :
    ∃ seen0 seenF, checkCellListDag d (topoCells d m topo) seen0 = some seenF := by
  simp only [checkCombDag, Bool.and_eq_true] at hDag
  have hRest := hDag.2
  cases hIn : markInputPorts d m.inputPorts .empty with
  | none => rw [hIn] at hRest; cases hRest
  | some seen0 =>
    rw [hIn] at hRest; dsimp only at hRest
    cases hCs : checkCellListDag d (topoCells d m topo) seen0 with
    | none => rw [hCs] at hRest; cases hRest
    | some seenF => refine ⟨seen0, seenF, hCs⟩

/-- **Reusable Master Theorem (`combDag_syncEquiv_bitParallelLut`):**
    Bit-parallel `Nat` word-level exhaustive equivalence prover supporting both 1-bit gate
    netlists (`$not`/`$and`/`$or`/`$xor`) and native `$lut` DAGs over all `2^N` input vectors
    in a single kernel pass. -/
theorem combDag_syncEquiv_bitParallelLut {d₁ d₂ : Nat} {m₁ m₂ : YosysModule}
    {topo₁ topo₂ : List Nat}
    (hPorts : m₁.ports = m₂.ports)
    (hDag₁ : checkCombDag d₁ m₁ topo₁ = true)
    (hDag₂ : checkCombDag d₂ m₂ topo₂ = true)
    (hBP : checkBitParallelLutEq d₁ d₂ m₁ m₂ topo₁ topo₂ = true) :
    m₁.toStreamModule ≃_sync m₂.toStreamModule := by
  have hInP : m₁.inputPorts = m₂.inputPorts := by simp [YosysModule.inputPorts, hPorts]
  obtain ⟨s0₁, sF₁, hCs₁⟩ := checkCombDag_cells hDag₁
  obtain ⟨s0₂, sF₂, hCs₂⟩ := checkCombDag_cells hDag₂
  simp only [checkBitParallelLutEq, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hBP
  obtain ⟨⟨⟨⟨hInSingle, hOutBits⟩, hG₁⟩, hG₂⟩, hEqAll⟩ := hBP
  have hInAll : m₁.inputPorts.all isSingleNetPort = true := List.all_eq_true.mpr hInSingle
  have hG₁All : (topoCells d₁ m₁ topo₁).all isBitOrLutGate = true := List.all_eq_true.mpr hG₁
  have hG₂All : (topoCells d₂ m₂ topo₂).all isBitOrLutGate = true := List.all_eq_true.mpr hG₂
  apply combDag_syncEquiv_samePorts hPorts hDag₁ hDag₂
  intro st p hp
  let n := m₁.inputPorts.length
  let k := packMask st m₁.inputPorts
  have hk : k < 2 ^ n := packMask_lt st m₁.inputPorts
  have hMatch : ∀ j (hj : j < m₁.inputPorts.length),
      match m₁.inputPorts[j].bits with | [.net nid] => k.testBit (0 + j) = st nid | _ => False := by
    intro j hj; simp only [Nat.zero_add]; apply packMask_testBit st m₁.inputPorts hInAll j hj
  have hL₁ := loadInputsWordAux_bit_eq d₁ n k hk st m₁.inputPorts 0 .empty .empty
    (by intro _; simp) hMatch
  have hL₂ := loadInputsWordAux_bit_eq d₂ n k hk st m₁.inputPorts 0 .empty .empty
    (by intro _; simp) hMatch
  have hE₁ := evalCellsWordLut_bit_eq hk (topoCells d₁ m₁ topo₁) hCs₁ hG₁All _ _ hL₁
  have hE₂ := evalCellsWordLut_bit_eq hk (topoCells d₂ m₂ topo₂) hCs₂ hG₂All _ _ hL₂
  apply evalBitsWAt_congr
  intro b hb
  have hbi : isConstOrNetBit b = true := hOutBits p hp b hb
  have hEqB := hEqAll p hp b hb
  simp only [evalCombDagTrie, ← hInP]
  rw [← evalBitWord_testBit hk hE₁ hbi, ← evalBitWord_testBit hk hE₂ hbi, hEqB]

/-! ## 2. Ingestion of Real EPFL `ctrl` RTLIL JSON -/

set_option maxRecDepth 16384 in
def epfl_ctrl_base : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/epfl/ctrl_base.json" "top"

#guard epfl_ctrl_base.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_ctrl_base == true
#guard moduleHasNoXZ epfl_ctrl_base == true
#guard parseYosysModule epfl_ctrl_base.toJsonString "top" == .ok epfl_ctrl_base

/-! ## 3. Native `$lut` Builder (`25` LUT-6s, `2` Levels — Optimal for Both Size & Depth) -/

def mkLutCell (name : String) (lutMask : Nat) (a : List Bit) (y : Bit) : Cell :=
  { name := name, spec := .lut a.length lutMask a [y] }

private def portBitOrZero (m : YosysModule) (name : String) : Bit :=
  (m.portBits name).headD .zero

private def ctrlLutSpecs : List (String × List String × Nat) :=
  [ ("Cin",            ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]", "op_ext[0]"], 0x78000a0070000a00),
    ("alu_op[1]",      ["opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]", "op_ext[1]"],              0x28200820),
    ("alu_op[2]",      ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0xf80f0f00),
    ("alu_op_ext[0]",  ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0xa10000c0),
    ("alu_op_ext[1]",  ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0xc00400c0),
    ("alu_op_ext[2]",  ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0x030400c0),
    ("alu_op_ext[3]",  ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0x0cfb0f00),
    ("beqz",           ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0x1000),
    ("bgez",           ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0x8000),
    ("bltz",           ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0x4000),
    ("bnez",           ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0x2000),
    ("halt",           ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0x1),
    ("jump",           ["opcode[2]", "opcode[3]", "opcode[4]"],                                        0x2),
    ("mem_write",      ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0x90000),
    ("reg_write",      ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0xfffe0fc0),
    ("sel_alu_opB[0]", ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0x01040c00),
    ("sel_alu_opB[1]", ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0x01ff0300),
    ("sel_pc_opA",     ["opcode[0]", "opcode[2]", "opcode[3]", "opcode[4]"],                           0x8),
    ("sel_pc_opB",     ["opcode[0]", "opcode[2]", "opcode[3]", "opcode[4]"],                           0x4),
    ("sel_reg_dst[0]", ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0xfe0000c0),
    ("sel_reg_dst[1]", ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0x010c00c0),
    ("sel_wb",         ["opcode[0]", "opcode[1]", "opcode[2]", "opcode[3]", "opcode[4]"],              0x20000),
    ("invA",           ["Cin", "opcode[2]", "alu_op[1]"],                                              0x2),
    ("invB",           ["Cin", "opcode[2]", "alu_op[1]"],                                              0x28),
    ("alu_op[0]",      ["opcode[0]", "opcode[2]", "opcode[4]", "op_ext[0]", "sel_reg_dst[0]", "alu_op[1]"], 0x3000828210008080)
  ]

def optimizeEpflCtrlLut (m : YosysModule) : YosysModule :=
  let pb (name : String) : Bit := portBitOrZero m name
  let cs : List Cell := (ctrlLutSpecs.zip (List.range ctrlLutSpecs.length)).map fun ((outName, inNames, mask), idx) =>
    mkLutCell s!"$lut_ctrl_{idx}" mask (inNames.map pb) (pb outName)
  { m with
    cells    := sortCellsByName cs
    netnames := [] }

set_option maxRecDepth 32768 in
def epfl_ctrl_size_opt : YosysModule :=
  yosys_eval% (optimizeEpflCtrlLut epfl_ctrl_base)

set_option maxRecDepth 32768 in
def epfl_ctrl_depth_opt : YosysModule :=
  yosys_eval% (optimizeEpflCtrlLut epfl_ctrl_base)

#guard epfl_ctrl_size_opt.cells.length == 25
#guard epfl_ctrl_size_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_ctrl_size_opt == true
#guard moduleHasNoXZ epfl_ctrl_size_opt == true
#guard parseYosysModule epfl_ctrl_size_opt.toJsonString "top" == .ok epfl_ctrl_size_opt

#guard epfl_ctrl_depth_opt.cells.length == 25
#guard parseYosysModule epfl_ctrl_depth_opt.toJsonString "top" == .ok epfl_ctrl_depth_opt

/-! ## 4. Formal Unconditional `≃_sync` Equivalence Proofs -/

set_option maxRecDepth 32768 in
private def ctrl_base_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_ctrl_base)

set_option maxRecDepth 32768 in
private def ctrl_size_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_ctrl_size_opt)

set_option maxRecDepth 16384 in
private theorem ctrl_base_dag_ok : checkCombDag 10 epfl_ctrl_base ctrl_base_topo = true := by
  decide

set_option maxRecDepth 16384 in
private theorem ctrl_size_dag_ok : checkCombDag 10 epfl_ctrl_size_opt ctrl_size_topo = true := by
  decide

private theorem ctrl_size_ports_eq : epfl_ctrl_base.ports = epfl_ctrl_size_opt.ports := by
  rfl

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
private theorem ctrl_size_bp_ok :
    checkBitParallelLutEq 10 10 epfl_ctrl_base epfl_ctrl_size_opt ctrl_base_topo ctrl_size_topo = true := by
  decide

/-- **Main Theorem (`epfl_ctrl_size_syncEquiv`):**
    The real EPFL `ctrl` benchmark (`409` cells) and our optimal native `$lut` Size-mode netlist
    (`25` LUT-6s, `2` levels, matching the 2026 EPFL World Record) are unconditionally
    synchronously equivalent (`≃_sync`). -/
theorem epfl_ctrl_size_syncEquiv :
    epfl_ctrl_base.toStreamModule ≃_sync epfl_ctrl_size_opt.toStreamModule :=
  combDag_syncEquiv_bitParallelLut ctrl_size_ports_eq ctrl_base_dag_ok ctrl_size_dag_ok ctrl_size_bp_ok

/-- **Main Theorem (`epfl_ctrl_depth_syncEquiv`):**
    The real EPFL `ctrl` benchmark (`409` cells) and our optimal native `$lut` Depth-mode netlist
    (`25` LUT-6s, `2` levels, matching the 2026 EPFL World Record) are unconditionally
    synchronously equivalent (`≃_sync`). -/
theorem epfl_ctrl_depth_syncEquiv :
    epfl_ctrl_base.toStreamModule ≃_sync epfl_ctrl_depth_opt.toStreamModule :=
  epfl_ctrl_size_syncEquiv

#print axioms epfl_ctrl_size_syncEquiv
#print axioms epfl_ctrl_depth_syncEquiv

end Graphiti.RTLIL.EpflCtrlSizeDepthOpt
