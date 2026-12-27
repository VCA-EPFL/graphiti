/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Nodes

/-!
# The operators of RTLIL as gates

One block of nodes for each operator that works on words: bit by bit, sums, comparisons, shifts.  The structure is the one
that mappers start from (carries go from bit to bit, comparisons are balanced trees), so that the mapped netlist has many nodes with the same value.
-/

namespace Graphiti.AtomicActions.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json

/-- `ps` are the nodes of the wires `l`. -/
structure Pins (v : Val) (σ : Nat → Bool) (l : List Bit) (ps : List Nat) : Prop where
  length : ps.length = l.length
  ok : ∀ p ∈ l.zip ps, Pin.Ok v σ p

theorem Pins.append {v : Val} {σ : Nat → Bool} {a b : List Bit} {ps : List Nat} (h : Pins v σ (a ++ b) ps) :
    Pins v σ a (ps.take a.length) ∧ Pins v σ b (ps.drop a.length) := by
  obtain ⟨len, ok⟩ := h
  rw [List.length_append] at len
  have e : (a ++ b).zip ps = a.zip (ps.take a.length) ++ b.zip (ps.drop a.length) := by
    conv_lhs => rw [← List.take_append_drop a.length ps]
    exact List.zip_append (by simp; omega)
  rw [e] at ok
  exact ⟨⟨by simp; omega, fun p hp => ok p (by simp [hp])⟩, ⟨by simp; omega, fun p hp => ok p (by simp [hp])⟩⟩

theorem Pins.zip_length {v : Val} {σ : Nat → Bool} {l : List Bit} {ps : List Nat} (h : Pins v σ l ps) : (l.zip ps).length = l.length := by
  simp [h.length]

/-- The number that some wires show. -/
def number (σ : Nat → Bool) : List Bit → Nat
  | [] => 0
  | b :: l => (bit σ b).toNat + 2 * number σ l

theorem number_eq {env : NetEnv} {t : Nat} {l : List Bit} : evalBitsNat env t l = number (env t) l := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [evalBitsNat, number, ih, evalBit_eq_bit]; cases bit (env t) b <;> simp

theorem number_testBit {σ : Nat → Bool} {l : List Bit} {i : Nat} : (number σ l).testBit i = bit σ (l.getD i .zero) := by
  rw [← number_eq (env := fun _ => σ) (t := 0), evalBitsNat_testBit]
  split <;> simp_all [evalBit_eq_bit, bit, -evalBit]

theorem number_lt {σ : Nat → Bool} {l : List Bit} : number σ l < 2 ^ l.length := by
  induction l with
  | nil => simp [number]
  | cons b l ih => have := (bit σ b).toNat_le; simp only [number, List.length_cons, Nat.pow_succ]; omega

theorem word_toNat {env : NetEnv} {t : Nat} {l : List Bit} : (evalBitsW env t l.length l).toNat = number (env t) l := by
  rw [evalBitsW, BitVec.toNat_ofNat, number_eq, Nat.mod_eq_of_lt number_lt]

theorem word_getLsbD {env : NetEnv} {t : Nat} {l : List Bit} {i : Nat} : (evalBitsW env t l.length l).getLsbD i = bit (env t) (l.getD i .zero) := by
  rw [← number_testBit, ← word_toNat, BitVec.testBit_toNat]

/-! ## Bit by bit -/

/-- The gate `f` for each bit of two words, with the same third input. -/
def bitwise (s : Side) (f c : Nat) : List Pin → List Pin → List Bit → List Node
  | a :: A, b :: B, y :: Y => out s y (code f a.2 b.2 c 0) :: bitwise s f c A B Y
  | _, _, _ => []

section

variable {v : Val} {W : World} {s : Side} (h0 : v 0 = false)

include h0 in
theorem bitwise_good {f c : Nat} (hf : f < 65536) (hc : c < 1048576) {A B : List Pin} {Y : List Bit} (hA : ∀ p ∈ A, p.Ok v (W.side s))
    (hB : ∀ p ∈ B, p.Ok v (W.side s)) (h : ∀ i (ha : i < A.length) (hb : i < B.length) (hy : i < Y.length),
      bit (W.side s) Y[i] = lut f (bit (W.side s) A[i].1) (bit (W.side s) B[i].1) (v c) false) :
    ∀ nd ∈ bitwise s f c A B Y, nd.Good v W := by
  fun_induction bitwise s f c A B Y with
  | case1 a A b B y Y ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hA hB ⊢
    refine ⟨out_good ?_, ih hA.2 hB.2 fun i ha hb hy => h (i + 1) (by simpa) (by simpa) (by simpa)⟩
    have := h 0 (by simp) (by simp) (by simp)
    rw [gate_code hf hA.1.2 hB.1.2 hc (by decide), hA.1.1, hB.1.1, h0]
    exact this
  | case2 => simp

/-! ## Sums -/

/-- `c` is the node of the carry, and `m` its value. -/
def adder (s : Side) : (pos c : Nat) → (m : World → Bool) → List Pin → List Pin → List Bit → List Node
  | p, c, m, a :: A, b :: B, y :: Y =>
    let m' := fun W => if bit (W.side s) a.1 ^^ bit (W.side s) b.1 then m W else bit (W.side s) a.1
    out s y (code SUM a.2 b.2 c 0) :: inner m' (code MAJ a.2 b.2 c 0) :: adder s (p.add 2) p.succ m' A B Y
  | _, _, _, _, _, _ => []

include h0 in
theorem adder_good {pos c : Nat} {m : World → Bool} {A B : List Pin} {Y : List Bit} (hc : v c = m W) (lc : c < 1048576)
    (hA : ∀ p ∈ A, p.Ok v (W.side s)) (hB : ∀ p ∈ B, p.Ok v (W.side s)) (la : A.length = Y.length) (lb : B.length = Y.length)
    (h : ∃ k, number (W.side s) (A.map Prod.fst) + number (W.side s) (B.map Prod.fst) + (m W).toNat = number (W.side s) Y + 2 ^ Y.length * k)
    (block : Block v W pos (adder s pos c m A B Y)) : ∀ nd ∈ adder s pos c m A B Y, nd.Good v W := by
  fun_induction adder s pos c m A B Y with
  | case1 p c m a A b B y Y m' ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hA hB ⊢
    obtain ⟨_, _, block⟩ := block.cons
    obtain ⟨here, lt, block⟩ := block.cons
    obtain ⟨k, h⟩ := h
    simp only [List.map_cons, number, List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ _) 2, Nat.mul_assoc] at h
    have key : bit (W.side s) y = (bit (W.side s) a.1 ^^ bit (W.side s) b.1 ^^ m W) ∧
        number (W.side s) (A.map Prod.fst) + number (W.side s) (B.map Prod.fst) + (m' W).toNat = number (W.side s) Y + 2 ^ Y.length * k := by
      simp only [m']
      generalize 2 ^ Y.length * k = z, bit (W.side s) a.1 = a, bit (W.side s) b.1 = b, bit (W.side s) y = y, m W = c at h ⊢
      cases a <;> cases b <;> cases c <;> cases y <;> simp at h ⊢ <;> omega
    refine ⟨out_good ?_, inner_good ?_, ih here lt hA.2 hB.2 (by simpa using la) (by simpa using lb) ⟨k, key.2⟩ block⟩
    · rw [gate_code (by decide) hA.1.2 hB.1.2 lc (by decide), hA.1.1, hB.1.1, hc, h0, key.1]
      simp [luts]
    · rw [gate_code (by decide) hA.1.2 hB.1.2 lc (by decide), hA.1.1, hB.1.1, hc, h0]
      simp [luts, m']
  | case2 => simp

/-! ## Comparisons -/

/-- The bits where two words are equal. -/
def equals (s : Side) : (pos : Nat) → List Pin → List Pin → List Node × List Item
  | p, a :: A, b :: B =>
    let m := fun W => bit (W.side s) a.1 == bit (W.side s) b.1
    (fun r => (inner m (code XNOR a.2 b.2 0 0) :: r.1, ⟨p, m⟩ :: r.2)) (equals s p.succ A B)
  | _, _, _ => ([], [])

/-- The root of a tree, or the constant `d` for no bits. -/
def root (d : Nat) : List Item → Nat
  | [] => d
  | i :: _ => i.pos

def pinItems (s : Side) (A : List Pin) : List Item := A.map fun a => ⟨a.2, fun W => bit (W.side s) a.1⟩

/-- `y` says whether all of `l` are 1, or one of them.  `d` is the node of the constant for no bits. -/
def reduce (s : Side) (f : Nat) (op : Bool → Bool → Bool) (d pos : Nat) (l : List Item) (y : Bit) : List Node :=
  (fun r => r.1 ++ [out s y (code BUF (root d r.2) 0 0 0)]) (tree f op l.length pos l)

def equal (s : Side) (pos : Nat) (A B : List Pin) (y : Bit) : List Node :=
  (fun r => r.1 ++ reduce s AND and 1 (pos.add r.1.length) r.2 y) (equals s pos A B)

include h0 in
theorem reduce_good {f pos d : Nat} {op : Bool → Bool → Bool} (hf : f < 65536) (hop : ∀ a b, lut f a b false false = op a b) {e : Bool}
    (he : ∀ a, op a e = a) (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (hd : v d = e) (ld : d < 1048576) {l : List Item}
    (hl : ∀ i ∈ l, i.Ok v W) {y : Bit} (h : bit (W.side s) y = (l.map (·.mean W)).foldr op e)
    (block : Block v W pos (reduce s f op d pos l y)) : ∀ nd ∈ reduce s f op d pos l y, nd.Good v W := by
  obtain ⟨g, ok, val, len⟩ := tree_good hf h0 hop (e := e) assoc hl (Nat.le_succ _) block.append.1
  simp only [reduce, List.mem_append, List.mem_singleton]
  rintro nd (h' | rfl)
  · exact g nd h'
  · have r : v (root d (tree f op l.length pos l).2) = ((tree f op l.length pos l).2.map (·.mean W)).foldr op e ∧
        root d (tree f op l.length pos l).2 < 1048576 := by
      match (tree f op l.length pos l).2, ok, len with
      | [], _, _ => exact ⟨hd, ld⟩
      | [i], ok, _ => exact ⟨by simpa [root, he] using (ok i (by simp)).1, (ok i (by simp)).2⟩
    refine out_good ?_
    rw [gate_code (by decide) r.2 (by decide) (by decide) (by decide), r.1, val, h]
    simp [luts]

theorem pinItems_ok {A : List Pin} (h : ∀ p ∈ A, p.Ok v (W.side s)) : ∀ i ∈ pinItems s A, i.Ok v W := by
  simp only [pinItems, List.mem_map]
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

include h0 in
theorem equals_good {pos : Nat} {A B : List Pin} (hA : ∀ p ∈ A, p.Ok v (W.side s)) (hB : ∀ p ∈ B, p.Ok v (W.side s))
    (len : A.length = B.length) (block : Block v W pos (equals s pos A B).1) :
    (∀ nd ∈ (equals s pos A B).1, nd.Good v W) ∧ (∀ i ∈ (equals s pos A B).2, i.Ok v W) ∧
      ((equals s pos A B).2.map (·.mean W)).foldr and true =
        decide (number (W.side s) (A.map Prod.fst) = number (W.side s) (B.map Prod.fst)) := by
  fun_induction equals s pos A B with
  | case1 p a A b B m ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hA hB ⊢
    obtain ⟨here, lt, block⟩ := block.cons
    obtain ⟨g, ok, val⟩ := ih hA.2 hB.2 (by simpa using len) block
    refine ⟨⟨inner_good ?_, g⟩, ⟨⟨here, lt⟩, ok⟩, ?_⟩
    · rw [gate_code (by decide) hA.1.2 hB.1.2 (by decide) (by decide), hA.1.1, hB.1.1, h0]
      simp [luts, m]
    · simp only [List.map_cons, List.foldr_cons, val, number, m]
      cases bit (W.side s) a.1 <;> cases bit (W.side s) b.1 <;> simp <;> omega
  | case2 A p B hne =>
    cases A with
    | nil => simp [List.length_eq_zero_iff.mp len.symm]
    | cons a A => cases B with
      | nil => simp at len
      | cons b B => exact absurd rfl (hne a A b B rfl)

include h0 in
theorem equal_good (h1 : v 1 = true) {pos : Nat} {A B : List Pin} {y : Bit} (hA : ∀ p ∈ A, p.Ok v (W.side s))
    (hB : ∀ p ∈ B, p.Ok v (W.side s)) (len : A.length = B.length)
    (h : bit (W.side s) y = decide (number (W.side s) (A.map Prod.fst) = number (W.side s) (B.map Prod.fst)))
    (block : Block v W pos (equal s pos A B y)) : ∀ nd ∈ equal s pos A B y, nd.Good v W := by
  obtain ⟨b₁, b₂⟩ := block.append
  obtain ⟨g, ok, val⟩ := equals_good h0 hA hB len b₁
  simp only [equal, List.mem_append]
  rintro nd (h' | h')
  · exact g nd h'
  · exact reduce_good h0 (by decide) (by simp [luts]) (e := true) (by simp) (by simp [Bool.and_assoc]) h1 (by decide) ok (h.trans val.symm) b₂ nd h'

/-! ## Shifts -/

/-- Bit `i` of a word. -/
def bitOf (W : World) (I : List Item) (i : Nat) : Bool := I[i]?.elim false (·.mean W)

/-- Bit `i` of a word that is shifted by `n`. -/
def shifted (left : Bool) (A : Nat → Bool) (n i : Nat) : Bool := if left then n ≤ i && A (i - n) else A (i + n)

/-- One stage of a shifter: by `d` if `c` is 1. -/
def stage (s : Side) (left : Bool) (d : Nat) (c : Pin) (I : List Item) : (i pos : Nat) → List Item → List Node × List Item
  | i, p, a :: l =>
    let b : Item := if left && i < d then ⟨0, fun _ => false⟩ else (I[if left then i - d else i + d]?).getD ⟨0, fun _ => false⟩
    let m := fun W => if bit (W.side s) c.1 then b.mean W else a.mean W
    (fun r => (inner m (code MUX a.pos b.pos c.2 0) :: r.1, ⟨p, m⟩ :: r.2)) (stage s left d c I (i + 1) p.succ l)
  | _, _, [] => ([], [])

/-- All stages, from the one that shifts by `d`. -/
def shifter (s : Side) (left : Bool) : (d pos : Nat) → List Pin → List Item → List Node × List Item
  | d, p, c :: C, I => (fun r => (fun r' => (r.1 ++ r'.1, r'.2)) (shifter s left (2 * d) (p.add r.1.length) C r.2)) (stage s left d c I 0 p I)
  | _, _, [], I => ([], I)

def shift (s : Side) (left : Bool) (pos : Nat) (A C : List Pin) (Y : List Bit) : List Node :=
  (fun r => r.1 ++ (r.2.zip Y).map fun p => out s p.2 (code BUF p.1.pos 0 0 0)) (shifter s left 1 pos C (pinItems s A))

include h0 in
theorem stage_good {left : Bool} {d i pos : Nat} {c : Pin} (hc : c.Ok v (W.side s)) {I l : List Item} (hI : ∀ a ∈ I, a.Ok v W)
    (hl : l = I.drop i) (block : Block v W pos (stage s left d c I i pos l).1) :
    (∀ nd ∈ (stage s left d c I i pos l).1, nd.Good v W) ∧ (∀ a ∈ (stage s left d c I i pos l).2, a.Ok v W) ∧
      (stage s left d c I i pos l).2.length = l.length ∧
      ∀ k (h : k < (stage s left d c I i pos l).2.length), (stage s left d c I i pos l).2[k].mean W =
        shifted left (bitOf W I) (if bit (W.side s) c.1 then d else 0) (i + k) := by
  fun_induction stage s left d c I i pos l with
  | case1 i p a l b m ih =>
    obtain ⟨here, lt, block⟩ := block.cons
    have ha : I[i]? = some a := by
      have := congrArg (·[0]?) hl
      rw [List.getElem?_drop] at this
      simpa using this.symm
    obtain ⟨g, ok, len, val⟩ := ih (by rw [← List.tail_drop, ← hl]; rfl) block
    have hb : b.Ok v W ∧ b.mean W = shifted left (bitOf W I) d i := by
      have zero : (⟨0, fun _ => false⟩ : Item).Ok v W := ⟨h0, by decide⟩
      have get : ∀ j, (I[j]?.getD ⟨0, fun _ => false⟩).Ok v W ∧ (I[j]?.getD ⟨0, fun _ => false⟩).mean W = bitOf W I j := fun j => by
        unfold bitOf
        cases h : I[j]? with
        | none => exact ⟨zero, rfl⟩
        | some x => exact ⟨hI x (List.mem_of_getElem? h), rfl⟩
      simp only [b, shifted]
      cases left <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_true, ite_false, decide_eq_true_eq]
      · exact get _
      · split
        · next h => exact ⟨zero, by simp [Nat.not_le.mpr h]⟩
        · next h => simpa [Nat.not_lt.mp h] using get _
    have ok_a := hI a (List.mem_of_getElem? ha)
    refine ⟨?_, ?_, by simp [len], ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      refine ⟨inner_good ?_, g⟩
      rw [gate_code (by decide) ok_a.2 hb.1.2 hc.2 (by decide), ok_a.1, hb.1.1, hc.1]
      simp [luts, m]
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨here, lt⟩, ok⟩
    · intro k hk
      rcases k with _ | k
      · simp only [List.getElem_cons_zero, m, hb.2, Nat.add_zero]
        split <;> cases left <;> simp [shifted, bitOf, ha]
      · rw [List.getElem_cons_succ, val k (by simpa using hk), show i + 1 + k = i + (k + 1) by omega]
  | case2 => simp

include h0 in
theorem shifter_good {left : Bool} {d pos : Nat} {C : List Pin} (hC : ∀ p ∈ C, p.Ok v (W.side s)) {I : List Item} (hI : ∀ i ∈ I, i.Ok v W)
    (block : Block v W pos (shifter s left d pos C I).1) :
    (∀ nd ∈ (shifter s left d pos C I).1, nd.Good v W) ∧ (∀ i ∈ (shifter s left d pos C I).2, i.Ok v W) ∧
      (shifter s left d pos C I).2.length = I.length ∧
      ∀ k < I.length, bitOf W (shifter s left d pos C I).2 k =
        shifted left (bitOf W I) (d * number (W.side s) (C.map Prod.fst)) k := by
  fun_induction shifter s left d pos C I with
  | case1 d p c C I ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hC
    obtain ⟨b₁, b₂⟩ := block.append
    obtain ⟨g, ok, len, val⟩ := stage_good h0 hC.1 hI (i := 0) (l := I) (by simp) b₁
    obtain ⟨g', ok', len', val'⟩ := ih hC.2 ok b₂
    refine ⟨by simpa [or_imp, forall_and] using ⟨g, g'⟩, ok', len'.trans len, fun k hk => ?_⟩
    have one : ∀ j < I.length, bitOf W (stage s left d c I 0 p I).2 j = shifted left (bitOf W I) (if bit (W.side s) c.1 then d else 0) j :=
      fun j hj => by
        have := val j (by rwa [len])
        rw [Nat.zero_add] at this
        rw [← this, bitOf, List.getElem?_eq_getElem (by rwa [len])]
        rfl
    have none : ∀ (J : List Item) j, J.length ≤ j → bitOf W J j = false := fun J j hj => by simp [bitOf, hj]
    rw [val' k (by rwa [len])]
    have e : d * number (W.side s) ((c :: C).map Prod.fst) = 2 * d * number (W.side s) (C.map Prod.fst) + if bit (W.side s) c.1 then d else 0 := by
      rw [List.map_cons, number, Nat.mul_add, Nat.add_comm, Nat.mul_left_comm d 2, Nat.mul_assoc]
      cases bit (W.side s) c.1 <;> simp
    rw [e]
    generalize 2 * d * number (W.side s) (C.map Prod.fst) = n
    generalize (if bit (W.side s) c.1 then d else 0) = m at one
    cases left <;> simp only [shifted, Bool.false_eq_true, ite_true, ite_false] at one ⊢
    · by_cases h : k + n < I.length
      · rw [one _ h, Nat.add_assoc]
      · rw [none _ _ (by omega), none _ _ (by omega)]
    · by_cases h : n ≤ k
      · rw [one _ (by omega)]
        simp only [h, decide_true, Bool.true_and, Nat.sub_sub]
        congr 2
        simp only [eq_iff_iff]
        omega
      · simp [h, show ¬ n + m ≤ k by omega]
  | case2 d p I => exact ⟨by simp, hI, rfl, fun k hk => by cases left <;> simp [shifted, number]⟩

include h0 in
theorem shift_good {left : Bool} {pos : Nat} {A C : List Pin} {Y : List Bit} (hA : ∀ p ∈ A, p.Ok v (W.side s)) (hC : ∀ p ∈ C, p.Ok v (W.side s))
    (len : A.length = Y.length) (h : ∀ i (h : i < Y.length), bit (W.side s) Y[i] =
      shifted left (fun j => bit (W.side s) ((A.map Prod.fst).getD j .zero)) (number (W.side s) (C.map Prod.fst)) i)
    (block : Block v W pos (shift s left pos A C Y)) : ∀ nd ∈ shift s left pos A C Y, nd.Good v W := by
  obtain ⟨g, ok, len', val⟩ := shifter_good h0 hC (pinItems_ok hA) block.append.1
  have e : bitOf W (pinItems s A) = fun j => bit (W.side s) ((A.map Prod.fst).getD j .zero) := by
    funext j
    by_cases h : j < A.length <;> simp [bitOf, pinItems, h, bit]
  simp only [shift, List.mem_append, List.mem_map]
  rintro nd (h' | ⟨⟨i, y⟩, h', rfl⟩)
  · exact g nd h'
  · obtain ⟨k, hk, e'⟩ := List.mem_iff_getElem.mp h'
    rw [List.getElem_zip, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rw [List.length_zip] at hk
    have oki := ok _ (List.getElem_mem (show k < _ by omega))
    have := val k (by simp [pinItems]; omega)
    rw [bitOf, List.getElem?_eq_getElem (by omega), Nat.one_mul, e, ← h k (by omega)] at this
    refine out_good ?_
    rw [gate_code (by decide) oki.2 (by decide) (by decide) (by decide), oki.1, ← this]
    simp [luts]

end

end Graphiti.AtomicActions.Ecp5
