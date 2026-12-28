/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Model

/-!
# The check of a mapped netlist

A mapped netlist is right if its outputs are those of the proved one, for the same inputs.  The proof goes from cycle to cycle.  It assumes
that at the start of a cycle

- each register of the mapped netlist has the value of a register of the proved one, perhaps negated, or a constant (`links`), and
- each small memory has the contents of some columns and 16 rows of a memory of the proved netlist (`Ram`).

From this it finds nodes with equal values, until the outputs and the next values of the registers and memories are among them (`Chain`).
All this is untrusted data that someone else has found: the theorem `equivalent` asks for checks that compute.
-/

namespace Graphiti.AtomicActions.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Lowering

/-! ## Small memories -/

/-- The wires of a memory `dpr16x4`. -/
structure Dpr where
  init : Nat
  wre : Bit
  (wad di rad out : List Bit)

def dpr? : Cell → Option Dpr
  | .dpr16x4 init _ wre wad di rad out => some ⟨init, wre, wad, di, rad, out⟩
  | _ => none

/-- `m t` are the contents in cycle `t`. -/
def Dpr.Shows (env : NetEnv) (d : Dpr) (m : Nat → Nat → Nat → Bool) : Prop := ∀ t, ∀ a < 16, ∀ k < 4, let v := bit (env t)
  let b := fun l : List Bit => v (l.getD k .zero)
  m 0 a k = d.init.testBit (4 * a + k) ∧
  m (t + 1) a k = (if v d.wre ∧ number (env t) d.wad = a then b d.di else m t a k) ∧
  (number (env t) d.rad = a → b d.out = m t a k)

/-- What a small memory is: columns `4 * col` to `4 * col + 3` and rows `16 * row` to `16 * row + 15` of the memory that is cell `i`,
for its read port `port`.  Then the places of nodes: the read address, the write address, the write data, the write enable, and what
the port reads in these columns. -/
structure Ram where
  (i port row col : Nat)
  (ra wa wd en : Nat)
  reads : List Nat
  /-- When the outputs are needed: see `Chain`. -/
  phase : Nat

/-- The memory of the proved netlist has a form for which this is right. -/
def Ram.fits (r : Ram) (d : Dpr) : CellSpec → Bool
  | .mem w size 0 abits ib [wp] _ =>
    size.beq ((2).pow abits) && wp.addrBits.length.beq abits && wp.dataBits.length.beq w && wp.enBits.length.beq w &&
      (wp.enBits.all fun b => decide (b = wp.enBits.getD 0 .zero)) && (ib.all fun b => !b.2.2) && d.init.beq 0 &&
      d.wad.length.beq 4 && d.rad.length.beq 4 && r.port.blt 16 && r.row.blt 256 && w.ble 256 && r.reads.length.ble 4
  | _ => false

def width : CellSpec → Nat
  | .mem w .. => w
  | _ => 0

/-- The memory shows the same as its part of the memory of the proved netlist. -/
def Ram.Same (r : Ram) (c : CellSpec) (M : Mems) (m : Nat → Nat → Bool) : Prop :=
  ∀ a < 16, ∀ k < 4, 4 * r.col + k < width c → m a k = bitsOf M c (16 * r.row + a) (4 * r.col + k)

/-- Node `n` has the name `id`, and wire `b` has its value. -/
def agree (Q PM R : Nat) (b : Bit) (n id : Nat) : Bool :=
  pinOk Q .mapped PM b && (slot 48 Q n).beq ((4).mul id) && (rep R (place PM b)).beq (rep R n)

/-- All four wires agree with the nodes from `n`. -/
def agree4 (Q PM R : Nat) (l : List Bit) (n : Nat) (id : Nat → Nat) : Bool :=
  [0, 1, 2, 3].all fun k => agree Q PM R (l.getD k .zero) (n.add k) (id k)

/-- The outputs of a memory have the values of the nodes `l`.  Node 0 stands for an output that is not used. -/
def addReads (Q PM w : Nat) (r : Ram) : (k : Nat) → List (Bit × Nat) → Nat → Option Nat
  | _, [], R => some R
  | k, (b, n) :: l, R =>
    bif n.beq 0 then addReads Q PM w r k.succ l R else
    bif pinOk Q .mapped PM b && (slot 48 Q n).beq ((4).mul (memId r.i 0 r.port r.row (((4).mul r.col).add k))) && (((4).mul r.col).add k).blt w &&
      (slot 24 R (place PM b)).beq 0 && n.blt 1048576
    then addReads Q PM w r k.succ l (add 24 R (place PM b) ((2).mul n).succ) else none

/-- All memories of a phase whose read addresses agree. -/
def addRams (gold : YosysModule) (Q PM phase : Nat) : List (Dpr × Ram) → Nat → Option Nat
  | [], R => some R
  | (d, r) :: l, R =>
    bif r.phase.beq phase then
      bif agree4 Q PM R d.rad r.ra (memId r.i 1 r.port 0) then
        match addReads Q PM (width (specAt gold r.i)) r 0 (d.out.zip r.reads) R with
        | some R' => addRams gold Q PM phase l R'
        | none => none
      else none
    else addRams gold Q PM phase l R

/-- The memories take the same writes. -/
def writesOk (Q PM R : Nat) (gold : YosysModule) (x : Dpr × Ram) : Bool :=
  (fun d r => agree Q PM R d.wre r.en (memId r.i 4 0 r.row 0) && agree4 Q PM R d.wad r.wa (memId r.i 2 0 0) &&
    [0, 1, 2, 3].all fun k => ((width (specAt gold r.i)).ble (((4).mul r.col).add k)) ||
      agree Q PM R (d.di.getD k .zero) (r.wd.add k) (memId r.i 3 0 0 (((4).mul r.col).add k))) x.1 x.2

section

variable {v : Nat → Val} {W : Nat → World} {G Q PM R t : Nat} (m : Model v W G Q) (hR : Reps (v t) R)

include m hR

theorem agree_ok {b : Bit} {n i f p r c : Nat} (h : agree Q PM R b n (memId i f p r c) = true) (hf : f < 8) (hp : p < 16) (hr : r < 256) (hc : c < 256) :
    bit (W t).mapped b = (W t).mem i f p r c := by
  simp only [agree, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨hb, hn⟩, e⟩ := h
  have hn : slot 48 Q n / 4 = memId i f p r c := by rw [hn]; exact Nat.mul_div_cancel_left _ (by decide)
  have name := m.named t n (by rw [hn]; exact memId_ne)
  rw [hn, named_memId hf hp hr hc] at name
  rw [← name, hR n, ← e, ← hR]
  exact ((m.pin hb t).1).symm

theorem agree4_ok {l : List Bit} {n : Nat} {id : Nat → Nat} {f : Nat → Bool} (h : agree4 Q PM R l n id = true)
    (hf : ∀ k < 4, agree Q PM R (l.getD k .zero) (n.add k) (id k) = true → bit (W t).mapped (l.getD k .zero) = f k) :
    ∀ k < 4, bit (W t).mapped (l.getD k .zero) = f k := by
  simp only [agree4, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  intro k hk
  refine hf k hk ?_
  rcases k with _ | _ | _ | _ | k
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2
  · omega

theorem addReads_ok {r : Ram} {c : CellSpec} {l : List (Bit × Nat)} {k R' : Nat} (h : addReads Q PM (width c) r k l R = some R')
    (hw : width c ≤ 256) (hp : r.port < 16) (hr : r.row < 256)
    (val : ∀ j b n, l[j]? = some (b, n) → 4 * r.col + (k + j) < width c → bit (W t).mapped b = (W t).mem r.i 0 r.port r.row (4 * r.col + (k + j))) :
    Reps (v t) R' := by
  induction l generalizing k R with
  | nil => simp_all [addReads]
  | cons x l ih =>
    obtain ⟨b, n⟩ := x
    have rest : ∀ j b n, l[j]? = some (b, n) → 4 * r.col + (k.succ + j) < width c →
        bit (W t).mapped b = (W t).mem r.i 0 r.port r.row (4 * r.col + (k.succ + j)) := fun j b n h => by
      rw [show k.succ + j = k + (j + 1) by omega]
      exact val (j + 1) b n (by simpa using h)
    simp only [addReads, cond_eq_ite] at h
    split at h
    · exact ih hR h rest
    · split at h
      · next ok =>
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at ok
        obtain ⟨⟨⟨⟨hb, hn⟩, small⟩, free⟩, lt⟩ := ok
        have small : 4 * r.col + k < width c := small
        have hn : slot 48 Q n / 4 = memId r.i 0 r.port r.row (4 * r.col + k) := by rw [hn]; exact Nat.mul_div_cancel_left _ (by decide)
        have name := m.named t n (by rw [hn]; exact memId_ne)
        rw [hn, named_memId (by decide) hp hr (by omega)] at name
        refine ih (hR.add free (show 2 * n < _ by omega) ?_) h rest
        refine Eq.trans ?_ lit_two_mul.symm
        rw [name]
        exact (m.pin hb t).1.trans (val 0 b n rfl small)
      · simp at h

end

/-! ### One cycle -/

theorem number_low {σ σ' : Nat → Bool} {l l' : List Bit} (len : l'.length = 4)
    (h : ∀ k < 4, bit σ' (l'.getD k .zero) = bit σ (l.getD k .zero)) : number σ' l' = number σ l % 16 := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [show 16 = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, number_testBit, number_testBit]
  by_cases hk : k < 4
  · rw [h k hk]
    simp [hk]
  · simp [hk, List.getElem?_eq_none (show l'.length ≤ k by omega), bit]

structure Fits (r : Ram) (d : Dpr) (c : CellSpec) (w abits : Nat) (ib : List (Nat × Nat × Bool)) (wp : MemWrPort) (rps : List MemRdPort) : Prop where
  form : c = .mem w (2 ^ abits) 0 abits ib [wp] rps
  addr : wp.addrBits.length = abits
  data : wp.dataBits.length = w
  en : wp.enBits.length = w
  same : ∀ b ∈ wp.enBits, b = wp.enBits.getD 0 .zero
  zero : ∀ b ∈ ib, b.2.2 = false
  init : d.init = 0
  wad : d.wad.length = 4
  rad : d.rad.length = 4
  port : r.port < 16
  row : r.row < 256
  small : w ≤ 256
  reads : r.reads.length ≤ 4

theorem Ram.fits_ok {r : Ram} {d : Dpr} {c : CellSpec} (h : r.fits d c = true) : ∃ w abits ib wp rps, Fits r d c w abits ib wp rps := by
  unfold Ram.fits at h
  split at h
  · next w size abits ib wp rps =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨size, addr⟩, data⟩, en⟩, same⟩, zero⟩, init⟩, wad⟩, rad⟩, port⟩, row⟩, small⟩, reads⟩ := h
    exact ⟨w, abits, ib, wp, rps, by rw [size]; rfl, addr, data, en, same, zero, init, wad, rad, port, row, small, reads⟩
  · simp at h

section

variable {gold : YosysModule} {env : NetEnv} {inp : String → (w : Nat) → BVSignal w} {v : Nat → Val} {G Q PM R t : Nat}
  (m : Model v (fun t => world gold (exec gold inp t) (env t)) G Q)

include m in
theorem addRams_ok {D : Dpr → Nat → Nat → Nat → Bool} {l : List (Dpr × Ram)} (hR : Reps (v t) R)
    (fits : ∀ x ∈ l, x.2.fits x.1 (specAt gold x.2.i) = true) (shows : ∀ x ∈ l, x.1.Shows env (D x.1))
    (same : ∀ x ∈ l, x.2.Same (specAt gold x.2.i) (exec gold inp t).2 (D x.1 t)) {phase R' : Nat}
    (h : addRams gold Q PM phase l R = some R') : Reps (v t) R' := by
  induction l generalizing R with
  | nil => simp_all [addRams]
  | cons x l ih =>
    obtain ⟨d, r⟩ := x
    simp only [List.mem_cons, forall_eq_or_imp] at fits shows same
    have next := fun {R} (hR : Reps (v t) R) => ih hR fits.2 shows.2 same.2
    simp only [addRams, cond_eq_ite] at h
    split at h
    · split at h
      · next ok =>
        split at h
        · next R₁ e =>
          refine next ?_ h
          obtain ⟨w, abits, ib, wp, rps, F⟩ := Ram.fits_ok fits.1
          have form := F.form
          have addr := agree4_ok m hR (f := fun k => (world gold (exec gold inp t) (env t)).mem r.i 1 r.port 0 k) ok fun k hk h =>
            agree_ok m hR h (by decide) F.port (by decide) (by omega)
          simp only [world, form, memBit] at addr
          have num := number_low F.rad addr
          have wide : width (specAt gold r.i) = w := by rw [form]; rfl
          refine addReads_ok m hR e (wide ▸ F.small) F.port F.row fun j b n hj hw => ?_
          have hj' := (List.getElem?_zip_eq_some.mp hj)
          have hj4 : j < 4 := (List.getElem?_eq_some_iff.mp hj'.2).1.trans_le F.reads
          have read : bit (env t) (d.out.getD j .zero) = _ := ((shows.1 t (number (env t) d.rad) (by rw [num]; omega) j hj4).2.2 rfl)
          rw [same.1 _ (by rw [num]; omega) j hj4 (by simpa using hw), num] at read
          have hb : d.out.getD j .zero = b := by
            simp [hj'.1]
          rw [hb] at read
          simpa [world, form, memBit] using read
        · simp at h
      · simp at h
    · exact next hR h

include m in
/-- The data count only if there is a write. -/
theorem writes_same {D : Nat → Nat → Nat → Bool} {d : Dpr} {r : Ram} (hR : Reps (v t) R) (fits : r.fits d (specAt gold r.i) = true)
    (shows : d.Shows env D) (same : r.Same (specAt gold r.i) (exec gold inp t).2 (D t)) (en : agree Q PM R d.wre r.en (memId r.i 4 0 r.row 0) = true)
    (wad : agree4 Q PM R d.wad r.wa (memId r.i 2 0 0) = true)
    (di : ∀ k < 4, 4 * r.col + k < width (specAt gold r.i) → bit (env t) d.wre = true →
      bit (env t) (d.di.getD k .zero) = (world gold (exec gold inp t) (env t)).mem r.i 3 0 0 (4 * r.col + k)) :
    r.Same (specAt gold r.i) (exec gold inp (t + 1)).2 (D (t + 1)) := by
  obtain ⟨w, abits, ib, wp, rps, F⟩ := Ram.fits_ok fits
  have form := F.form
  have wide : width (specAt gold r.i) = w := by rw [form]; rfl
  have en := agree_ok m hR en (by decide) (by decide) F.row (by decide)
  have wad := agree4_ok m hR (f := fun k => (world gold (exec gold inp t) (env t)).mem r.i 2 0 0 k) wad fun k hk h =>
    agree_ok m hR h (by decide) (by decide) (by decide) (by omega)
  simp only [wide, world, form, memBit] at di
  simp only [world, form, memBit] at en wad
  have num := number_low F.wad wad
  intro a ha k hk hw
  rw [wide] at hw
  have old := same a ha k hk (by rwa [wide])
  rw [((shows t a ha k hk).2.1)]
  simp only [form, bitsOf] at old ⊢
  have e : (exec gold inp (t + 1)).2 = writes (exec gold inp t).1 (exec gold inp t).2 := rfl
  rw [e, old, num]
  have di := di k hk hw
  have wa : (evalBitsW (fun _ => (exec gold inp t).1) 0 abits wp.addrBits).toNat = number (exec gold inp t).1 wp.addrBits :=
    word_number (env := fun _ => (exec gold inp t).1) F.addr.symm
  have wd := word_bit (env := fun _ => (exec gold inp t).1) (t := 0) (i := 4 * r.col + k) F.data.symm
  have we := word_bit (env := fun _ => (exec gold inp t).1) (t := 0) (i := 4 * r.col + k) F.en.symm
  have all : wp.enBits.getD (4 * r.col + k) .zero = wp.enBits.getD 0 .zero := by
    rw [List.getD_eq_getElem _ _ (by rw [F.en]; exact hw)]
    exact F.same _ (List.getElem_mem _)
  have lt := number_lt (σ := (exec gold inp t).1) (l := wp.addrBits)
  rw [F.addr] at lt
  rw [all] at we
  simp only [writes, dite_true, applyMemWrites, memWritePort, wa]
  generalize number (exec gold inp t).1 wp.addrBits = n at *
  by_cases hn : 16 * r.row + a = n
  · have : n / 16 = r.row ∧ n % 16 = a := by omega
    simp only [this, beq_self_eq_true, Bool.and_true] at en
    rw [if_pos (c := 0 ≤ _ ∧ _ < _ ∧ _) ⟨Nat.zero_le _, by omega, hn⟩]
    simp only [applyBitMask, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, wd, we, en, this, hw, and_true, decide_true, Bool.true_and]
    rw [en] at di
    cases e : bit (exec gold inp t).1 (wp.enBits.getD 0 .zero) <;> simp_all
  · rw [if_neg (c := 0 ≤ _ ∧ _ < _ ∧ _) fun h => hn h.2.2, if_neg]
    rintro ⟨h₁, h₂⟩
    rw [en, Bool.and_eq_true, beq_iff_eq] at h₁
    omega

include m in
theorem writes_ok {D : Nat → Nat → Nat → Bool} {d : Dpr} {r : Ram} (hR : Reps (v t) R) (fits : r.fits d (specAt gold r.i) = true)
    (shows : d.Shows env D) (same : r.Same (specAt gold r.i) (exec gold inp t).2 (D t)) (h : writesOk Q PM R gold (d, r) = true) :
    r.Same (specAt gold r.i) (exec gold inp (t + 1)).2 (D (t + 1)) := by
  simp only [writesOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
  obtain ⟨w, _, _, _, _, F⟩ := Ram.fits_ok fits
  have := F.small
  have wide : width (specAt gold r.i) = w := by rw [F.form]; rfl
  refine writes_same m hR fits shows same h.1.1 h.1.2 fun k hk hw _ => ?_
  exact agree_ok m hR ((h.2 k (by simp; omega)).resolve_left (by show ¬ _ ≤ 4 * r.col + k; omega)) (by decide) (by decide) (by decide)
    (show 4 * r.col + k < 256 by omega)

end

end Graphiti.AtomicActions.Ecp5
