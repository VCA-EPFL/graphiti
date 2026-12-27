/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Check
import Graphiti.Projects.AtomicActions.Lowering.Contract

/-!
# A mapped netlist does what the proved netlist does

`equivalent` is the theorem: if the checks of `Checked` hold, each execution of the mapped netlist has an execution of the proved netlist
with the same values on all ports, in every cycle.
-/

namespace Graphiti.AtomicActions.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Lowering Module

/-! ## The start of a cycle -/

/-- Replace the first node of each pair by the second literal. -/
def addPairs : List (Nat × Lit) → Nat → Option Nat
  | [], R => some R
  | (n, l) :: rest, R => bif ((slot 24 R n).beq 0).and (l.blt 16777215) then addPairs rest (add 24 R n l.succ) else none

theorem addPairs_ok {v : Val} {l : List (Nat × Lit)} {R R' : Nat} (hR : Reps v R) (h : ∀ x ∈ l, v x.1 = lit v x.2)
    (e : addPairs l R = some R') : Reps v R' := by
  induction l generalizing R with
  | nil => simp_all [addPairs]
  | cons x l ih =>
    simp only [addPairs, cond_eq_ite] at e
    split at e
    · next ok =>
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at ok
      exact ih (hR.add ok.1 ok.2 (h _ (.head _))) (fun x hx => h x (.tail _ hx)) e
    · simp at e

theorem reps_zero {v : Val} : Reps v 0 := fun n => by simp [rep, slot_zero, lit_two_mul]

/-- The wires of input ports in both netlists. -/
def inputPairs (gold : YosysModule) (mapped : Netlist) : List (Bit × Bit) :=
  gold.inputPorts.flatMap fun p => p.bits.zip (mapped.shell.portBits p.name)

/-- What is known at the start of a cycle. -/
def known (gold : YosysModule) (mapped : Netlist) (PG PM : Nat) (links : List (Nat × Lit)) : List (Nat × Lit) :=
  (1, 1) :: (inputPairs gold mapped).map (fun x => (place PM x.2, (2).mul (place PG x.1))) ++ links

/-- A register and what it is in the proved netlist: they start with the same value, and have the same next value. -/
def linkOk (Q R : Nat) (x : Nat × Lit) : Bool :=
  (fun k => (2).ble k && bif (x.2.div 2).beq 0 then (k.beq 3 == (x.2.mod 2).beq 1) && (rep R x.1.succ).beq x.2 else
    (fun k' => (2).ble k' && (k.beq 3 == (k'.beq 3 ^^ (x.2.mod 2).beq 1)) && (rep R x.1.succ).beq ((rep R (x.2.div 2).succ).xor (x.2.mod 2)))
      ((slot 48 Q (x.2.div 2)).mod 4)) ((slot 48 Q x.1).mod 4)

/-- The ports have the same names and widths, and the same values. -/
def portsOk (gold : YosysModule) (mapped : Netlist) (PG PM Q R : Nat) : Bool :=
  (mapped.ports.all fun q => gold.ports.any fun p => p.name == q.name) && gold.ports.all fun p =>
    decide (gold.portBits p.name = p.bits) && p.bits.length.beq (mapped.shell.portBits p.name).length &&
      (p.bits.zip (mapped.shell.portBits p.name)).all fun x =>
        pinOk Q .gold PG x.1 && pinOk Q .mapped PM x.2 && (rep R (place PG x.1)).beq (rep R (place PM x.2))

/-- The wires that are 1 at the start. -/
def startMask : List (Nat × Bool) → Nat → Option Nat
  | [], A => some A
  | (n, b) :: l, A => bif (slot 1 A n).beq 0 then startMask l (bif b then add 1 A n 1 else A) else none

/-- From what is known at the start of a cycle to what is needed at its end. -/
inductive Chain (gold : YosysModule) (G Q PM : Nat) (rams : List (Dpr × Ram)) : (R R' : Nat) → Prop where
  | done {R} : Chain gold G Q PM rams R R
  | sweep {R R' R''} (l : List Step) (e : sweep leafTables G l R = some R') (rest : Chain gold G Q PM rams R' R'') : Chain gold G Q PM rams R R''
  | reads {R R' R''} (phase : Nat) (e : addRams gold Q PM phase rams R = some R') (rest : Chain gold G Q PM rams R' R'') : Chain gold G Q PM rams R R''

/-- The small memories, each with what it is. -/
def Netlist.withRams (m : Netlist) (rams : List Ram) : List (Dpr × Ram) := (m.cells.filterMap dpr?).zip rams

def fitsAt (gold : YosysModule) (x : Dpr × Ram) : Bool := x.2.fits x.1 (specAt gold x.2.i)

/-- All checks. -/
structure Checked (gold : YosysModule) (mapped : Netlist) (more : List Ins) (PG PM A G Q R₀ R : Nat) (links : List (Nat × Lit)) (rams : List Ram) : Prop where
  start : startMask gold.inits 0 = some A
  packed : rows (nodes gold mapped PG PM A more) 0 0 0 0 0 0 = some (G, Q)
  pins : pinsOk? gold mapped PG PM Q = true
  fits : (mapped.withRams rams).all (fitsAt gold) = true
  known : addPairs (known gold mapped PG PM links) 0 = some R₀
  chain : Chain gold G Q PM (mapped.withRams rams) R₀ R
  links : links.all (linkOk Q R) = true
  writes : (mapped.withRams rams).all (writesOk Q PM R gold) = true
  ports : portsOk gold mapped PG PM Q R = true

theorem startMask_ok {l : List (Nat × Bool)} {A A' : Nat} (h : startMask l A = some A') (n : Nat) :
    (slot 1 A' n).beq 1 = ((slot 1 A n).beq 1 || l.any fun p => p.1 == n && p.2) := by
  induction l generalizing A with
  | nil => simp_all [startMask]
  | cons p l ih =>
    simp only [startMask, cond_eq_ite] at h
    split at h
    · next free =>
      rw [ih h, List.any_cons, ← Bool.or_assoc]
      congr 1
      cases hp : p.2
      · simp
      · rw [if_pos rfl, slot_add (by decide) (Nat.beq_eq.mp free)]
        by_cases e : n = p.1
        · simp [e]
        · simp [e, Ne.symm e]
    · simp at h

theorem start_ok {gold : YosysModule} {A : Nat} (h : startMask gold.inits 0 = some A) (wf : gold.wellFormed = true) (n : Nat) :
    initNets gold n = (slot 1 A n).beq 1 := by
  simp only [YosysModule.wellFormed, Bool.and_eq_true, pairwiseB_iff] at wf
  have distinct := wf.2
  rw [startMask_ok h, slot_zero, initNets]
  generalize gold.inits = l at distinct
  clear h wf
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.pairwise_cons] at distinct
    by_cases e : p.1 = n
    · have : (l.any fun q => q.1 == n && q.2) = false := by
        simp only [List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
        rintro q hq rfl
        simpa [e] using distinct.1 q hq
      simp [e, this]
    · have := ih distinct.2
      simp only [List.find?_cons, List.any_cons, beq_eq_false_iff_ne.mpr e, this, Bool.false_and, Bool.false_or]

theorem dpr_shows {env : NetEnv} {mapped : Netlist} (h : mapped.valid env) :
    ∀ d : Dpr, ∃ m, d ∈ mapped.cells.filterMap dpr? → d.Shows env m := by
  intro d
  by_cases hd : d ∈ mapped.cells.filterMap dpr?
  · obtain ⟨c, hc, e⟩ := List.mem_filterMap.mp hd
    have := h c hc
    cases c with
    | dpr16x4 init wck wre wad di rad out =>
      obtain rfl : _ = d := by simpa [dpr?] using e
      obtain ⟨m, hm⟩ := this
      refine ⟨m, fun _ t a ha k hk => ?_⟩
      simpa only [evalBit_eq_bit, number_eq] using hm t a ha k hk
    | _ => simp [dpr?] at e
  · exact ⟨fun _ _ _ => false, fun h => absurd h hd⟩

section

variable {gold : YosysModule} {mapped : Netlist} {PG PM A G Q R₀ R : Nat} {links : List (Nat × Lit)} {rams : List Ram} {more : List Ins} {env : NetEnv}
  {inp : String → (w : Nat) → BVSignal w} {v : Nat → Val} (m : Model v (fun t => world gold (exec gold inp t) (env t)) G Q)

theorem chain_ok {W : Nat → World} (m : Model v W G Q) {l : List (Dpr × Ram)} {t : Nat}
    (reads : ∀ {R R' phase}, Reps (v t) R → addRams gold Q PM phase l R = some R' → Reps (v t) R')
    (h : Chain gold G Q PM l R₀ R) (hR : Reps (v t) R₀) : Reps (v t) R := by
  induction h with
  | done => exact hR
  | sweep l e _ ih => exact ih (sweep_ok (m.zero t) (m.gates t) hR e)
  | reads phase e _ ih => exact ih (reads hR e)

theorem same_start {d : Dpr} {r : Ram} {D : Nat → Nat → Nat → Bool} (fits : r.fits d (specAt gold r.i) = true) (shows : d.Shows env D) :
    r.Same (specAt gold r.i) (exec gold inp 0).2 (D 0) := by
  obtain ⟨w, abits, ib, wp, rps, F⟩ := Ram.fits_ok fits
  intro a ha k hk _
  rw [(shows 0 a ha k hk).1, F.init, F.form, Nat.zero_testBit]
  have : ∀ x w, (memInit 0 w ib x).getLsbD (4 * r.col + k) = false := fun x w => by
    rw [memInit, BitVec.getLsbD_ofFnLE]
    split
    · cases h : ib.find? _ with
      | none => rfl
      | some b => exact F.zero b (List.mem_of_find?_eq_some h)
    · rfl
  exact (this ..).symm

theorem link_step {W : Nat → World} (m : Model v W G Q) {x : Nat × Lit} (h : linkOk Q R x = true) :
    v 0 x.1 = lit (v 0) x.2 ∧ ∀ t, Reps (v t) R → v (t + 1) x.1 = lit (v (t + 1)) x.2 := by
  obtain ⟨p, l⟩ := x
  simp only [linkOk, cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨hp, h⟩ := h
  obtain ⟨first, next⟩ := m.regs p hp
  dsimp only
  rw [first]
  split at h <;> simp only [Bool.and_eq_true, Nat.beq_eq] at h
  · next z =>
    obtain ⟨h₁, h₂⟩ := h
    have h₁ : (slot 48 Q p % 4).beq 3 = (l % 2).beq 1 := beq_iff_eq.mp h₁
    have z : l / 2 = 0 := z
    refine ⟨by rw [h₁, lit, z, m.zero, Bool.false_xor], fun t hR => ?_⟩
    rw [next, hR, show rep R (p + 1) = l from h₂, lit, lit, z, m.zero, m.zero]
  · obtain ⟨⟨hn, h₁⟩, h₂⟩ := h
    have hn := Nat.ble_eq.mp hn
    obtain ⟨first', next'⟩ := m.regs (l / 2) hn
    have h₁ : (slot 48 Q p % 4).beq 3 = ((slot 48 Q (l / 2) % 4).beq 3 ^^ (l % 2).beq 1) := beq_iff_eq.mp h₁
    refine ⟨by rw [h₁, lit, first'], fun t hR => ?_⟩
    rw [next, hR, show rep R (p + 1) = (rep R (l / 2 + 1)).xor (l % 2) from h₂, lit_xor (Nat.mod_lt _ (by decide)), ← hR, lit, next']

/-- **Each execution of the mapped netlist has an execution of the proved one with the same values on all ports.** -/
theorem equivalent (c : Checked gold mapped more PG PM A G Q R₀ R links rams) (wf : gold.wellFormed = true) {env : NetEnv} (h : mapped.valid env) :
    ∃ env', gold.valid env' ∧ ∀ t w n, evalBitsW env' t w (gold.portBits n) = evalBitsW env t w (mapped.shell.portBits n) := by
  let inp : String → (w : Nat) → BVSignal w := fun n w t => evalBitsW env t w (mapped.shell.portBits n)
  obtain ⟨valid, ins⟩ := exec_valid wf inp
  obtain ⟨v, m⟩ := model (pack_of_rows c.packed) c.pins wf inp (start_ok c.start wf) h
  obtain ⟨D, shows⟩ := Classical.axiomOfChoice (dpr_shows h)
  have fits := List.all_eq_true.mp c.fits
  have linked := List.all_eq_true.mp c.links
  have writes := List.all_eq_true.mp c.writes
  have ports := c.ports
  simp only [portsOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, Nat.beq_eq, decide_eq_true_eq] at ports
  obtain ⟨names, ports⟩ := ports
  have shows : ∀ x ∈ mapped.withRams rams, x.1.Shows env (D x.1) := fun x hx => shows x.1 (List.of_mem_zip hx).1
  -- the values of the input ports
  have same_in : ∀ t, ∀ x ∈ inputPairs gold mapped, v t (place PM x.2) = v t (place PG x.1) := by
    intro t x hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨-, len⟩, pins⟩ := ports p (List.mem_of_mem_filter hp)
    obtain ⟨⟨pg, pm⟩, -⟩ := pins x hx
    rw [(m.pin pg t).1, (m.pin pm t).1]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_zip] at hi
    have := congrArg (·.getLsbD i) (ins p hp t)
    simp only [inp] at this
    rw [word_bit rfl, word_bit len, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    rw [List.getElem_zip]
    exact this.symm
  have start : ∀ t, (∀ x ∈ links, v t x.1 = lit (v t) x.2) → Reps (v t) R₀ := by
    refine fun t h => addPairs_ok reps_zero ?_ c.known
    simp only [known, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    rintro _ (rfl | ⟨x, hx, rfl⟩ | hx)
    · simp [lit, m.zero, m.one]
    · exact (same_in t x hx).trans lit_two_mul.symm
    · exact h _ hx
  have cycle : ∀ t, (∀ x ∈ links, v t x.1 = lit (v t) x.2) →
      (∀ x ∈ mapped.withRams rams, x.2.Same (specAt gold x.2.i) (exec gold inp t).2 (D x.1 t)) → Reps (v t) R := fun t h₁ h₂ =>
    chain_ok m (fun hR => addRams_ok m hR fits shows h₂) c.chain (start t h₁)
  have inv : ∀ t, (∀ x ∈ links, v t x.1 = lit (v t) x.2) ∧
      ∀ x ∈ mapped.withRams rams, x.2.Same (specAt gold x.2.i) (exec gold inp t).2 (D x.1 t) := by
    intro t
    induction t with
    | zero => exact ⟨fun x hx => (link_step m (linked x hx)).1, fun x hx => same_start (fits x hx) (shows x hx)⟩
    | succ t ih =>
      have hR := cycle t ih.1 ih.2
      exact ⟨fun x hx => (link_step m (linked x hx)).2 t hR, fun x hx => writes_ok m hR (fits x hx) (shows x hx) (ih.2 x hx) (writes x hx)⟩
  refine ⟨_, valid, fun t w n => ?_⟩
  have hR := cycle t (inv t).1 (inv t).2
  suffices number (exec gold inp t).1 (gold.portBits n) = number (env t) (mapped.shell.portBits n) by
    rw [evalBitsW, evalBitsW, number_eq, number_eq, this]
  cases hp : gold.findPort? n with
  | none =>
    have : mapped.shell.findPort? n = none := by
      simp only [YosysModule.findPort?, List.find?_eq_none, beq_iff_eq] at hp ⊢
      intro q hq e
      obtain ⟨p, hp', e'⟩ := names q hq
      exact hp p hp' (e'.trans e)
    simp only [YosysModule.portBits, hp, this]
    rfl
  | some p =>
    have mem := List.mem_of_find?_eq_some hp
    obtain rfl : p.name = n := by simpa using List.find?_some hp
    obtain ⟨⟨own, len⟩, pins⟩ := ports p mem
    rw [own]
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [number_testBit, number_testBit]
    by_cases hi : i < p.bits.length
    · obtain ⟨⟨pg, pm⟩, e⟩ := pins _ (List.getElem_mem (show i < (p.bits.zip (mapped.shell.portBits p.name)).length by rw [List.length_zip]; omega))
      rw [List.getElem_zip] at pg pm e
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)]
      refine (m.pin pg t).1.symm.trans (Eq.trans ?_ (m.pin pm t).1)
      rw [hR (place PG _), e, ← hR]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

/-! ## In the place of the proved netlist -/

/-- The module `c` looks at the ports of a netlist, and may say something about them.  Here the wires are those of `m`. -/
def Netlist.within (m : Netlist) (c : StringModule NetEnv) : StringModule NetEnv :=
  { c with init_state := fun env => m.valid env ∧ c.init_state env }

/-- **The mapped netlist, seen through its pinout, refines the proved one.** -/
theorem Checked.refines (c : Checked gold mapped more PG PM A G Q R₀ R links rams) (wf : gold.wellFormed = true) {V : Type} (i : Pinout V) :
    mapped.within (circuit mapped.shell i) ⊑_sync circuit gold i :=
  circuit_refines fun _ h =>
    have ⟨env', valid, same⟩ := equivalent c wf h.1
    ⟨env', valid, funext fun t => congrArg i.read (funext fun n => funext fun w => (same t w n).symm)⟩

end

end Graphiti.AtomicActions.Ecp5

#print axioms Graphiti.AtomicActions.Ecp5.equivalent
#print axioms Graphiti.AtomicActions.Ecp5.Checked.refines
