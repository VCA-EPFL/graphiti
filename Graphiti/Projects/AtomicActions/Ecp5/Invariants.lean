/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Equivalent

/-!
# A mapped netlist that uses what holds in each cycle

`Equivalent.lean` knows only equalities of registers at the start of a cycle.  A mapping can use more: that `a` is 1 only if `b` is 1, for example.
Here such a fact is also an equality: **a register is a gate over registers**.  For "`a` only if `b`" the gate is `a' && b`, where `a'` is a copy of `a`
that the proved netlist has for this purpose.  The start of a cycle replaces `a` by the gate, and then each table sees only the values that can occur.
Its end has to show the same for the next values (`Guard`).

The proved netlist can also have input ports that the mapped one does not have.  They may have any values (`free`), also those of a wire of the mapped
netlist (`ties`).  And the data for a memory have to agree only when there is a write (`Mask`).
-/

namespace Graphiti.AtomicActions.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Lowering Module

/-- The register `n` is the gate `z`, whose inputs are registers.  `next` is the same gate for their next values. -/
structure Guard where
  (n z next : Nat)

/-- Is the node a register that starts with 1? -/
def high (Q n : Nat) : Bool := ((slot 48 Q n).mod 4).beq 3

/-- An input of a gate and one of the gate for the next cycle: nothing, or a register and its next value. -/
def follows (Q a b : Nat) : Bool := (a.beq 0 && b.beq 0) || ((2).ble ((slot 48 Q a).mod 4) && b.beq a.succ)

def Guard.ok (G Q R : Nat) (g : Guard) : Bool :=
  (fun c d => (2).ble ((slot 48 Q g.n).mod 4) && !c.beq 0 && !d.beq 0 && (c.mod 65536).beq (d.mod 65536) &&
      follows Q (input c 0) (input d 0) && follows Q (input c 1) (input d 1) && follows Q (input c 2) (input d 2) && follows Q (input c 3) (input d 3) &&
      (high Q g.n == lut (c.mod 65536) (high Q (input c 0)) (high Q (input c 1)) (high Q (input c 2)) (high Q (input c 3))) &&
      (rep R g.n.succ).beq (rep R g.next))
    (slot 104 G g.z) (slot 104 G g.next)

/-- What is replaced at the start of a cycle. -/
def Guard.pair (g : Guard) : Nat × Lit := (g.n, 2 * g.z)

/-- `x` is the gate "write enable and data" of the mapped netlist, and `y` that of the proved one, for one digit. -/
structure Mask where
  (x y : Nat)

/-- The node `n` is `a && b`. -/
def isAnd (G n a b : Nat) : Bool :=
  (fun c => !c.beq 0 && (c.mod 65536).beq 34952 && (input c 0).beq a && (input c 1).beq b) (slot 104 G n)

/-- The node `n` has the name `id`, and `b` is a wire of the mapped netlist. -/
def named (Q PM : Nat) (b : Bit) (n id : Nat) : Bool := pinOk Q .mapped PM b && (slot 48 Q n).beq ((4).mul id)

/-- The memories take the same writes. -/
def writesFit (G Q PM R : Nat) (gold : YosysModule) (masks : List Mask) (x : Dpr × Ram) : Bool :=
  (fun d r => agree Q PM R d.wre r.en (memId r.i 4 0 r.row 0) && agree4 Q PM R d.wad r.wa (memId r.i 2 0 0) &&
    [0, 1, 2, 3].all fun k => ((width (specAt gold r.i)).ble (((4).mul r.col).add k)) ||
      (agree Q PM R (d.di.getD k .zero) (r.wd.add k) (memId r.i 3 0 0 (((4).mul r.col).add k)) ||
        named Q PM (d.di.getD k .zero) (r.wd.add k) (memId r.i 3 0 0 (((4).mul r.col).add k)) && masks.any fun g =>
          isAnd G g.x (place PM d.wre) (place PM (d.di.getD k .zero)) && isAnd G g.y r.en (r.wd.add k) && (rep R g.x).beq (rep R g.y))) x.1 x.2

/-- The input port `x.1` of the proved netlist, of one wire, has the values of the wire `x.2` of the mapped one. -/
def tieOk (gold : YosysModule) (mapped : Netlist) (PG PM Q : Nat) (ties : List (String × Bit)) (x : String × Bit) : Bool :=
  decide (ties.find? (·.1 == x.1) = some x) && (mapped.shell.findPort? x.1).isNone && pinOk Q .mapped PM x.2 && gold.ports.any fun p =>
    p.name == x.1 && decide (p.direction = .input) && decide (gold.portBits p.name = p.bits) && p.bits.length.beq 1 && pinOk Q .gold PG (p.bits.getD 0 .zero)

def tiePair (gold : YosysModule) (PG PM : Nat) (x : String × Bit) : Nat × Lit := (place PG ((gold.portBits x.1).getD 0 .zero), 2 * place PM x.2)

/-- A port is only in the proved netlist, or in both, with the same values. -/
def portOk (gold : YosysModule) (mapped : Netlist) (PG PM Q R : Nat) (p : Port) : Bool :=
  decide (gold.portBits p.name = p.bits) && (((mapped.shell.findPort? p.name).isNone && decide (p.direction = .input)) ||
    p.bits.length.beq (mapped.shell.portBits p.name).length && (p.bits.zip (mapped.shell.portBits p.name)).all fun x =>
      pinOk Q .gold PG x.1 && pinOk Q .mapped PM x.2 && (rep R (place PG x.1)).beq (rep R (place PM x.2)))

/-- All checks. -/
structure Realized (gold : YosysModule) (mapped : Netlist) (more : List Ins) (PG PM A G Q R₀ R : Nat) (links : List (Nat × Lit)) (guards : List Guard)
    (ties : List (String × Bit)) (masks : List Mask) (rams : List Ram) : Prop where
  start : startMask gold.inits 0 = some A
  packed : rows (nodes gold mapped PG PM A more) 0 0 0 0 0 0 = some (G, Q)
  pins : pinsOk? gold mapped PG PM Q = true
  fits : (mapped.withRams rams).all (fitsAt gold) = true
  known : addPairs (known gold mapped PG PM (links ++ guards.map Guard.pair ++ ties.map (tiePair gold PG PM))) 0 = some R₀
  chain : Chain gold G Q PM (mapped.withRams rams) R₀ R
  links : links.all (linkOk Q R) = true
  guards : guards.all (Guard.ok G Q R) = true
  ties : ties.all (tieOk gold mapped PG PM Q ties) = true
  writes : (mapped.withRams rams).all (writesFit G Q PM R gold masks) = true
  names : (mapped.ports.all fun q => gold.ports.any fun p => p.name == q.name) = true
  ports : gold.ports.all (portOk gold mapped PG PM Q R) = true

section

variable {gold : YosysModule} {mapped : Netlist} {PG PM A G Q R₀ R : Nat} {links : List (Nat × Lit)} {guards : List Guard} {ties : List (String × Bit)} {masks : List Mask} {rams : List Ram} {more : List Ins}

theorem follows_ok {v : Nat → Val} {W : Nat → World} (m : Model v W G Q) {a b : Nat} (h : follows Q a b = true) :
    v 0 a = high Q a ∧ ∀ t, v (t + 1) a = v t b := by
  simp only [follows, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨h, rfl⟩
  · have : high Q 0 = (slot 48 Q 0 % 4).beq 3 := rfl
    have := m.regs 0
    grind [m.zero, Nat.beq_eq]
  · exact m.regs a h

theorem guard_step {v : Nat → Val} {W : Nat → World} (m : Model v W G Q) {g : Guard} (h : g.ok G Q R = true) :
    v 0 g.pair.1 = lit (v 0) g.pair.2 ∧ ∀ t, Reps (v t) R → v (t + 1) g.pair.1 = lit (v (t + 1)) g.pair.2 := by
  simp only [Guard.ok, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, beq_iff_eq, ← Bool.not_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hc⟩, hd⟩, e⟩, i0⟩, i1⟩, i2⟩, i3⟩, first⟩, last⟩ := h
  obtain ⟨start, next⟩ := m.regs g.n hn
  have now : ∀ t, v t g.z = _ := fun t => m.gates t g.z hc
  have then_ : ∀ t, v t g.next = _ := fun t => m.gates t g.next hd
  have gate_eq : ∀ w c, gate w c = lut (c.mod 65536) (w (input c 0)) (w (input c 1)) (w (input c 2)) (w (input c 3)) := fun _ _ => rfl
  simp only [gate_eq] at now then_
  simp only [Guard.pair, lit_two_mul]
  refine ⟨?_, fun t hR => ?_⟩
  · rw [now, (follows_ok m i0).1, (follows_ok m i1).1, (follows_ok m i2).1, (follows_ok m i3).1, ← first, start]
    rfl
  · rw [now, (follows_ok m i0).2, (follows_ok m i1).2, (follows_ok m i2).2, (follows_ok m i3).2, e, ← then_, next, hR, last, ← hR]

theorem and_table : ∀ a b c d, lut 34952 a b c d = (a && b) := by decide

theorem and_ok {v : Nat → Val} {W : Nat → World} (m : Model v W G Q) {n a b : Nat} (h : isAnd G n a b = true) (t : Nat) : v t n = (v t a && v t b) := by
  simp only [isAnd, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, ← Bool.not_eq_true] at h
  obtain ⟨⟨⟨h, table⟩, rfl⟩, rfl⟩ := h
  have gate_eq : ∀ w c, gate w c = lut (c.mod 65536) (w (input c 0)) (w (input c 1)) (w (input c 2)) (w (input c 3)) := fun _ _ => rfl
  rw [m.gates t n h, gate_eq, table, and_table]

theorem writes_fit {env : NetEnv} {inp : String → (w : Nat) → BVSignal w} {v : Nat → Val} {t : Nat}
    (m : Model v (fun t => world gold (exec gold inp t) (env t)) G Q) {D : Nat → Nat → Nat → Bool} {d : Dpr} {r : Ram} (hR : Reps (v t) R)
    (fits : r.fits d (specAt gold r.i) = true) (shows : d.Shows env D) (same : r.Same (specAt gold r.i) (exec gold inp t).2 (D t))
    (h : writesFit G Q PM R gold masks (d, r) = true) : r.Same (specAt gold r.i) (exec gold inp (t + 1)).2 (D (t + 1)) := by
  simp only [writesFit, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq, List.any_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨en, wad⟩, di⟩ := h
  obtain ⟨w, _, _, _, _, F⟩ := Ram.fits_ok fits
  have := F.small
  have wide : width (specAt gold r.i) = w := by rw [F.form]; rfl
  refine writes_same m hR fits shows same en wad fun k hk hw on => ?_
  have small : 4 * r.col + k < 256 := by omega
  rcases (di k (by simp; omega)).resolve_left (by show ¬ _ ≤ 4 * r.col + k; omega) with h | ⟨h, g, -, ⟨gx, gy⟩, e⟩
  · exact agree_ok m hR h (by decide) (by decide) (by decide) small
  · simp only [named, Bool.and_eq_true, Nat.beq_eq] at h
    have hn : slot 48 Q (r.wd.add k) / 4 = memId r.i 3 0 0 (4 * r.col + k) := by rw [h.2]; exact Nat.mul_div_cancel_left _ (by decide)
    have name := m.named t (r.wd.add k) (by rw [hn]; exact memId_ne)
    rw [hn, named_memId (by decide) (by decide) (by decide) small] at name
    have on' := agree_ok m hR en (by decide) (by decide) F.row (by decide)
    simp only [agree, Bool.and_eq_true, Nat.beq_eq] at en
    have same := (hR g.x).trans ((congrArg (lit (v t)) e).trans (hR g.y).symm)
    have we := (m.pin en.1.1 t).1.trans on
    rw [and_ok m gx, and_ok m gy, we, hR r.en, ← en.2, ← hR, we, name] at same
    exact (m.pin h.1 t).1.symm.trans (by simpa using same)

/-- **Each execution of the mapped netlist has an execution of the proved one with the same values on all ports that both have.**
The other input ports have the values `free`. -/
theorem realized (c : Realized gold mapped more PG PM A G Q R₀ R links guards ties masks rams) (wf : gold.wellFormed = true) {env : NetEnv} (h : mapped.valid env)
    (free : String → (w : Nat) → BVSignal w) :
    ∃ env', gold.valid env' ∧
      (∀ p ∈ mapped.ports, ∀ t w, evalBitsW env' t w (gold.portBits p.name) = evalBitsW env t w (mapped.shell.portBits p.name)) ∧
      ∀ p ∈ gold.ports, mapped.shell.findPort? p.name = none → p.name ∉ ties.map Prod.fst → ∀ t,
        evalBitsW env' t p.bits.length p.bits = free p.name p.bits.length t := by
  let inp : String → (w : Nat) → BVSignal w := fun n w t =>
    if mapped.shell.findPort? n = none then
      match ties.find? (·.1 == n) with
      | some x => evalBitsW env t w [x.2]
      | none => free n w t
    else evalBitsW env t w (mapped.shell.portBits n)
  obtain ⟨valid, ins⟩ := exec_valid wf inp
  obtain ⟨v, m⟩ := model (pack_of_rows c.packed) c.pins wf inp (start_ok c.start wf) h
  obtain ⟨D, shows⟩ := Classical.axiomOfChoice (dpr_shows h)
  have fits := List.all_eq_true.mp c.fits
  have linked := List.all_eq_true.mp c.links
  have guarded := List.all_eq_true.mp c.guards
  have writes := List.all_eq_true.mp c.writes
  have names := c.names
  have ports := c.ports
  simp only [portOk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, Nat.beq_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at ports names
  have shows : ∀ x ∈ mapped.withRams rams, x.1.Shows env (D x.1) := fun x hx => shows x.1 (List.of_mem_zip hx).1
  have none_bits : ∀ n, mapped.shell.findPort? n = none → mapped.shell.portBits n = [] := fun n hn => by simp only [YosysModule.portBits, hn]; rfl
  -- the values of the input ports
  have same_in : ∀ t, ∀ x ∈ inputPairs gold mapped, v t (place PM x.2) = v t (place PG x.1) := by
    intro t x hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨-, ⟨absent, -⟩ | ⟨len, pins⟩⟩ := ports p (List.mem_of_mem_filter hp)
    · rw [none_bits _ absent] at hx
      simp at hx
    obtain ⟨⟨pg, pm⟩, -⟩ := pins x hx
    have there : mapped.shell.findPort? p.name ≠ none := fun e => by rw [none_bits _ e] at hx; simp at hx
    rw [(m.pin pg t).1, (m.pin pm t).1]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_zip] at hi
    have := congrArg (·.getLsbD i) (ins p hp t)
    simp only [inp, ite_eq_right there] at this
    rw [word_bit rfl, word_bit len, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    rw [List.getElem_zip]
    exact this.symm
  -- and of those that have the values of a wire
  have tied : ∀ x ∈ ties, ∀ t, v t (tiePair gold PG PM x).1 = lit (v t) (tiePair gold PG PM x).2 := by
    intro x hx t
    have ok := List.all_eq_true.mp c.ties x hx
    simp only [tieOk, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, List.any_eq_true, beq_iff_eq, Nat.beq_eq] at ok
    obtain ⟨⟨⟨found, absent⟩, pm⟩, p, hp, ⟨⟨⟨name, dir⟩, own⟩, len⟩, pg⟩ := ok
    have := congrArg (·.getLsbD 0) (ins p (by simp [YosysModule.inputPorts, hp, dir]) t)
    simp only [inp, name, absent, found, ite_true] at this
    rw [word_bit rfl, word_bit len] at this
    simp only [tiePair, lit_two_mul, ← name, own]
    exact (m.pin pg t).1.trans (this.trans (m.pin pm t).1.symm)
  let Known t := ∀ x ∈ links ++ guards.map Guard.pair ++ ties.map (tiePair gold PG PM), v t x.1 = lit (v t) x.2
  have start : ∀ t, Known t → Reps (v t) R₀ := by
    refine fun t h => addPairs_ok reps_zero ?_ c.known
    simp only [known, List.cons_append, List.mem_cons, List.mem_append (s := List.map _ _), List.mem_map (l := inputPairs _ _)]
    rintro _ (rfl | ⟨x, hx, rfl⟩ | hx)
    · simp [lit, m.zero, m.one]
    · exact (same_in t x hx).trans lit_two_mul.symm
    · exact h _ hx
  have cycle : ∀ t, Known t → (∀ x ∈ mapped.withRams rams, x.2.Same (specAt gold x.2.i) (exec gold inp t).2 (D x.1 t)) → Reps (v t) R := fun t h₁ h₂ =>
    chain_ok m (fun hR => addRams_ok m hR fits shows h₂) c.chain (start t h₁)
  have step : ∀ x ∈ links ++ guards.map Guard.pair ++ ties.map (tiePair gold PG PM), v 0 x.1 = lit (v 0) x.2 ∧ ∀ t, Reps (v t) R → v (t + 1) x.1 = lit (v (t + 1)) x.2 := by
    simp only [List.mem_append, List.mem_map]
    rintro _ ((hx | ⟨g, hg, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact link_step m (linked _ hx)
    · exact guard_step m (guarded g hg)
    · exact ⟨tied x hx 0, fun t _ => tied x hx (t + 1)⟩
  have inv : ∀ t, Known t ∧ ∀ x ∈ mapped.withRams rams, x.2.Same (specAt gold x.2.i) (exec gold inp t).2 (D x.1 t) := by
    intro t
    induction t with
    | zero => exact ⟨fun x hx => (step x hx).1, fun x hx => same_start (fits x hx) (shows x hx)⟩
    | succ t ih =>
      have hR := cycle t ih.1 ih.2
      exact ⟨fun x hx => (step x hx).2 t hR, fun x hx => writes_fit m hR (fits x hx) (shows x hx) (ih.2 x hx) (writes x hx)⟩
  refine ⟨_, valid, fun q hq t w => ?_, fun p hp absent alone t => ?_⟩
  · have hR := cycle t (inv t).1 (inv t).2
    suffices number (exec gold inp t).1 (gold.portBits q.name) = number (env t) (mapped.shell.portBits q.name) by
      rw [evalBitsW, evalBitsW, number_eq, number_eq, this]
    obtain ⟨p, mem, e⟩ := names q hq
    rw [← e]
    obtain ⟨own, ⟨absent, -⟩ | ⟨len, pins⟩⟩ := ports p mem
    · simp only [YosysModule.findPort?, List.find?_eq_none, beq_iff_eq] at absent
      exact absurd e.symm (absent q hq)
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
  · obtain ⟨own, ⟨-, input⟩ | ⟨len, -⟩⟩ := ports p hp
    · rw [ins p (by simp [YosysModule.inputPorts, hp, input]) t]
      have : ties.find? (·.1 == p.name) = none := by grind [List.find?_eq_none, List.mem_map]
      simp only [inp, ite_eq_left absent, this]
    · rw [none_bits _ absent, List.length_nil] at len
      generalize p.bits.length = w at len
      subst len
      apply Subsingleton.elim

end

end Graphiti.AtomicActions.Ecp5

#print axioms Graphiti.AtomicActions.Ecp5.realized
