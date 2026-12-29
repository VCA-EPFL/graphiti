/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Placed

/-!
# A placed and routed chip does what its netlist does: why the check is right

`fits_holds`: a part that passes the check `fits` does in each run of the chip what it does in the netlist.  `extend_right`: the same for what place and
route added.
-/

namespace Graphiti.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json

variable {env : NetEnv} {T : Table} {tiles : Book Block} {wires : Table} {t : Nat}

/-- What a slice computes is true in this run. -/
structure Slice.True (env : NetEnv) (s : Slice) (o k : Nat) : Prop where
  cells : ∀ d ∈ s.cells o k, cellValid env d
  inits : ∀ i ∈ s.inits o k, env 0 i.1 = i.2

/-- What the table and the tiles say is true in this run. -/
structure Good (env : NetEnv) (T : Table) (tiles : Book Block) : Prop where
  right : T.Right env
  slices : ∀ q b, tiles.get q = some b → b.page = q → ∀ k < 4, (b.text.slice k).True env (512 * q) k

/-- The run of the netlist: its wires have the values of their places. -/
def onNetlist (env : NetEnv) (wires : Table) : NetEnv := fun t n => evalBit env t (goal wires (.net n))

theorem eval_goal (b : Bit) : evalBit (onNetlist env wires) t b = evalBit env t (goal wires b) := by cases b <;> rfl

theorem eval_origin (h : T.Right env) (b : Bit) : evalBit env t (origin T b) = evalBit env t b := by
  cases b <;> simp only [origin, now!_eq, h.look] <;> rfl

theorem row_goal (l : List Bit) : rowOf (evalBit env t) (l.map (goal wires)) = rowOf (evalBit (onNetlist env wires) t) l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, rowOf, ih, eval_goal]

theorem row_origin (h : T.Right env) (l : List Bit) : rowOf (evalBit env t) (l.map (origin T)) = rowOf (evalBit env t) l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, rowOf, ih, eval_origin h]

/-- Two wires that are the same have the same value. -/
theorem same_value (h : T.Right env) {a b : Bit} (e : sameBit (origin T a) (goal wires b) = true) (t : Nat) :
    evalBit (onNetlist env wires) t b = evalBit env t a := by
  rw [eval_goal, ← sameBit_eq e, eval_origin h]

theorem same_place {w : Wire} {b : Bit} (e : sameBit (.net w) (goal wires b) = true) (t : Nat) : evalBit (onNetlist env wires) t b = env t w := by
  rw [eval_goal, ← sameBit_eq e]
  rfl

theorem withSlice_sound {q k : Nat} {f : Slice → Bool} (h : withSlice tiles q k f = true) :
    ∃ b, tiles.get q = some b ∧ b.page = q ∧ f (b.text.slice k) = true := by
  unfold withSlice at h
  split at h
  · next b e =>
    split at h
    · next p =>
      refine ⟨b, e, Nat.beq_eq ▸ p, ?_⟩
      unfold Text.slice
      split at h <;> split at h <;> simp_all [Settings.plain]
    · simp at h
  · simp at h

theorem at_sound (g : Good env T tiles) {first : Nat} {b : Bit} {f : Nat → Nat → Slice → Bool} (h : at! tiles first b f = true) :
    ∃ o i s, i < 8 ∧ b = .net (o + first + i) ∧ s.True env o (i / 2) ∧ f o i s = true := by
  unfold at! at h
  split at h
  · next w =>
    simp only [now!_eq] at h
    split at h
    · next p =>
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at p
      obtain ⟨b, e, q, h⟩ := withSlice_sound h
      refine ⟨_, _, _, p.1, ?_, g.slices _ b e q _ (by omega), h⟩
      rw [Nat.add_assoc, p.2, Nat.div_add_mod]
    · simp at h
  · simp at h

/-! ## Tables -/

theorem ins_length {h : Half} {o i : Nat} : (h.ins o i).length = 4 := by simp [Half.ins]

theorem Slice.True.table {s : Slice} {o i : Nat} (h : s.True env o (i / 2)) (m : s.mode = .logic) (t : Nat) :
    env t (outF o i) = (s.halfOf i).table.testBit (rowOf (evalBit env t) ((s.halfOf i).ins o i)) := by
  rw [← rowOf_eval]
  refine lut_valid.mp (h.cells _ ?_) t
  have : i % 2 = 0 ∧ 2 * (i / 2) = i ∨ i % 2 = 1 ∧ 2 * (i / 2) + 1 = i := by omega
  rcases this with ⟨e, n⟩ | ⟨e, n⟩ <;> simp [Slice.cells, Slice.compute, m, Half.logic, Slice.halfOf, e, n]

theorem agree_origin (h : T.Right env) {n n' : Nat} {ins ins' : List Bit} (l : ins.length ≤ 4) (e : agree n (ins.map (origin T)) n' ins' = true) (t : Nat) :
    n.testBit (rowOf (evalBit env t) ins) = n'.testBit (rowOf (evalBit env t) ins') := by
  rw [← row_origin h]
  exact agree_sound rfl rfl (by simpa using l) e

theorem table_sound (g : Good env T tiles) {s : Slice} {o i init : Nat} {ins : List Bit} (h : s.True env o (i / 2)) (e : tableFits T wires s o i init ins = true)
    (t : Nat) : env t (outF o i) = init.testBit (rowOf (evalBit (onNetlist env wires) t) ins) := by
  unfold tableFits at e
  split at e
  · next m => rw [h.table m, agree_origin g.right ins_length.le e, row_goal]
  · simp at e

theorem lut_row {v : Bit → Bool} {init : Nat} {a b c d : Bit} : AtomicActions.Ecp5.lut init (v a) (v b) (v c) (v d) = init.testBit (rowOf v [a, b, c, d]) := by
  simp only [AtomicActions.Ecp5.lut, rowOf]
  congr 1
  omega

/-! ## The other parts of a slice -/

theorem sum_table (a b : Bit) : Nat.testBit 0b0110 (evalBitsNat env t [a, b]) = (evalBit env t a ^^ evalBit env t b) := by
  simp only [evalBitsNat]; cases evalBit env t a <;> cases evalBit env t b <;> decide

theorem carry_table (p g c : Bit) : Nat.testBit 0b11100100 (evalBitsNat env t [p, g, c]) = if evalBit env t p then evalBit env t c else evalBit env t g := by
  simp only [evalBitsNat]; cases evalBit env t p <;> cases evalBit env t g <;> cases evalBit env t c <;> decide

theorem choose_table (a b c : Bit) : Nat.testBit 0b11001010 (evalBitsNat env t [a, b, c]) = if evalBit env t c then evalBit env t b else evalBit env t a := by
  simp only [evalBitsNat]; cases evalBit env t a <;> cases evalBit env t b <;> cases evalBit env t c <;> decide

/-- A digit that can be switched off. -/
theorem gated (b : Bool) (w : Wire) : evalBit env t (if b then .zero else .net w) = (!b && env t w) := by cases b <;> simp

theorem eval_net (w : Wire) : evalBit env t (.net w) = env t w := rfl

theorem all_table (a b c : Bit) : Nat.testBit 0b10000000 (evalBitsNat env t [a, b, c]) = (evalBit env t a && evalBit env t b && evalBit env t c) := by
  simp only [evalBitsNat]; cases evalBit env t a <;> cases evalBit env t b <;> cases evalBit env t c <;> decide

theorem halves (i : Nat) : i % 2 = 0 ∧ 2 * (i / 2) = i ∨ i % 2 = 1 ∧ 2 * (i / 2) + 1 = i := by omega

/-- The multiplexer in front of `outX`: the first one has an even number. -/
theorem Slice.True.wide {s : Slice} {o i : Nat} (h : s.True env o (i / 2)) (t : Nat) : env t (outX o i) =
    if i % 2 = 0 then (if env t (pinM o i) then env t (outF o (i + 1)) else env t (outF o i))
    else if env t (pinM o i) then env t (wideB o (i / 2)) else env t (wideA o (i / 2)) := by
  have c : ∀ d ∈ widen o (i / 2), cellValid env d := fun d hd => h.cells d (by simp [Slice.cells, hd])
  simp only [widen, choose, List.forall_mem_cons, lut_valid, choose_table, evalBit] at c
  rcases halves i with ⟨e, n⟩ | ⟨e, n⟩ <;> simp only [n] at c <;> simp [e, c]

/-- Two digits of a carry chain. -/
theorem Slice.True.chain {s : Slice} {o k : Nat} (h : s.True env o k) (m : s.mode = .carry) (t : Nat) :
    let p := fun (h : Half) i => h.table.testBit (rowOf (evalBit env t) (h.ins o i))
    let g := fun (h : Half) i => !h.inject && (h.table % 16).testBit (rowOf (evalBit env t) ((h.ins o i).take 2))
    let c := env t (carryIn o k)
    let c' := if p s.lo (2 * k) then c else g s.lo (2 * k)
    env t (outF o (2 * k)) = (p s.lo (2 * k) ^^ (!s.lo.inject && c)) ∧ env t (outF o (2 * k + 1)) = (p s.hi (2 * k + 1) ^^ (!s.hi.inject && c')) ∧
      env t (carryOut o k) = if p s.hi (2 * k + 1) then c' else g s.hi (2 * k + 1) := by
  have v : ∀ d ∈ s.compute o k, cellValid env d := fun d hd => h.cells d (by simp [Slice.cells, hd])
  simp only [Slice.compute, m, Half.carry, List.cons_append, List.nil_append, List.forall_mem_cons, lut_valid, sum_table, carry_table, gated, eval_net] at v
  obtain ⟨p0, g0, s0, m0, p1, g1, s1, m1, -⟩ := v
  simp only [← rowOf_eval, s0, s1, m1, m0, p0, p1, g0, g1, and_self]

/-- When the registers of a slice take a new value. -/
def Enable.on (e : Enable) (pin : Bool) : Bool :=
  match e with
  | .never => false
  | .always => true
  | .wire => pin
  | .inverted => !pin

theorem word_true (b : Bit) : evalBitsW env t 1 [b] = 1#1 ↔ evalBit env t b = true := by
  rw [evalBitsW_singleton]; cases evalBit env t b <;> decide

theorem step_bits (e : Enable) (q' q d l v pin : Bool) (h : BitVec.ofBool q' = if ((BitVec.ofBool l == 1#1) == true) = true then BitVec.ofNat 1 v.toNat else
      if ((BitVec.ofBool (match e with | .never => false | .always => true | _ => pin) == 1#1) == decide (e ≠ .inverted)) = true then BitVec.ofBool d else BitVec.ofBool q) :
    q' = if l then v else if e.on pin then d else q := by
  revert h
  cases e <;> revert q' q d l v pin <;> decide

/-- A register. -/
theorem Slice.True.register {s : Slice} {o i : Nat} (h : s.True env o (i / 2)) {r : Reg} (e : (s.halfOf i).reg = some r) :
    env 0 (outQ o i) = r.set ∧ ∀ t, env (t + 1) (outQ o i) = if env t (pinLSR o (i / 2)) then r.set else
      if s.enable.on (env t (pinCE o (i / 2))) then env t (if r.direct then pinM o i else pinF o i) else env t (outQ o i) := by
  have mem : (i, r) ∈ s.regs (i / 2) := by
    rcases halves i with ⟨m, n⟩ | ⟨m, n⟩ <;> simp only [Slice.halfOf, m] at e <;> simp [Slice.regs, e, n]
  have c := h.cells (r.cell s.enable o (i / 2) i) (by simp only [Slice.cells, List.mem_append, List.mem_map]; exact .inr ⟨_, mem, rfl⟩)
  refine ⟨h.inits (outQ o i, r.set) (by simp only [Slice.inits, List.mem_map]; exact ⟨_, mem, rfl⟩), fun t => ?_⟩
  refine step_bits s.enable _ _ _ _ _ _ ((c t).trans ?_ |> (evalBitsW_singleton ..).symm.trans)
  simp only [evalBitsW_singleton, sdffeSpec, activeBit, id, eval_net]
  cases s.enable <;> rfl

/-! ## Memories -/

theorem word_get {w k : Nat} (h : k < w) (l : List Bit) : (evalBitsW env t w l).getLsbD k = evalBit env t (l.getD k .zero) := by
  rw [evalBitsW_getLsbD]
  by_cases e : k < l.length <;> simp [h, e]

theorem word_nat {w : Nat} {l : List Bit} (h : l.length = w) : (evalBitsW env t w l).toNat = rowOf (evalBit env t) l := by
  subst h
  rw [evalBitsW, BitVec.toNat_ofNat, rowOf_eval, Nat.mod_eq_of_lt (rowOf_lt l)]

theorem written {w aw n a k : Nat} {m : MemArray w} {A : BitVec aw} {D M : BitVec w} : (memWritePort 0 n m A D M a).getLsbD k =
    if a < n ∧ a = A.toNat ∧ M.getLsbD k then D.getLsbD k else (m a).getLsbD k := by
  by_cases lt : k < w
  · by_cases h : a < n ∧ a = A.toNat
    · obtain ⟨l, rfl⟩ := h
      simp only [memWritePort, applyBitMask, Nat.zero_le, Nat.zero_add, l, true_and, ite_true, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, lt]
      cases M.getLsbD k <;> simp
    · have : ¬(a < n ∧ a = A.toNat ∧ M.getLsbD k = true) := by grind
      simp only [memWritePort, Nat.zero_le, Nat.zero_add, true_and, h, this, ite_false]
  · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt lt)]

/-- A small memory. -/
theorem memory_run {h : Half} {o i : Nat} (c : cellValid env (h.memory .wire o i)) : ∃ m : Nat → Nat → Bool,
    (∀ a < 16, m 0 a = h.table.testBit (memoryRow a)) ∧
    (∀ t, ∀ a < 16, m (t + 1) a = if env t (o + 91) ∧ rowOf (evalBit env t) ([pin o 4 3, pin o 4 1, pin o 4 2, pin o 4 0].map .net) = a
      then env t (pin o 5 ([2, 0, 3, 1].getD i 0)) else m t a) ∧
    ∀ t, env t (outF o i) = m t (rowOf (evalBit env t) ([3, 1, 2, 0].map fun j => (h.ins o i).getD j .zero)) := by
  obtain ⟨mem, start, step, read⟩ := c
  refine ⟨fun t a => (mem t a).getLsbD 0, fun a ha => ?_, fun t a ha => ?_, fun t => ?_⟩
  · simpa using start (a, 0, h.table.testBit (memoryRow a)) (by simp only [List.mem_map, List.mem_range]; exact ⟨a, ha, rfl⟩)
  · have := congrArg (fun m => (m a).getLsbD 0) (step t)
    simp only [applyMemWrites, written, word_get Nat.zero_lt_one] at this
    simp only [this, word_nat (w := 4) (l := [_, _, _, _]) rfl]
    exact if_congr ⟨fun h => ⟨h.2.2, h.2.1.symm⟩, fun h => ⟨ha, h.2.symm, h.1⟩⟩ rfl rfl
  · have := congrArg (fun w : BitVec 1 => w.getLsbD 0) ((List.forall_mem_singleton.mp read) t)
    rwa [word_get Nat.zero_lt_one, word_nat (by simp)] at this

/-! ## The check is right -/

theorem same_bits (h : T.Right env) {l m : List Bit} (e : sameBits (l.map (origin T)) (m.map (goal wires)) = true) (t : Nat) :
    evalBitsNat (onNetlist env wires) t m = rowOf (evalBit env t) l := by
  rw [rowOf_eval, ← row_goal, ← sameBits_eq e, row_origin h]

theorem small_table (init : Nat) (v : Bit → Bool) (a b : Bit) :
    (init % 16).testBit (rowOf v [a, b]) = AtomicActions.Ecp5.lut init (v a) (v b) false false := by
  rw [show 16 = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
  cases ha : v a <;> cases hb : v b <;> simp [AtomicActions.Ecp5.lut, rowOf, ha, hb]

theorem digit_sound (h : T.Right env) {d : Half} {o i init : Nat} {a b c e : Bit} (f : digitFits T wires d o i init a b c e = true) (t : Nat) :
    let v := evalBit (onNetlist env wires) t
    d.inject = false ∧ d.table.testBit (rowOf (evalBit env t) (d.ins o i)) = AtomicActions.Ecp5.lut init (v a) (v b) (v c) (v e) ∧
      (d.table % 16).testBit (rowOf (evalBit env t) ((d.ins o i).take 2)) = AtomicActions.Ecp5.lut init (v a) (v b) false false := by
  unfold digitFits at f
  split at f
  · next i' =>
    simp only [Bool.and_eq_true] at f
    refine ⟨i', ?_, ?_⟩
    · rw [agree_origin h ins_length.le f.1, row_goal, lut_row]
    · rw [agree_origin h (by simp [ins_length]) f.2, row_goal]
      exact small_table ..
  · simp at f

theorem lut4_holds (g : Good env T tiles) {init : Nat} {a b c d q : Bit} (h : fits T tiles wires (.lut4 init a b c d q) = true) :
    (AtomicActions.Ecp5.Cell.lut4 init a b c d q).Holds (onNetlist env wires) := fun t => by
  obtain ⟨o, i, s, -, e, s', h⟩ := at_sound g h
  simp only [lut_row, ← table_sound g s' h t]
  rw [eval_goal, e]
  rfl

theorem pfumx_holds (g : Good env T tiles) {b a c q : Bit} (h : fits T tiles wires (.pfumx b a c q) = true) :
    (AtomicActions.Ecp5.Cell.pfumx b a c q).Holds (onNetlist env wires) := fun t => by
  obtain ⟨o, i, s, -, e, s', h⟩ := at_sound g h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨p, hb⟩, ha⟩, hc⟩ := h
  have := s'.wide t
  simp only [p, ite_true] at this
  simp only [same_place hb, same_place ha, same_value g.right hc]
  rw [eval_goal, e]
  exact this

theorem l6mux21_holds (g : Good env T tiles) {b a c q : Bit} (h : fits T tiles wires (.l6mux21 b a c q) = true) :
    (AtomicActions.Ecp5.Cell.l6mux21 b a c q).Holds (onNetlist env wires) := fun t => by
  obtain ⟨o, i, s, -, e, s', h⟩ := at_sound g h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨p, hb⟩, ha⟩, hc⟩ := h
  have := s'.wide t
  simp only [p, Nat.one_ne_zero, ite_false] at this
  simp only [same_value g.right hb, same_value g.right ha, same_value g.right hc]
  rw [eval_goal, e]
  exact this

theorem ccu2c_holds (g : Good env T tiles) {i0 i1 : Nat} {cin a0 b0 c0 d0 a1 b1 c1 d1 s0 s1 cout : Bit}
    (h : fits T tiles wires (.ccu2c i0 i1 cin a0 b0 c0 d0 a1 b1 c1 d1 s0 s1 cout) = true) :
    (AtomicActions.Ecp5.Cell.ccu2c i0 i1 cin a0 b0 c0 d0 a1 b1 c1 d1 s0 s1 cout).Holds (onNetlist env wires) := fun t => by
  obtain ⟨o, i, s, -, e, s', h⟩ := at_sound g h
  split at h
  · next m =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨p, h1⟩, hc⟩, hi⟩, d0⟩, d1⟩ := h
    have n : 2 * (i / 2) = i := by omega
    have := s'.chain m t
    obtain ⟨j0, p0, g0⟩ := digit_sound g.right d0 t
    obtain ⟨j1, p1, g1⟩ := digit_sound g.right d1 t
    simp only [n, j0, j1, p0, p1, g0, g1, Bool.not_false, Bool.true_and] at this
    simp only [same_place h1, same_place hc, same_value g.right hi]
    rw [eval_goal, e]
    exact this
  · simp at h

theorem enable_sound (h : T.Right env) {e : Enable} {w : Wire} {ce : AtomicActions.Ecp5.Enable} (f : enableFits wires e (origin T (.net w)) ce = true) (t : Nat) :
    e.on (env t w) = ce.on (evalBit (onNetlist env wires) t) := by
  unfold enableFits at f
  split at f <;> first | rfl | (simp only [Enable.on, AtomicActions.Ecp5.Enable.on, same_value h f, eval_net]) | simp at f

theorem ff_holds (g : Good env T tiles) {set : Bool} {ce : AtomicActions.Ecp5.Enable} {clk lsr di q : Bit}
    (h : fits T tiles wires (.ff set ce clk lsr di q) = true) : (AtomicActions.Ecp5.Cell.ff set ce clk lsr di q).Holds (onNetlist env wires) := by
  obtain ⟨o, i, s, -, e, s', h⟩ := at_sound g h
  split at h
  · next r hr =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, hd⟩, hl⟩, he⟩, -⟩ := h
    obtain ⟨start, step⟩ := s'.register hr
    have q' : ∀ t, evalBit (onNetlist env wires) t q = env t (outQ o i) := fun t => by rw [eval_goal, e]; rfl
    refine ⟨by rw [q', start], fun t => ?_⟩
    simp only [q', step, same_value g.right hd, same_value g.right hl, enable_sound g.right he, eval_net]
  · simp at h

/-- One digit of a small memory. -/
def Digit (env : NetEnv) (init k : Nat) (wre : Bit) (wad rad : List Bit) (d q : Bit) (m : Nat → Nat → Bool) : Prop :=
  ∀ t, ∀ a < 16, m 0 a = init.testBit (4 * a + k) ∧
    m (t + 1) a = (if evalBit env t wre ∧ evalBitsNat env t wad = a then evalBit env t d else m t a) ∧ (evalBitsNat env t rad = a → evalBit env t q = m t a)

theorem spare_holds {init k : Nat} {wre : Bit} {wad rad : List Bit} {d q : Bit} (h : spare wires init k d q = true) :
    Digit (onNetlist env wires) init k wre wad rad d q fun _ _ => false := by
  simp only [spare, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hq, hd⟩, z⟩ := h
  intro t a ha
  simp only [eval_goal, ← sameBit_eq hq, ← sameBit_eq hd]
  exact ⟨by simpa using (z a ha), ite_self _ |>.symm, fun _ => rfl⟩

theorem memory_holds (g : Good env T tiles) {init k : Nat} {wck wre : Bit} {wad rad : List Bit} {d q : Bit}
    (h : memoryFits T tiles wires init k wck wre wad rad d q = true) : ∃ m, Digit (onNetlist env wires) init k wre wad rad d q m := by
  obtain ⟨o, i, s, -, e, s', h⟩ := at_sound g h
  split at h
  · next hm hw =>
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨-, -⟩, we⟩, wa⟩, ra⟩, di⟩, z⟩ := h
    have c : cellValid env ((s.halfOf i).memory .wire o i) := s'.cells _ (by
      rcases halves i with ⟨e, n⟩ | ⟨e, n⟩ <;> simp [Slice.cells, Slice.compute, hm, hw, Slice.halfOf, e, n])
    obtain ⟨m, start, step, read⟩ := memory_run c
    have wa' := fun t => same_bits (l := [pin o 4 3, pin o 4 1, pin o 4 2, pin o 4 0].map .net) g.right wa t
    have ra' := fun t => same_bits (l := [3, 1, 2, 0].map fun j => ((s.halfOf i).ins o i).getD j .zero) g.right ra t
    refine ⟨m, fun t a ha => ⟨by rw [start a ha, z a ha], ?_, fun r => ?_⟩⟩
    · rw [step t a ha, wa', same_value g.right we, same_value g.right di]
      rfl
    · rw [← r, ra', eval_goal, e]
      exact read t
  · simp at h

theorem dpr16x4_holds (g : Good env T tiles) {init : Nat} {wck wre : Bit} {wad di rad out : List Bit}
    (h : fits T tiles wires (.dpr16x4 init wck wre wad di rad out) = true) :
    (AtomicActions.Ecp5.Cell.dpr16x4 init wck wre wad di rad out).Holds (onNetlist env wires) := by
  simp only [fits, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  have : ∀ k, ∃ m, k < 4 → Digit (onNetlist env wires) init k wre wad rad (di.getD k .zero) (out.getD k .zero) m := fun k => by
    by_cases lt : k < 4
    · rcases h k lt with h | h
      · exact ⟨_, fun _ => spare_holds h⟩
      · exact (memory_holds g h).imp fun _ d _ => d
    · exact ⟨fun _ _ => false, fun l => absurd l lt⟩
  choose m hm using this
  exact ⟨fun t a k => m k t a, fun t a ha k hk => hm k hk t a ha⟩

/-- **A part that passes the check does in the chip what it does in the netlist.** -/
theorem fits_holds (g : Good env T tiles) {p : Part} (h : fits T tiles wires p = true) : p.Holds (onNetlist env wires) := by
  cases p with
  | lut4 => exact lut4_holds g h
  | pfumx => exact pfumx_holds g h
  | l6mux21 => exact l6mux21_holds g h
  | ccu2c => exact ccu2c_holds g h
  | ff => exact ff_holds g h
  | dpr16x4 => exact dpr16x4_holds g h

/-! ## What place and route added -/

theorem value_sound {v : Bit → Bool} (zero : v .zero = false) (one : v .one = true) {ins l : List Bit} (h : ins.length ≤ 4) {n c : Nat} (e : value ins n l = some c) :
    c.testBit (rowOf v ins) = n.testBit (rowOf v l) := by
  have lt : rowOf v ins < 16 := (rowOf_lt ins).trans_le (Nat.pow_le_pow_right (n := 2) (by omega) h)
  simp only [value, Option.map_eq_some_iff] at e
  obtain ⟨cs, hc, rfl⟩ := e
  rw [compose_bit lt, (columns_row zero one h hc).2]
  simp [rowIn]

theorem carried_bit {r : Nat} (h : r < 16) (p g c : Nat) (inject : Bool) :
    (carried p g c inject).testBit r = if p.testBit r then c.testBit r else !inject && g.testBit r := by
  simp only [carried, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, ones_bit h]
  cases inject <;> cases p.testBit r <;> simp

theorem carry_place {w : Nat} (h : 84 ≤ w % 512) : 512 * (w / 512) + 84 + (w % 512 - 84) = w := by omega

/-- **What was added has the value that the table gets.** -/
theorem added_sound (g : Good env T tiles) {w : Wire} {b : Bit} (h : added T tiles w b = true) (t : Nat) : env t w = evalBit env t b := by
  have zero : evalBit env t .zero = false := rfl
  have one : evalBit env t .one = true := rfl
  simp only [added, now!_eq] at h
  split at h
  · next ge =>
    split at h
    · next lt =>
      simp only [Nat.ble_eq, Nat.blt_eq] at ge lt
      obtain ⟨x, e, q, h⟩ := withSlice_sound h
      have s' := g.slices _ x e q _ (by omega)
      split at h
      · next m =>
        split at h
        · next p g' p' g'' c r hp hg hp' hg' hc hr =>
          have l : [b, origin T (.net (carryIn (512 * (w / 512)) (w % 512 - 84)))].length ≤ 4 := by simp
          have lt' := (rowOf_lt (v := evalBit env t) [b, origin T (.net (carryIn (512 * (w / 512)) (w % 512 - 84)))]).trans_le (show _ ≤ 16 by simp)
          have := congrArg (·.testBit (rowOf (evalBit env t) [b, origin T (.net (carryIn (512 * (w / 512)) (w % 512 - 84)))])) (Nat.beq_eq ▸ h)
          have bit := fun {b' c'} => column_bit (b := b') (c := c') zero one lt' (patterns_bit l)
          simp only [carried_bit lt', value_sound zero one l hp, value_sound zero one l hg, value_sound zero one l hp', value_sound zero one l hg', bit hc, bit hr,
            ← List.map_take, row_origin g.right, eval_origin g.right] at this
          exact (congrArg (env t) (carry_place ge).symm).trans ((s'.chain m t).2.2.trans this)
        · simp at h
      · simp at h
    · simp at h
  · obtain ⟨o, i, s, i8, e, s', h'⟩ := at_sound g h
    clear h
    obtain rfl : w = o + 56 + i := by simpa using e
    split at h'
    · next m => rw [show o + 56 + i = outF o i from rfl, s'.table m, agree_origin g.right ins_length.le h']; simp [rowOf]
    · next m => rw [show o + 56 + i = outF o i from rfl, s'.table m, agree_origin g.right ins_length.le h']; simp [rowOf]
    · next b _ _ m =>
      split at h'
      · next even inj =>
        split at h'
        · next p c r hp hc hr =>
          have l : [b, origin T (.net (carryIn o (i / 2)))].length ≤ 4 := by simp
          have lt' := (rowOf_lt (v := evalBit env t) [b, origin T (.net (carryIn o (i / 2)))]).trans_le (show _ ≤ 16 by simp)
          have := congrArg (·.testBit (rowOf (evalBit env t) [b, origin T (.net (carryIn o (i / 2)))])) (Nat.beq_eq ▸ h')
          have bit := fun {b' c'} => column_bit (b := b') (c := c') zero one lt' (patterns_bit l)
          simp only [Nat.testBit_xor, value_sound zero one l hp, bit hc, bit hr, row_origin g.right, eval_origin g.right] at this
          have n : 2 * (i / 2) = i := by omega
          have k := (s'.chain m t).1
          simp only [n, inj, Bool.not_false, Bool.true_and] at k
          rw [← this]
          exact k
        · simp at h'
      · simp at h'
    · simp at h'

/-- **The table is right after the additions**, for what comes next. -/
theorem extend_sound {l : List (Wire × Nat)} {k : Table → Bool} (g : Good env T tiles) (h : extend tiles l T k = true) :
    ∃ T' : Table, Good env T' tiles ∧ k T' = true := by
  induction l generalizing T with
  | nil => exact ⟨T, g, h⟩
  | cons x l ih =>
    obtain ⟨w, n⟩ := x
    simp only [extend] at h
    split at h
    · next a =>
      obtain ⟨T', h', r⟩ := T.right_add (fuel := 1) g.right (l := [(w, n)]) (by simpa using fun t => (added_sound g a t).symm) fun T => extend tiles l T k
      exact ih ⟨h', g.slices⟩ (r ▸ h)
    · simp at h

/-! ## Block memories -/

/-- The words of a block memory in groups of 9 bits, as the chip has them. -/
def _root_.Graphiti.AtomicActions.Ecp5.BlockRam.groups : AtomicActions.Ecp5.BlockRam → Nat → Nat → Bool
  | .rom init _ _ addr .. => fun j k => if addr.length = 11 then init j k else init (j / 4) (9 * (j % 4) + k)
  | .ram init .. => fun j k => init (j / 2) (9 * (j % 2) + k)
  | .nibble init .. => fun j k => init (2 * j + k / 4) (k % 4)

theorem start_mem {f : Nat → Nat → Bool} {k n a i : Nat} (ha : a < n) (hi : i < 9 * k) : (a, i, f (k * a + i / 9) (i % 9)) ∈ Memory.start f k n := by
  simp only [Memory.start, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨a, ha, i, hi, rfl⟩

/-- A read of a block memory. -/
theorem reader_sound {n w k : Nat} {ports : List MemWrPort} {mem : Nat → MemArray w} {clk en : Wire} {addr out : List Wire}
    (h : memReadPortValid 0 n w k env ports mem (Memory.reader clk en addr out)) (l : addr.length = k) {i : Nat} (hi : i < w) (t : Nat) :
    evalBit env (t + 1) ((out.map .net).getD i .zero) =
      if env t en then (mem t (rowOf (evalBit env t) (addr.map .net))).getLsbD i else evalBit env t ((out.map .net).getD i .zero) := by
  have on : ∀ b : Bit, (evalBitsW env t 1 [b] == 1#1) = evalBit env t b := fun b => by rw [evalBitsW_singleton]; cases evalBit env t b <;> rfl
  have := congrArg (fun x : BitVec w => x.getLsbD i) (h.2 t)
  simp only [word_get hi, Memory.reader, on, readPortMemView, List.all_cons, List.all_nil, Bool.not_false, Bool.and_true, ite_true, eval_net, Bool.false_eq_true,
    ite_false, show evalBit env t .zero = false from rfl] at this
  rw [this, ← word_nat (w := k) (by simpa using l)]
  split <;> simp [word_get hi]

theorem getD_map {α β : Type} {l : List α} (f : α → β) (d : α) (n : Nat) : (l.map f).getD n (f d) = f (l.getD n d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> rfl

theorem pins_sound (h : T.Right env) {l : List Wire} {m : List Bit} (f : pinsFit T wires l m = true) (t : Nat) :
    l.length = m.length ∧ rowOf (evalBit env t) (l.map .net) = evalBitsNat (onNetlist env wires) t m ∧
      ∀ i, evalBit (onNetlist env wires) t (m.getD i .zero) = evalBit env t ((l.map .net).getD i .zero) := by
  have e := sameBits_eq f
  refine ⟨by simpa using congrArg List.length e, ?_, fun i => ?_⟩
  · rw [rowOf_eval, ← row_goal, ← e, ← row_origin h, List.map_map]; rfl
  · have value : evalBit env t (((l.map .net).map (origin T)).getD i .zero) = evalBit env t ((l.map .net).getD i .zero) := by
      rw [← eval_origin h ((l.map .net).getD i .zero)]
      exact congrArg _ (getD_map (origin T) .zero i)
    rw [eval_goal, ← value, List.map_map]
    exact ((congrArg (fun l => evalBit env t (l.getD i .zero)) e).trans (congrArg _ (getD_map (goal wires) .zero i))).symm

theorem outs_sound {l : List Wire} {m : List Bit} (f : outsFit wires l m = true) {i : Nat} (hi : i < m.length) (t : Nat) :
    evalBit (onNetlist env wires) t (m.getD i .zero) = evalBit env t ((l.map .net).getD i .zero) := by
  have e := sameBits_eq f
  have := congrArg (fun l => evalBit env t (l.getD i .zero)) e
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, hi, ite_true, List.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some] at this ⊢
  rw [eval_goal, this]

theorem two_first {α : Type} : ∀ {l : List α}, 2 ≤ l.length → ∃ x y m, l = x :: y :: m
  | x :: y :: m, _ => ⟨x, y, m, rfl⟩

theorem lanes_get (i : Wire) {k : Nat} (hk : k < 18) : (Memory.lanes [i, i + 1]).getD k .zero = .net (i + k / 9) := by
  rw [show Memory.lanes [i, i + 1] = (List.range 18).map fun k => .net (i + k / 9) from rfl]
  simp [hk]

/-- The outputs take the word when `load` is 1. -/
def Latched (env : NetEnv) (load : Nat → Bool) (out word : List Wire) : Prop := ∀ t, ∀ k < out.length, let v := fun (l : List Wire) t => evalBit env t ((l.map .net).getD k .zero)
  v out (t + 1) = if load t then v word t else v out t

theorem latch_sound {s : Side} {word : List Wire} {load : Nat → Bool} (h : cellValid env (Memory.latch s word)) (e : ∀ t, env t s.load = load t) :
    Latched env load s.out word := fun t k hk => by
  have := congrArg (fun x : BitVec s.out.length => x.getLsbD k) (h t)
  have on : (evalBitsW env t 1 [.net s.load] = 1#1) = (load t = true) := by rw [evalBitsW_singleton, eval_net, e]; cases load t <;> simp
  simp only [word_get hk, dffeSpec, activeBit, ite_true, on, beq_iff_eq] at this
  simp only [this]
  split <;> simp only [word_get hk]

theorem Latched.append {load : Nat → Bool} {out out' word word' : List Wire} (h : Latched env load out word) (h' : Latched env load out' word')
    (l : out.length = word.length) : Latched env load (out ++ out') (word ++ word') := fun t k hk => by
  have := h t k
  have := h' t (k - out.length)
  grind

/-- What the check of a memory with output registers says. -/
theorem load_sound (h : T.Right env) {m : Memory} {load : Bit} {l : List Wire} (f : loadFits T wires m (some load) l = true) :
    m.registers = true ∧ ∀ w ∈ l, ∀ t, env t w = evalBit (onNetlist env wires) t load := by
  simp only [loadFits, Bool.and_eq_true] at f
  refine ⟨f.1, fun w hw t => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
  have := (pins_sound h f.2 t).2.2 i
  simpa [hi, eval_net] using this.symm

/-- What a memory gives that nothing writes: `f` are its words. -/
theorem fixed_reads {n w k : Nat} {l : List (Nat × Nat × Bool)} {clk en : Wire} {addr word : List Wire} {f : Nat → Nat → Bool}
    (c : cellValid env ⟨"", .mem w n 0 k l [] [Memory.reader clk en addr word]⟩) (start : ∀ a < n, ∀ i < w, (a, i, f a i) ∈ l) (la : addr.length = k)
    (size : 2 ^ k = n) (t : Nat) {i : Nat} (hi : i < w) : evalBit env (t + 1) ((word.map .net).getD i .zero) =
      if env t en then f (rowOf (evalBit env t) (addr.map .net)) i else evalBit env t ((word.map .net).getD i .zero) := by
  obtain ⟨mem, first, step, read⟩ := c
  have const : ∀ t, mem t = mem 0 := fun t => by induction t with
    | zero => rfl
    | succ t ih => rw [← ih]; exact step t
  have lt : rowOf (evalBit env t) (addr.map .net) < n := by simpa [la, size] using rowOf_lt (v := evalBit env t) (addr.map .net)
  have := first _ (start _ lt i hi)
  simp only [Nat.zero_add] at this
  rw [reader_sound (read _ (List.mem_singleton_self _)) la hi t, const t, this]

theorem bytes_holds (h : T.Right env) {contents : Contents} {m : Memory} {init : Nat → Nat → Bool} {clk ce : Bit} {addr out : List Bit} {load : Option Bit}
    (hf : m.form = .bytes) (f : blockFits T wires m (.rom init clk ce addr out load) = true) (c : ∀ d ∈ m.cells contents, cellValid env d)
    (s : contents m.number = (AtomicActions.Ecp5.BlockRam.rom init clk ce addr out load).groups) :
    (AtomicActions.Ecp5.BlockRam.rom init clk ce addr out load).Holds (onNetlist env wires) := by
  simp only [blockFits, hf, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at f
  obtain ⟨⟨⟨⟨⟨⟨la, lo⟩, hc⟩, ha⟩, ho⟩, nb⟩, hr⟩ := f
  simp only [Memory.cells, hf, s, Memory.bytes, List.forall_mem_append, List.forall_mem_singleton] at c
  obtain ⟨array, latches⟩ := c
  generalize hw : (if m.registers = true then _ else m.b.out.take 9) = word at array
  have reads : ∀ t, ∀ k < 9, evalBit env (t + 1) ((word.map .net).getD k .zero) =
      if evalBit (onNetlist env wires) t ce then init (evalBitsNat (onNetlist env wires) t addr) k else evalBit env t ((word.map .net).getD k .zero) := fun t k hk => by
    have en := (pins_sound h hc t).2.2 1
    simp only [List.map_cons, List.getD_cons_succ, List.getD_cons_zero, eval_net] at en
    rw [fixed_reads (f := init) array (fun a la' i hi => ?_) (by have := (pins_sound h ha 0).1; omega) rfl t hk, en, (pins_sound h ha t).2.1]
    simpa [AtomicActions.Ecp5.BlockRam.groups, la, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi] using
      start_mem (f := (AtomicActions.Ecp5.BlockRam.rom init clk ce addr out load).groups) (k := 1) la' (show i < 9 * 1 from hi)
  cases load with
  | none =>
    have : m.registers = false := by simpa [loadFits] using hr
    simp only [this, Bool.false_eq_true, ite_false] at hw
    exact fun t k hk => by simp only [outs_sound ho hk, hw, reads t k (by omega)]
  | some l =>
    obtain ⟨on, same⟩ := load_sound h hr
    simp only [on, ite_true, List.forall_mem_cons] at hw latches same
    have latched := latch_sound latches.1 same.1
    rw [hw] at latched
    refine ⟨fun t k => evalBit env t ((word.map .net).getD k .zero), fun t k hk => ?_, fun t k hk => reads t k (by omega)⟩
    simp only [outs_sound ho hk]
    exact latched t k (by simp; omega)

theorem gate_tables (a b c : Bit) : Nat.testBit 0b00001000 (evalBitsNat env t [a, b, c]) = (evalBit env t a && evalBit env t b && !evalBit env t c) ∧
    Nat.testBit 0b11001010 (evalBitsNat env t [a, b, c]) = (if evalBit env t c then evalBit env t b else evalBit env t a) := by
  simp only [evalBitsNat]; cases evalBit env t a <;> cases evalBit env t b <;> cases evalBit env t c <;> decide

theorem small_mem {f : Nat → Nat → Bool} {a i : Nat} (ha : a < 4096) (hi : i < 4) : (a, i, f (a / 2) (4 * (a % 2) + i)) ∈ Memory.smallStart f := by
  simp only [Memory.smallStart, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨a, ha, i, hi, rfl⟩

theorem nibbles_hold (h : T.Right env) {contents : Contents} {m : Memory} {init : Nat → Nat → Bool} {clk ce we off : Bit} {addr di out : List Bit} {load : Option Bit}
    (f : blockFits T wires m (.nibble init clk ce we off addr di out load) = true) (c : ∀ d ∈ m.cells contents, cellValid env d)
    (s : contents m.number = (AtomicActions.Ecp5.BlockRam.nibble init clk ce we off addr di out load).groups) :
    (AtomicActions.Ecp5.BlockRam.nibble init clk ce we off addr di out load).Holds (onNetlist env wires) := by
  simp only [blockFits] at f
  split at f
  · next hf =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at f
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨la, ld⟩, lo⟩, hc⟩, ha⟩, hd⟩, ho⟩, na⟩, hr⟩ := f
    simp only [Memory.cells, hf, s, Memory.nibbles, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      List.forall_mem_map, List.mem_range] at c
    obtain ⟨⟨⟨gate, taken, mem, start, step, read⟩, picks⟩, latches⟩ := c
    generalize hw : (if m.registers = true then _ else m.a.out.take 4) = shown at picks
    -- the pins
    have c0 := fun t => (pins_sound h hc t).2.2 1
    have c1 := fun t => (pins_sound h hc t).2.2 2
    have c2 := fun t => (pins_sound h hc t).2.2 3
    simp only [List.map_cons, List.getD_cons_succ, List.getD_cons_zero, eval_net] at c0 c1 c2
    have len := (pins_sound h ha 0).1.trans la
    have lt : ∀ t, evalBitsNat (onNetlist env wires) t addr < 4096 := fun t => by
      rw [rowOf_eval]; exact (rowOf_lt addr).trans_le (by simp [la])
    simp only [lut_valid, choose, gate_tables, eval_net, ← c0, ← c1, ← c2] at gate picks
    -- an access takes `off` and an unknown word
    have hold : ∀ t, ∀ n < 5, env (t + 1) (m.inside + 1 + n) = if evalBit (onNetlist env wires) t ce then
        evalBit env t ((.net (m.a.select.getD 0 0) :: (List.range 4).map fun n => Bit.net (m.inside + 6 + n)).getD n .zero) else env t (m.inside + 1 + n) := fun t n hn => by
      have := congrArg (fun x : BitVec 5 => x.getLsbD n) (taken t)
      have on : (evalBitsW env t 1 [.net m.a.enable] = 1#1) = (evalBit (onNetlist env wires) t ce = true) := by
        rw [evalBitsW_singleton, eval_net, c0]; cases env t m.a.enable <;> simp
      simp only [word_get hn, dffeSpec, activeBit, on, beq_iff_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, Option.map_some,
        Option.getD_some, eval_net] at this ⊢
      rw [this]
      split <;> rw [word_get hn] <;> simp [hn]
    let M : Nat → Nat → Nat → Bool := fun t a k => if a < 4096 ∧ k < 4 then (mem t a).getLsbD k else init a k
    let I : Nat → Nat → Bool := fun t k => evalBit env t ((shown.map .net).getD k .zero)
    have shows : ∀ t, ∀ k < 4, I t k = if env t (m.inside + 1) then env t (m.inside + 2 + k) else env t (m.inside + 10 + k) := fun t k hk => by
      have := picks k hk t
      have len : k < shown.length := by rw [← hw]; split <;> simp [na, hk]
      simp only [I, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem len, Option.map_some, Option.getD_some, eval_net] at this ⊢
      exact this.trans (if_congr Iff.rfl rfl rfl)
    have small : AtomicActions.Ecp5.BlockRam.Small (onNetlist env wires) init ce we off addr di M I := by
      refine ⟨funext fun a => funext fun k => (?_ : ite _ _ _ = _), fun t => ⟨fun a k hk => ?_, fun k hk => ?_⟩⟩
      · split
        · next lt =>
          have := start _ (small_mem lt.1 lt.2)
          simp only [Nat.zero_add] at this
          rw [this]
          simp only [AtomicActions.Ecp5.BlockRam.groups]
          congr 1 <;> omega
        · rfl
      · have := congrArg (fun m => (m a).getLsbD k) (step t)
        simp only [Memory.port, applyMemWrites, written, word_get hk, word_nat (show (List.map Bit.net (List.drop 2 m.a.addr)).length = 12 by simpa using len),
          (pins_sound h ha t).2.1, ← (pins_sound h hd t).2.2, show (List.replicate 4 (Bit.net m.inside)).getD k .zero = .net m.inside by simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hk, -List.reduceReplicate], eval_net, gate t] at this
        have := lt t
        simp only [M]
        grind
      · have r := reader_sound (read _ (List.mem_singleton_self _)) len hk t
        have e : ∀ t, evalBit env t ((((List.range 4).map (m.inside + 10 + ·)).map .net).getD k .zero) = env t (m.inside + 10 + k) := fun t => by simp [hk]
        rw [e, e, (pins_sound h ha t).2.1, ← c0] at r
        have := lt t
        have h₀ := hold t 0 (by omega)
        have h₁ := hold t (k + 1) (by omega)
        simp only [List.getD_cons_zero, eval_net, ← c2, Nat.add_zero, show m.inside + 1 + (k + 1) = m.inside + 2 + k from (Nat.add_right_comm (m.inside + 1) 1 k).symm ▸ rfl] at h₀ h₁
        simp only [shows _ k hk, M, lt t, hk, and_self, ite_true, h₀, h₁, r]
        split <;> simp_all only [ite_true, ite_false, Bool.false_eq_true, false_implies, implies_true]
    cases load with
    | none =>
      have : m.registers = false := by simpa [loadFits] using hr
      simp only [this, Bool.false_eq_true, ite_false] at hw
      exact ⟨M, I, small, fun t k hk => by simp only [outs_sound ho hk, hw, I]⟩
    | some l =>
      obtain ⟨reg, same⟩ := load_sound h hr
      simp only [reg, ite_true, List.forall_mem_cons] at hw latches same
      have latched := latch_sound latches.1 same.1
      rw [hw] at latched
      refine ⟨M, I, small, fun t k hk => ?_⟩
      simp only [outs_sound ho hk]
      exact latched t k (by simp; omega)
  · simp at f

/-- **A block memory that passes the check does what the one of the netlist does**, when it holds the same at first. -/
theorem block_holds (h : T.Right env) {contents : Contents} {m : Memory} {b : AtomicActions.Ecp5.BlockRam} (f : blockFits T wires m b = true)
    (c : ∀ d ∈ m.cells contents, cellValid env d) (s : contents m.number = b.groups) : b.Holds (onNetlist env wires) := by
  cases b with
  | nibble => exact nibbles_hold h f c s
  | rom init clk ce addr out load =>
    have g := f
    simp only [blockFits] at f
    split at f
    · next hf =>
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at f
      obtain ⟨⟨⟨⟨⟨⟨⟨la, lo⟩, hc⟩, ha⟩, ho⟩, na⟩, nb⟩, hr⟩ := f
      simp only [Memory.cells, hf, s, Memory.fixed, List.forall_mem_append, List.forall_mem_singleton] at c
      obtain ⟨⟨mem, start, step, read⟩, latches⟩ := c
      have const : ∀ t, mem t = mem 0 := fun t => by induction t with
        | zero => rfl
        | succ t ih => rw [← ih]; exact step t
      generalize hw : (if m.registers = true then _ else m.a.out) ++ (if m.registers = true then _ else m.b.out) = word at read
      have reads : ∀ t, ∀ k < 36, evalBit env (t + 1) ((word.map .net).getD k .zero) =
          if evalBit (onNetlist env wires) t ce then init (evalBitsNat (onNetlist env wires) t addr) k else evalBit env t ((word.map .net).getD k .zero) := fun t k hk => by
        have r := reader_sound (read _ (List.mem_singleton_self _)) (by have := (pins_sound h ha 0).1; omega) hk t
        have en := (pins_sound h hc t).2.2 1
        simp only [List.map_cons, List.getD_cons_succ, List.getD_cons_zero, eval_net] at en
        simp only [r, en, const t, (pins_sound h ha t).2.1]
        split
        · have lt : evalBitsNat (onNetlist env wires) t addr < 512 := by rw [rowOf_eval]; exact (rowOf_lt addr).trans_le (by simp [la])
          have := start _ (start_mem (k := 4) lt (show k < 9 * 4 by omega))
          simp only [Nat.zero_add] at this
          rw [this]
          simp only [AtomicActions.Ecp5.BlockRam.groups, la, Nat.reduceEqDiff, ite_false]
          congr 1 <;> omega
        · rfl
      cases load with
      | none =>
        have : m.registers = false := by simpa [loadFits] using hr
        simp only [this, Bool.false_eq_true, ite_false] at hw
        exact fun t k hk => by simp only [outs_sound ho hk, hw, reads t k (by omega)]
      | some l =>
        obtain ⟨on, same⟩ := load_sound h hr
        simp only [on, ite_true, List.forall_mem_cons] at hw latches same
        have latched := (latch_sound latches.1 same.1).append (latch_sound latches.2.1 same.2.1) (by simp [na])
        rw [hw] at latched
        refine ⟨fun t k => evalBit env t ((word.map .net).getD k .zero), fun t k hk => ?_, fun t k hk => reads t k (by omega)⟩
        simp only [outs_sound ho hk]
        exact latched t k (by simp; omega)
    · next hf => exact bytes_holds h hf g c s
    · simp at f
  | ram init clk ce we lanes addr di out load =>
    simp only [blockFits] at f
    split at f
    · next hf =>
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at f
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ll, la⟩, ld⟩, lo⟩, hc⟩, hl⟩, ha⟩, hd⟩, ho⟩, na⟩, hr⟩ := f
      simp only [Memory.cells, hf, s, Memory.one, List.forall_mem_append, List.forall_mem_singleton] at c
      obtain ⟨⟨gates, mem, start, step, read⟩, latches⟩ := c
      generalize hw : (if m.registers = true then _ else m.a.out) = word at read
      obtain ⟨x, y, addr', e⟩ := two_first (l := m.a.addr) (by have := (pins_sound h hl 0).1; simp only [List.length_take] at this; omega)
      have on : ∀ t, ∀ k < 18, evalBit env t ((Memory.lanes [m.inside, m.inside + 1]).getD k .zero) =
          (evalBit (onNetlist env wires) t ce && evalBit (onNetlist env wires) t we && evalBit (onNetlist env wires) t (lanes.getD (k / 9) .zero)) := fun t k hk => by
        have g : ∀ j < 2, env t (m.inside + j) = (env t m.a.enable && env t m.a.write && evalBit env t (([x, y].map .net).getD j .zero)) := fun j hj => by
          have : j = 0 ∨ j = 1 := by omega
          rw [e] at gates
          simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left, List.forall_mem_cons, lut_valid, all_table,
            eval_net] at gates
          rcases this with rfl | rfl
          · exact gates.1 t
          · exact gates.2.1 t
        have c0 := (pins_sound h hc t).2.2 1
        have c1 := (pins_sound h hc t).2.2 2
        have l := (pins_sound h hl t).2.2 (k / 9)
        simp only [List.map_cons, List.getD_cons_succ, List.getD_cons_zero, eval_net] at c0 c1
        rw [lanes_get _ hk, eval_net, g _ (by omega), c0, c1, l, e]
        rfl
      have len := (pins_sound h ha 0).1.trans la
      let M : Nat → Nat → Nat → Bool := fun t a k => if a < 1024 ∧ k < 18 then (mem t a).getLsbD k else init a k
      have first : M 0 = init := funext fun a => funext fun k => (?_ : ite _ _ _ = _)
      have writes : ∀ t a, ∀ k < 18, let v := evalBit (onNetlist env wires) t
          M (t + 1) a k = if v ce ∧ v we ∧ v (lanes.getD (k / 9) .zero) ∧ evalBitsNat (onNetlist env wires) t addr = a then v (di.getD k .zero) else M t a k := fun t a k hk => ?_
      have reads : ∀ t, ∀ k < 18, evalBit env (t + 1) ((word.map .net).getD k .zero) =
          if evalBit (onNetlist env wires) t ce then M t (evalBitsNat (onNetlist env wires) t addr) k else evalBit env t ((word.map .net).getD k .zero) := fun t k hk => ?_
      · cases load with
        | none =>
          have : m.registers = false := by simpa [loadFits] using hr
          simp only [this, Bool.false_eq_true, ite_false] at hw
          exact ⟨M, first, fun t => ⟨writes t, fun k hk => by simp only [outs_sound ho hk, hw, reads t k (by omega)]⟩⟩
        | some l =>
          obtain ⟨reg, same⟩ := load_sound h hr
          simp only [reg, ite_true, List.forall_mem_cons] at hw latches same
          have latched := latch_sound latches.1 same.1
          rw [hw] at latched
          refine ⟨M, fun t k => evalBit env t ((word.map .net).getD k .zero), first, fun t k hk => ?_, fun t => ⟨writes t, fun k hk => reads t k (by omega)⟩⟩
          simp only [outs_sound ho hk]
          exact latched t k (by omega)
      · have r := reader_sound (read _ (List.mem_singleton_self _)) len hk t
        have en := (pins_sound h hc t).2.2 1
        simp only [List.map_cons, List.getD_cons_succ, List.getD_cons_zero, eval_net] at en
        have lt : evalBitsNat (onNetlist env wires) t addr < 1024 := by rw [rowOf_eval]; exact (rowOf_lt addr).trans_le (by simp [la])
        simp only [M, r, en, (pins_sound h ha t).2.1, lt, hk, and_self, ite_true]
      · have := congrArg (fun m => (m a).getLsbD k) (step t)
        simp only [Memory.port, applyMemWrites, written, word_get hk, word_nat (show (List.map Bit.net (List.drop 4 m.a.addr)).length = 10 by simpa using len),
          (pins_sound h ha t).2.1, show (List.range 2).map (m.inside + ·) = [m.inside, m.inside + 1] from rfl, on t k hk, ← (pins_sound h hd t).2.2] at this
        by_cases lt : a < 1024
        · simp only [M, lt, hk, and_self, ite_true, this, true_and, Bool.and_eq_true]
          exact if_congr ⟨fun h => ⟨h.2.1.1, h.2.1.2, h.2.2, h.1.symm⟩, fun h => ⟨h.2.2.2.symm, ⟨h.1, h.2.1⟩, h.2.2.1⟩⟩ rfl rfl
        · have : evalBitsNat (onNetlist env wires) t addr ≠ a := by
            have : evalBitsNat (onNetlist env wires) t addr < 1024 := by rw [rowOf_eval]; exact (rowOf_lt addr).trans_le (by simp [la])
            omega
          simp only [M, lt, this, false_and, and_false, ite_false]
      · split
        · next lt =>
          have := start _ (start_mem (k := 2) lt.1 (show k < 9 * 2 by omega))
          simp only [Nat.zero_add] at this
          rw [this]
          simp only [AtomicActions.Ecp5.BlockRam.groups]
          congr 1 <;> omega
        · rfl
    · simp at f

/-! ## The text of a chip -/

theorem page_place (b : Block) : b.place + tile 0 0 = 512 * b.page := by
  show (512 * b.x + 512 * 256 * b.y + (512 * (0 + 8) + 512 * 256 * (0 + 8)) : Nat) = 512 * (b.x + 8 + 256 * (b.y + 8))
  omega

theorem tile_slices {x : Text} {t : Tile} (h : x.tile = some t) : t.slices = [0, 1, 2, 3].map fun i => (x.slice i, i) := by
  simp only [Text.tile] at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      rfl
    · simp at h
  · simp at h

/-- What a logic tile is made of. -/
theorem logic_read {dev : Device} {b : Block} {d : Circuit} (k : b.kind = n!"PLC2") (h : b.read dev = some d) :
    (∀ c, c ∈ d.logic ↔ ∃ i < 4, c ∈ (b.text.slice i).cells (512 * b.page) i) ∧
      ∀ c, c ∈ d.inits ↔ ∃ i < 4, c ∈ (b.text.slice i).inits (512 * b.page) i := by
  simp only [Block.read, k, ite_true, Option.map_eq_some_iff] at h
  obtain ⟨t, ht, rfl⟩ := h
  have four : ∀ i : Nat, i < 4 ↔ i ∈ [0, 1, 2, 3] := fun i => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  simp only [Tile.compute, Tile.inits, page_place, tile_slices ht, four]
  exact ⟨fun c => by simp, fun c => by simp⟩

/-- A run of the circuit that was read is right about its slices. -/
theorem good_of_read {dev : Device} {l : Layout} {c : Circuit} {contents : Contents} (h : dev.read l = some c) (k : ∀ b ∈ l.logic.toList, b.kind = n!"PLC2")
    (r : c.Runs contents env) (right : T.Right env) : Good env T l.logic := by
  refine ⟨right, fun q b e p i hi => ?_⟩
  obtain ⟨d, e', w⟩ := (read_within h k).2.1 b (List.mem_append_right _ (Book.get_mem e))
  have parts := logic_read (k b (Book.get_mem e)) e'
  simp only [Circuit.Runs, Circuit.cells, Circuit.parts, List.forall_mem_append] at r
  subst p
  exact ⟨fun d hd => r.2.2.1 d (w.logic d ((parts.1 d).mpr ⟨i, hi, hd⟩)), fun x hx => r.1 x (w.inits x ((parts.2 x).mpr ⟨i, hi, hx⟩))⟩

end Graphiti.Ecp5

#print axioms Graphiti.Ecp5.fits_holds
#print axioms Graphiti.Ecp5.extend_sound
#print axioms Graphiti.Ecp5.block_holds
#print axioms Graphiti.Ecp5.good_of_read
