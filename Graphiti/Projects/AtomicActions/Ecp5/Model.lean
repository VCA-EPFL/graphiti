/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Parts

/-!
# All nodes of two netlists

`nodes` lists the nodes of a proved netlist and of a mapped one, and `pack` puts what they say about themselves into two numbers:
`G` has the gates, `Q` the names.  `Model` says what these numbers mean for an execution of each netlist: this is all that the
rest of the proof needs.
-/

namespace Graphiti.AtomicActions.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Lowering

/-! ## Memories of the proved netlist -/

def specAt (gold : YosysModule) (i : Nat) : CellSpec := gold.cells[i]?.elim (.unknown "") (·.spec)

/-- Bit `b` of word `a` of a memory. -/
def bitsOf (M : Mems) : CellSpec → (a b : Nat) → Bool
  | c@(.mem w ..), a, b => (M c w a).getLsbD b
  | _, _, _ => false

/-- A cycle: `σ` are the wires and memories of the proved netlist, `mapped` the wires of the mapped one. -/
def world (gold : YosysModule) (σ : Nets × Mems) (mapped : Nets) : World :=
  ⟨σ.1, mapped, fun i f p r b => memBit σ.1 (bitsOf σ.2 (specAt gold i)) (specAt gold i) f p r b⟩

/-! ## The nodes -/

def inputs (ports : List Port) : List Bit := ports.flatMap fun p => match p.direction with | .input => p.bits | _ => []

/-- The node of a wire: entry `n` of `P` is that of wire `n`. -/
def place (P : Nat) : Bit → Nat
  | .one => 1
  | .net n => slot 20 P n
  | _ => 0

theorem place_lt {P : Nat} {b : Bit} : place P b < 1048576 := by
  cases b <;> first | exact slot_lt | simp [place]

def cells (gold : YosysModule) (mapped : Netlist) (PG PM A : Nat) : List Node :=
  blocks 0 <| (fun _ => [⟨4, 0, 0, fun _ => false⟩, ⟨8, 0, 0, fun _ => false⟩]) :: (fun _ => (inputs gold.ports).map fun b => out .gold b 0) ::
    (fun _ => (inputs mapped.ports).map fun b => out .mapped b 0) ::
    ((gold.cells.zipIdx.map fun (c, i) => cellNodes (place PG) A i c.spec) ++ mapped.cells.map (partNodes (place PM)))

/-- The nodes of the netlists, and those that only the proof uses. -/
def nodes (gold : YosysModule) (mapped : Netlist) (PG PM A : Nat) (more : List Ins) : List Node :=
  (fun l => l ++ extras (fun W p => l[p]?.elim false (·.mean W)) more l.length) (cells gold mapped PG PM A)

/-- The gates and the names of the nodes, as numbers. -/
def pack : List Node → (p G Q : Nat) → Option (Nat × Nat)
  | [], _, G, Q => some (G, Q)
  | nd :: l, p, G, Q => (fun c x =>
      bif ((slot 104 G p).beq 0).and (((slot 48 Q p).beq 0).and ((c.blt ((2).pow 104)).and ((x.blt ((2).pow 48)).and
        ((nd.kind.blt 4).and (p.blt 1048576)))))
      then pack l p.succ (add 104 G p c) (add 48 Q p x) else none) nd.code (nd.kind.add ((4).mul nd.id))

theorem pack_ok {l : List Node} {p G Q G' Q' : Nat} (h : pack l p G Q = some (G', Q')) (hp : p ≤ 1048576) :
    p + l.length ≤ 1048576 ∧ (∀ j, (j < p ∨ p + l.length ≤ j) → slot 104 G' j = slot 104 G j ∧ slot 48 Q' j = slot 48 Q j) ∧
      ∀ k nd, l[k]? = some nd → slot 104 G' (p + k) = nd.code ∧ slot 48 Q' (p + k) = nd.kind + 4 * nd.id ∧ nd.kind < 4 := by
  induction l generalizing p G Q with
  | nil => simp_all [pack]
  | cons nd l ih =>
    simp only [pack, cond_eq_ite] at h
    split at h
    · next ok =>
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at ok
      obtain ⟨g, q, lg, lq, kind, lt⟩ := ok
      obtain ⟨len, keep, val⟩ := ih h lt
      have here := fun j => And.intro (slot_add (w := 104) (j := j) lg g) (slot_add (w := 48) (j := j) lq q)
      refine ⟨by simp; omega, fun j hj => ?_, fun k nd' hk => ?_⟩
      · rw [List.length_cons] at hj
        rw [(keep j (by omega)).1, (keep j (by omega)).2, (here j).1, (here j).2, if_neg (by omega), if_neg (by omega)]
        exact ⟨rfl, rfl⟩
      · rcases k with _ | k
        · obtain rfl : nd = nd' := by simpa using hk
          rw [Nat.add_zero, (keep p (by omega)).1, (keep p (by omega)).2, (here p).1, (here p).2, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl, kind⟩
        · have := val k nd' (by simpa using hk)
          rwa [show p + (k + 1) = p.succ + k by omega]
    · simp at h

/-- `pack`, with rows of 256 nodes: this is faster, because a number is copied each time that something is added to it.
`g` and `q` are row `b` up to node `i`, and `G` and `Q` have the rows before. -/
def rows : List Node → (b i g q G Q : Nat) → Option (Nat × Nat)
  | [], b, _, g, q, G, Q => some (add 26624 G b g, add 12288 Q b q)
  | nd :: l, b, i, g, q, G, Q => (fun c x =>
      bif ((slot 104 g i).beq 0).and (((slot 48 q i).beq 0).and ((c.blt ((2).pow 104)).and ((x.blt ((2).pow 48)).and
        ((nd.kind.blt 4).and (b.blt 4096)))))
      then bif i.beq 255 then (bif (slot 26624 G b).beq (slot 12288 Q b) then rows l b.succ 0 0 0 (add 26624 G b (add 104 g i c)) (add 12288 Q b (add 48 q i x)) else none)
        else rows l b i.succ (add 104 g i c) (add 48 q i x) G Q
      else none) nd.code (nd.kind.add ((4).mul nd.id))

theorem add_add {w n G b g i c : Nat} : add (w * n) G b (add w g i c) = add w (add (w * n) G b g) (n * b + i) c := by
  simp only [show ∀ w A i x, add w A i x = A ||| x <<< (w * i) from fun _ _ _ _ => rfl, Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.or_assoc]
  rw [show w * i + w * n * b = w * (n * b + i) by rw [Nat.mul_add, Nat.mul_assoc, Nat.add_comm]]

theorem add_zero {w G b : Nat} : add w G b 0 = G := by simp [show add w G b 0 = G ||| 0 <<< (w * b) from rfl]

theorem free_row {w n G b g i : Nat} (hG : G < 2 ^ (w * n * b)) (hg : g < 2 ^ (w * i)) : slot w (add (w * n) G b g) (n * b + i) = 0 := by
  refine slot_of_lt (i := n * b + i) (Nat.or_lt_two_pow (hG.trans_le (Nat.pow_le_pow_right (by decide) ?_)) ?_) (Nat.le_refl _)
  · rw [Nat.mul_add, Nat.mul_assoc]
    exact Nat.le_add_right ..
  · rw [show g.shiftLeft ((w * n).mul b) = g * 2 ^ (w * n * b) from Nat.shiftLeft_eq .., Nat.mul_add, Nat.pow_add, Nat.mul_comm, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hg (Nat.two_pow_pos _)

theorem rows_ok {l : List Node} {b i g q G Q : Nat} {r : Nat × Nat} (h : rows l b i g q G Q = some r) (hi : i < 256) (hg : g < 2 ^ (104 * i))
    (hq : q < 2 ^ (48 * i)) (hG : G < 2 ^ (104 * 256 * b)) (hQ : Q < 2 ^ (48 * 256 * b)) :
    pack l (256 * b + i) (add (104 * 256) G b g) (add (48 * 256) Q b q) = some r := by
  induction l generalizing b i g q G Q with
  | nil => exact h
  | cons nd l ih =>
    simp only [rows, cond_eq_ite] at h
    split at h
    · next ok =>
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at ok
      obtain ⟨-, -, lg, lq, kind, lt⟩ := ok
      have lg' := add_lt lg hg
      have lq' := add_lt lq hq
      simp only [pack, cond_eq_ite]
      rw [if_pos (by simpa only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] using ⟨free_row hG hg, free_row hQ hq, lg, lq, kind, by omega⟩), ← add_add, ← add_add]
      split at h
      · next last =>
        obtain rfl : i = 255 := Nat.eq_of_beq_eq_true last
        split at h
        · have := ih h (by decide) (by simp) (by simp) (add_lt lg' hG) (add_lt lq' hQ)
          rwa [add_zero, add_zero] at this
        · simp at h
      · next more =>
        have : i ≠ 255 := fun e => more (by simp [e])
        exact ih h (by omega) lg' lq' hG hQ
    · simp at h

theorem pack_of_rows {l : List Node} {r : Nat × Nat} (h : rows l 0 0 0 0 0 0 = some r) : pack l 0 0 0 = some r :=
  rows_ok h (by decide) (by simp) (by simp) (by simp) (by simp)

/-- The wire `b` is where `P` says. -/
def pinOk (Q : Nat) (s : Side) (P : Nat) (b : Bit) : Bool :=
  (fun i => (i.beq 0).not.and (((slot 48 Q (place P b)).div 4).beq i)) (ident s b)

/-- All wires that a cell reads are where `PG` and `PM` say. -/
def pinsOk? (gold : YosysModule) (mapped : Netlist) (PG PM Q : Nat) : Bool :=
  (gold.cells.all fun c => (cellPins c.spec).all (pinOk Q .gold PG)) && mapped.cells.all fun c => (partPins c).all (pinOk Q .mapped PM)

/-- What `G` and `Q` mean.  `v t` has the values of the nodes in cycle `t`. -/
structure Model (v : Nat → Val) (W : Nat → World) (G Q : Nat) : Prop where
  zero : ∀ t, v t 0 = false
  one : ∀ t, v t 1 = true
  gates : ∀ t, Gates (v t) G
  named : ∀ t p, slot 48 Q p / 4 ≠ 0 → v t p = (W t).named (slot 48 Q p / 4)
  regs : ∀ p, 2 ≤ slot 48 Q p % 4 → v 0 p = (slot 48 Q p % 4).beq 3 ∧ ∀ t, v (t + 1) p = v t (p + 1)

theorem Model.pin {v : Nat → Val} {W : Nat → World} {G Q P : Nat} {s : Side} {b : Bit} (m : Model v W G Q) (h : pinOk Q s P b = true) (t : Nat) :
    Pin.Ok (v t) ((W t).side s) (b, place P b) := by
  simp only [pinOk, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, ← Bool.not_eq_true] at h
  obtain ⟨name, h⟩ := h
  have h : slot 48 Q (place P b) / 4 = ident s b := h
  exact ⟨by rw [m.named t _ (h ▸ name), h, named_ident name], place_lt⟩

theorem model {gold : YosysModule} {mapped : Netlist} {PG PM A G Q : Nat} {more : List Ins} (packed : pack (nodes gold mapped PG PM A more) 0 0 0 = some (G, Q))
    (pins : pinsOk? gold mapped PG PM Q = true) (wf : gold.wellFormed = true) (inp : String → (w : Nat) → BVSignal w)
    (start : ∀ n, initNets gold n = (slot 1 A n).beq 1) {env : NetEnv} (hm : mapped.valid env) :
    ∃ v, Model v (fun t => world gold (exec gold inp t) (env t)) G Q := by
  let W := fun t => world gold (exec gold inp t) (env t)
  let v : Nat → Val := fun t p => (nodes gold mapped PG PM A more)[p]?.elim false (·.mean (W t))
  obtain ⟨len, keep, val⟩ := pack_ok packed (by decide)
  simp only [Nat.zero_add] at len keep val
  have zero : ∀ t, v t 0 = false := fun t => rfl
  have one : ∀ t, v t 1 = true := fun t => rfl
  have named : ∀ t p, slot 48 Q p / 4 ≠ 0 → v t p = (W t).named (slot 48 Q p / 4) := by
    intro t p hp
    cases h : (nodes gold mapped PG PM A more)[p]? with
    | none => simp [(keep p (.inr (List.getElem?_eq_none_iff.mp h))).2, slot_zero] at hp
    | some nd =>
      obtain ⟨-, q, k⟩ := val p nd h
      have : slot 48 Q p / 4 = nd.id := by omega
      rw [this] at hp ⊢
      simp only [v, h, Option.elim_some, Node.mean_named hp]
  have pin : ∀ {s P b}, pinOk Q s P b = true → ∀ t, Pin.Ok (v t) ((W t).side s) (b, place P b) := fun {s P b} h t => by
    simp only [pinOk, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, ← Bool.not_eq_true] at h
    obtain ⟨name, h⟩ := h
    have h : slot 48 Q (place P b) / 4 = ident s b := h
    exact ⟨by rw [named t _ (h ▸ name), h, named_ident name], place_lt⟩
  simp only [pinsOk?, Bool.and_eq_true, List.all_eq_true] at pins
  have block : ∀ t, Block (v t) (W t) 0 (nodes gold mapped PG PM A more) := fun t => ⟨fun k h => by simp [v, h], by simpa using len⟩
  have all : AllOk v W (nodes gold mapped PG PM A more) := by
    have source : ∀ s b t, (out s b 0).Good (v t) (W t) := fun s b t => by
      unfold out
      split <;> exact ⟨by simp [Node.Ok], rfl⟩
    refine .append (blocks_ok (fun t => (block t).append.1) ?_) (.of_good fun t => extras_good (by simpa using (block t).append.2) fun k hk => ?_)
    swap
    · simp only [v, nodes, List.getElem?_append_left hk]
    simp only [List.mem_cons, List.mem_append, List.mem_map]
    rintro f (rfl | rfl | rfl | ⟨⟨c, i⟩, hc, rfl⟩ | ⟨c, hc, rfl⟩) q bl
    · exact .of_good fun t => by simp only [List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq]; exact ⟨⟨by simp [Node.Ok], rfl⟩, ⟨by simp [Node.Ok], rfl⟩⟩
    · exact .of_good fun t => by simp only [List.mem_map]; rintro _ ⟨b, -, rfl⟩; exact source ..
    · exact .of_good fun t => by simp only [List.mem_map]; rintro _ ⟨b, -, rfl⟩; exact source ..
    · have hi := List.mem_zipIdx_iff_getElem?.mp hc
      have mem := List.mem_of_getElem? hi
      refine cellNodes_ok (name := c.name) (fun t => rfl) zero one (fun b hb t => pin (pins.1 c mem b hb) t) (fun r hr n hn => ?_)
        ((exec_valid wf inp).1.2 c mem) (fun t => ?_) bl
      · rw [← start]
        exact exec_start wf inp r (List.mem_filterMap.mpr ⟨c, mem, hr⟩) _ hn
      · have e : specAt gold i = c.spec := by simp [specAt, hi]
        have holds := exec_holds wf inp t
        obtain ⟨n, c⟩ := c
        cases c with
        | mem w size off abits ib wps rps =>
          refine ⟨(exec gold inp t).2 (.mem w size off abits ib wps rps) w, fun rp hrp => ?_, fun f p r b => ?_⟩
          · exact holds _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mem, List.mem_map.mpr ⟨rp, hrp, rfl⟩⟩))
          · simp only [W, world, e]
            rfl
        | _ => trivial
    · exact partNodes_ok (fun t => rfl) zero one (fun b hb t => pin (pins.2 c hc b hb) t) (hm c hc) bl
  refine ⟨v, zero, one, fun t p hp => ?_, named, fun p hp => ?_⟩
  · cases h : (nodes gold mapped PG PM A more)[p]? with
    | none => simp [(keep p (.inr (List.getElem?_eq_none_iff.mp h))).1, slot_zero] at hp
    | some nd =>
      have := all.ok t nd (List.mem_of_getElem? h)
      rw [Node.Ok, ← (val p nd h).1] at this
      simpa only [v, h, Option.elim_some] using this hp
  · cases h : (nodes gold mapped PG PM A more)[p]? with
    | none => simp [(keep p (.inr (List.getElem?_eq_none_iff.mp h))).2, slot_zero] at hp
    | some nd =>
      obtain ⟨-, q, k⟩ := val p nd h
      have : slot 48 Q p % 4 = nd.kind := by omega
      rw [this] at hp ⊢
      obtain ⟨first, nd', h', next⟩ := all.regs p nd h (by omega)
      simp only [v, h, h', Option.elim_some]
      exact ⟨first, next⟩

end Graphiti.AtomicActions.Ecp5
