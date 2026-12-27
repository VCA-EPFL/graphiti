/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Rtlil

/-!
# The nodes of a netlist for the ECP5

`partNodes` gives the block of nodes of a part, and `partNodes_ok` says that they are right in every cycle.  Nothing is known here about what
a memory shows: its nodes have no gates.
-/

namespace Graphiti.AtomicActions.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json

/-- The table for the next value of a register, from the inputs `q di ce lsr`. -/
def nextTable (set : Bool) : Enable → Nat
  | .low _ => bif set then 0xFFAC else 0x00AC
  | _ => bif set then 0xFFCA else 0x00CA

theorem nextTable_lt {set : Bool} {ce : Enable} : nextTable set ce < 65536 := by
  cases set <;> cases ce <;> simp [nextTable]

theorem nextTable_lut {set : Bool} {ce : Enable} {q d e l : Bool} :
    lut (nextTable set ce) q d e l = if l then set else if (match ce with | .low _ => !e | _ => e) then d else q := by
  have h : ∀ set q d e l : Bool, lut (bif set then 0xFFAC else 0x00AC) q d e l = (if l then set else if !e then d else q) ∧
      lut (bif set then 0xFFCA else 0x00CA) q d e l = (if l then set else if e then d else q) := by decide
  cases ce
  · exact (h ..).2
  · exact (h ..).2
  · exact (h ..).1

def Enable.node (P : Bit → Nat) : Enable → Nat
  | always => 1
  | high b | low b => P b

def Enable.pins : Enable → List Bit
  | always => []
  | high b | low b => [b]

def Enable.value (v : Bit → Bool) : Enable → Bool
  | always => true
  | high b | low b => v b

def partNodes (P : Bit → Nat) (c : Cell) (pos : Nat) : List Node :=
  match c with
  | .lut4 init a b c d y => bif init.ble 65535 then [out .mapped y (code init (P a) (P b) (P c) (P d))] else []
  | .pfumx blut alut c0 y => [out .mapped y (code MUX (P blut) (P alut) (P c0) 0)]
  | .l6mux21 d0 d1 sd y => [out .mapped y (code MUX (P d0) (P d1) (P sd) 0)]
  | .ccu2c init0 init1 cin a0 b0 c0 d0 a1 b1 c1 d1 s0 s1 cout =>
    bif init0.ble 65535 && init1.ble 65535 then
      let p := fun init a b c d (W : World) => let v := bit W.mapped; lut init (v a) (v b) (v c) (v d)
      let g := fun init a b (W : World) => let v := bit W.mapped; lut init (v a) (v b) false false
      let m := fun W => if p init0 a0 b0 c0 d0 W then bit W.mapped cin else g init0 a0 b0 W
      [inner (p init0 a0 b0 c0 d0) (code init0 (P a0) (P b0) (P c0) (P d0)), inner (g init0 a0 b0) (code init0 (P a0) (P b0) 0 0),
        inner (p init1 a1 b1 c1 d1) (code init1 (P a1) (P b1) (P c1) (P d1)), inner (g init1 a1 b1) (code init1 (P a1) (P b1) 0 0),
        inner m (code MUX pos.succ (P cin) pos 0),
        out .mapped s0 (code XOR pos (P cin) 0 0), out .mapped s1 (code XOR (pos.add 2) (pos.add 4) 0 0),
        out .mapped cout (code MUX (pos.add 3) (pos.add 4) (pos.add 2) 0)]
    else []
  | .ff set ce _ lsr di q =>
    register .mapped set q (fun W => let v := bit W.mapped; if v lsr then set else if ce.on v then v di else v q)
      (code (nextTable set ce) (P q) (P di) (ce.node P) (P lsr))
  | .dpr16x4 _ _ _ _ _ _ o => o.map fun y => out .mapped y 0

/-- The wires that a part reads. -/
def partPins : Cell → List Bit
  | .lut4 _ a b c d _ => [a, b, c, d]
  | .pfumx a b c _ | .l6mux21 a b c _ => [a, b, c]
  | .ccu2c _ _ cin a0 b0 c0 d0 a1 b1 c1 d1 .. => [cin, a0, b0, c0, d0, a1, b1, c1, d1]
  | .ff _ ce _ lsr di q => ce.pins ++ [lsr, di, q]
  | .dpr16x4 _ _ wre wad di rad _ => wre :: wad ++ di ++ rad

theorem partNodes_ok {env : NetEnv} {v : Nat → Val} {W : Nat → World} {P : Bit → Nat} {pos : Nat} {c : Cell}
    (hW : ∀ t, (W t).mapped = env t) (h0 : ∀ t, v t 0 = false) (h1 : ∀ t, v t 1 = true)
    (pins : ∀ b ∈ partPins c, ∀ t, Pin.Ok (v t) (W t).mapped (b, P b)) (hc : c.Holds env)
    (block : ∀ t, Block (v t) (W t) pos (partNodes P c pos)) : AllOk v W (partNodes P c pos) := by
  have e : ∀ t, evalBit env t = bit (W t).mapped := fun t => by rw [hW]; exact funext fun _ => evalBit_eq_bit
  simp only [Cell.Holds, e] at hc
  cases c <;> simp only [partPins, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq] at pins
  case lut4 init a b c d y =>
    refine .guard block fun h _ => .of_good fun t => ?_
    obtain ⟨pa, pb, pc, pd⟩ := pins
    simp only [List.mem_singleton, forall_eq]
    refine out_good ?_
    rw [gate_code (by simpa [Nat.lt_succ_iff] using h) (pa t).2 (pb t).2 (pc t).2 (pd t).2, (pa t).1, (pb t).1, (pc t).1, (pd t).1]
    exact hc t
  case pfumx a b c y | l6mux21 a b c y =>
    refine .of_good fun t => ?_
    obtain ⟨pa, pb, pc⟩ := pins
    simp only [partNodes, List.mem_singleton, forall_eq]
    refine out_good ?_
    rw [gate_code (by decide) (pa t).2 (pb t).2 (pc t).2 (by decide), (pa t).1, (pb t).1, (pc t).1]
    simp only [luts]
    exact hc t
  case ccu2c init0 init1 cin a0 b0 c0 d0 a1 b1 c1 d1 s0 s1 cout =>
    refine .guard block fun h block => .of_good fun t => ?_
    obtain ⟨pc, pa0, pb0, pc0, pd0, pa1, pb1, pc1, pd1⟩ := pins
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨n0, l0, block⟩ := (block t).cons
    obtain ⟨n1, l1, block⟩ := block.cons
    obtain ⟨n2, l2, block⟩ := block.cons
    obtain ⟨n3, l3, block⟩ := block.cons
    obtain ⟨n4, l4, -⟩ := block.cons
    obtain ⟨h0', h1', h2'⟩ := hc t
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq]
    refine ⟨inner_good ?_, inner_good ?_, inner_good ?_, inner_good ?_, inner_good ?_, out_good ?_, out_good ?_, out_good ?_⟩
    · rw [gate_code (by omega) (pa0 t).2 (pb0 t).2 (pc0 t).2 (pd0 t).2, (pa0 t).1, (pb0 t).1, (pc0 t).1, (pd0 t).1]
    · rw [gate_code (by omega) (pa0 t).2 (pb0 t).2 (by decide) (by decide), (pa0 t).1, (pb0 t).1, h0]
    · rw [gate_code (by omega) (pa1 t).2 (pb1 t).2 (pc1 t).2 (pd1 t).2, (pa1 t).1, (pb1 t).1, (pc1 t).1, (pd1 t).1]
    · rw [gate_code (by omega) (pa1 t).2 (pb1 t).2 (by decide) (by decide), (pa1 t).1, (pb1 t).1, h0]
    · rw [gate_code (by decide) l1 (pc t).2 l0 (by decide)]
      simp only [luts, n0, n1, (pc t).1]
      rfl
    · rw [gate_code (by decide) l0 (pc t).2 (by decide) (by decide)]
      simp only [luts, n0, (pc t).1]
      exact h0'
    · rw [gate_code (by decide) l2 l4 (by decide) (by decide)]
      simp only [luts]
      refine h1'.trans ?_
      exact congrArg₂ _ n2.symm n4.symm
    · rw [gate_code (by decide) l3 l4 l2 (by decide)]
      simp only [luts, show v t (pos.add 2) = _ from n2, show v t (pos.add 3) = _ from n3, show v t (pos.add 4) = _ from n4]
      exact h2'
  case ff set ce clk lsr di q =>
    obtain ⟨pe, pl, pd, pq⟩ := pins
    refine register_ok (fun n e => ?_) (fun t => hc.2 t) fun t => ?_
    · rw [← hc.1, e]
      rfl
    · have node : v t (ce.node P) = ce.value (bit (W t).mapped) ∧ ce.node P < 1048576 := by
        cases ce with
        | always => exact ⟨h1 t, by simp [Enable.node]⟩
        | high b | low b => simpa [Pin.Ok, Enable.node, Enable.value] using pe _ (.head _) t
      rw [gate_code nextTable_lt (pq t).2 (pd t).2 node.2 (pl t).2, (pq t).1, (pd t).1, (pl t).1, node.1]
      rw [nextTable_lut]
      cases ce <;> rfl
  case dpr16x4 =>
    refine .of_good fun t => ?_
    simp only [partNodes, List.mem_map]
    rintro _ ⟨y, -, rfl⟩
    unfold out
    split <;> exact ⟨by simp [Node.Ok], rfl⟩

end Graphiti.AtomicActions.Ecp5
