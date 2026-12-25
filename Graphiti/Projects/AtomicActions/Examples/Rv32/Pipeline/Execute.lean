/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Todos
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Board
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Micro
import Graphiti.Projects.AtomicActions.Examples.Rv32.Datapath

/-!
# The execute stage

From the bits in the queue `d`, what the instruction does (`steps`): the next address, the
value to write, and the request to the memory.  The ALU computes the address too.
-/

namespace Graphiti.AtomicActions.Rv32.Execute

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open Datapath hiding cells n next value rd loads

/-! ## The nets -/

/-- What `d` shows, in the order of `microOf`. -/
def d := 9000
def isBr := d + 136
def isReq := d + 137
def isSt := d + 138
def legal := d + 139

/-- The ALU, with the sum on `bus 32 sum`. -/
def y := 3000
def sum := y + 201

/-- Inner nets. -/
def m := 9200

/-- "Jump to the target." -/
def jump := m + 1
def off := m + 2
def value := 9300

/-- The request: a multiple of 4, the data, the bytes. -/
def address : List Bit := constBits 2 0 ++ bus 30 (sum + 2)
def data := m + 200
def lane := m + 30

/-- The pointer of an indirect jump: an even number. -/
def pointer : List Bit := constBits 1 0 ++ bus 31 (sum + 1)

/-- What goes into the queue `e`, in the order of `todoOf`. -/
def newBits : List Bit := [.net isReq] ++ address ++ bus 32 data ++ bus 4 lane ++ [.net isSt] ++
  bus 3 (d + 128) ++ bus 2 off

/-! ## The gates -/

def results : List Cell := [
  and1 isBr (y + 32) m, or1 m (d + 135) jump,
  ⟨"exec_value", .mux 32 (bus 32 y) (bus 32 (d + 64)) [.net (d + 134)] (bus 32 value)⟩]

def requests : List Cell := [
  shiftBits off (d + 128) (m + 10),
  ⟨"off", .binary .add false false 2 2 2 (bus 2 d) (bus 2 (d + 32)) (bus 2 off)⟩,
  ⟨"exec_data", .binary .shl false false 32 5 32 (bus 32 (d + 64)) (bus 5 (m + 10)) (bus 32 data)⟩,
  ⟨"exec_bytes", .mux 4 (constBits 4 1) (constBits 4 3) [.net (d + 128)] (bus 4 (m + 20))⟩,
  ⟨"exec_lanes", .binary .shl false false 4 2 4 (bus 4 (m + 20)) (bus 2 off) (bus 4 (m + 25))⟩,
  ⟨"exec_sel", .mux 4 (bus 4 (m + 25)) (constBits 4 15) [.net (d + 129)] (bus 4 lane)⟩]

def cells : List Cell :=
  Alu.core (d + 128) (.net (d + 133)) (.net (d + 131)) (.net (d + 132)) d (d + 32) y ++
    results ++ requests

/-! ## What they compute -/

variable {env : NetEnv} (h : ∀ c ∈ cells, cellValid env c) (t : Nat)

/-- What `d` shows. -/
abbrev micro (env : NetEnv) (t : Nat) : Micro := microOf (evalBitsW env t 140 (bus 140 d))

include h

theorem results_eq : let net := fun w l => evalBitsW env t w l
    let u := micro env t
    (if net 1 [.net (d + 134)] = 1#1 then net 32 pointer else if net 1 [.net jump] = 1#1 then
      net 32 (bus 32 (d + 64)) else net 32 (bus 32 (d + 96))) = u.next ∧
    net 32 (bus 32 value) = u.value ∧ net 32 (bus 32 sum) = u.sum := by
  simp only [cells, List.forall_mem_append] at h
  obtain ⟨⟨ha, hr⟩, -⟩ := h
  obtain ⟨a₁, a₂, a₃⟩ := Alu.core_eq ha t
  gates [results, and1, or1] at hr
  have even : evalBitsW env t 32 pointer = _ := even_eq
  dsimp only at a₁ a₂ a₃
  dsimp only
  rw [micro, micro_eq, even]
  simp only [Micro.next, Micro.value, Micro.sum, Micro.taken, hr, isBr, sum, a₁, a₂, a₃, and_self, and_true]
  rfl

theorem request_eq : let net := fun w l => evalBitsW env t w l
    let u := micro env t
    (⟨net 32 address, net 32 (bus 32 data), net 4 (bus 4 lane), net 1 [.net isSt] = 1#1⟩ : DMemReq) =
      u.request ∧ net 2 (bus 2 off) = u.off := by
  have s : evalBitsW env t 32 (bus 32 sum) = _ := (results_eq h t).2.2
  simp only [cells, List.forall_mem_append] at h
  have h := h.2
  rw [requests, List.forall_mem_cons] at h
  have sh := shift_eq (t := t) h.1
  replace h := h.2
  gates [constBits_eq] at h
  have b₀ := bus_bit (env := env) (t := t) (w := 3) (lo := d + 128) 0 (by omega)
  have b₁ := bus_bit (env := env) (t := t) (w := 3) (lo := d + 128) 1 (by omega)
  have align : evalBitsW env t 32 address = _ := align_eq
  have a := field (env := env) (t := t) (i := d) 0 2
  have b := field (env := env) (t := t) (i := d + 32) 0 2
  rw [Nat.add_zero] at a b b₀
  dsimp only
  rw [align, s, micro, micro_eq]
  simp only [Nat.add_assoc, Nat.reduceAdd] at b₁
  simp only [Micro.request, Micro.off, lanes, h, sh, a, b, b₀, b₁, ofBool_eq_one, isSt, and_true]
  rfl

omit h in
theorem bit_eq {w : Nat} {x : BitVec w} {k : Nat} :
    x.getLsbD k = decide (x.extractLsb' k 1 = 1#1) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← ofBool_eq_one]
  constructor <;> intro h <;> rw [← h] <;> apply BitVec.eq_of_getLsbD_eq <;> simp

omit h in
theorem todo_eq {l : List Bit} : todoOf (evalBitsW env t 75 l) =
    if evalBitsW env t 1 (l.take 1) = 1#1 then
      .mem (reqOf (evalBitsW env t 69 ((l.drop 1).take 69)))
        ⟨evalBitsW env t 3 ((l.drop 70).take 3), evalBitsW env t 2 ((l.drop 73).take 2)⟩
    else .done := by
  simp only [todoOf, bit_eq, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff, List.drop_zero,
    decide_eq_true_eq]

/-- What goes into `e`. -/
theorem new_eq : todoOf (evalBitsW env t 75 newBits) =
    if (micro env t).mem = 1#1 then .mem (micro env t).request ⟨(micro env t).f3, (micro env t).off⟩
    else .done := by
  obtain ⟨r, o⟩ := request_eq h t
  dsimp only at r o
  rw [← r, ← o, micro, micro_eq, todo_eq]
  simp only [reqOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rfl

/-- **The gates do what the bits stand for.** -/
theorem steps (on : evalBitsW env t 1 [.net legal] = 1#1) :
    Pipeline.Steps (micro env t).token ((micro env t).next,
      Board.opt (~~~(micro env t).mem) (micro env t).value) (todoOf (evalBitsW env t 75 newBits)) := by
  have on : (micro env t).legal = 1#1 := by rw [micro, micro_eq]; exact on
  rw [new_eq h, Micro.token, ite_eq_left on]
  rcases bit_cases (micro env t).mem with e | e <;> simp only [e]
  · by_cases b : (micro env t).br = 1#1 <;> simp [b, Pipeline.Steps, Board.opt]
  · simp [Pipeline.Steps, Board.opt]

end Graphiti.AtomicActions.Rv32.Execute

#print axioms Graphiti.AtomicActions.Rv32.Execute.steps
