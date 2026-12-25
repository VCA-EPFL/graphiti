/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Micro

/-!
# The execute stage

From the bits in the queue `d`, what the instruction does (`steps`): the next address, the word
that `x` keeps, and what is left to do.

Each word is a choice between a few candidates: the operands, the bitwise operation, the first half
of a shift.  They are written so that each bit of a choice looks at few nets, with one of them
(`split`) between two halves: this is what one slice of the FPGA computes.  There are two
adders, for the result and for a comparison.
-/

namespace Graphiti.AtomicActions.Rv32.Execute

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open Datapath (even_eq field)

/-! ## The nets -/

/-- What `d` shows, in the order of `microOf`. -/
def d := 9000
def minus := d + 259
def isLd := d + 263
def isSt := d + 264
def late := d + 265
def legal := d + 282

/-- Inner nets. -/
def m := 9400

def a := m
def b := m + 40
def c := m + 80
/-- `b`, or its inverse to subtract. -/
def b' := m + 120
/-- The sum of 34 bits, and the one of 33 bits for the comparison. -/
def total := m + 160
def result := total + 1
def isLess := total + 33
def most := m + 200
def far := m + 240
def fill := m + 280
def taken := m + 281
def bitwise := m + 320

/-- The pointer of an indirect jump: an even number. -/
def pointer : List Bit := constBits 1 0 ++ bus 31 (result + 1)

/-- What goes into the queue `e`, in the order of `todoOf`. -/
def bits : List Bit := [.net (m + 282)] ++ (bus 30 (result + 2) ++ (bus 3 (d + 256) ++ (bus 2 result ++
  ([.net isSt] ++ ([.net (m + 283)] ++ (bus 4 (m + 284) ++ [.net fill, .net isLd]))))))

/-! ## The gates -/

/-- One word out of four. -/
def mux4 (x₀ x₁ x₂ x₃ s₁ s₀ n z : Nat) : List Cell := open Gate in [
  mux 32 (bus 32 x₀) (bus 32 x₁) s₀ n, mux 32 (bus 32 x₂) (bus 32 x₃) s₀ (n + 40),
  mux 32 (bus 32 n) (bus 32 (n + 40)) s₁ z]

def operands : List Cell :=
  mux4 d (d + 96) (d + 64) (d + 128) (d + 276) (d + 277) (m + 400) a ++
  mux4 (d + 32) (d + 96) (d + 64) (d + 160) (d + 278) (d + 279) (m + 480) b ++
  mux4 (d + 32) (d + 96) (d + 64) (d + 192) (d + 280) (d + 281) (m + 560) c

def sums : List Cell := open Gate in [
  xor 32 (bus 32 b) (List.replicate 32 (.net minus)) b',
  mux 1 [.net (a + 31)] [.zero] (d + 260) (m + 290), mux 1 [.net (b' + 31)] [.one] (d + 260) (m + 291),
  add 34 (.one :: (bus 32 a ++ [.net (m + 290)])) (.net minus :: (bus 32 b' ++ [.net (m + 291)])) total,
  add 33 (bus 32 a ++ [.net (m + 290)]) (bus 32 b' ++ [.net (m + 291)]) most,
  -- the jump
  not isLess (m + 292), all [most + 32, m + 292] (m + 293), all [d + 274, m + 293] (m + 294),
  mux 1 [.net (m + 294)] [.net isLess] (d + 275) (m + 295), xor 1 [.net (m + 295)] [.net (d + 273)] taken]

def words : List Cell := open Gate in [
  xor 32 (bus 32 a) (bus 32 b') (m + 640),
  ⟨"or", .binary .or false false 32 32 32 (bus 32 a) (bus 32 b') (bus 32 (m + 680))⟩,
  ⟨"and", .binary .and false false 32 32 32 (bus 32 a) (bus 32 b') (bus 32 (m + 720))⟩,
  mux 32 (bus 32 (m + 640)) (bus 32 (m + 680)) (d + 266) (m + 760),
  mux 32 (bus 32 (m + 720)) (bus 32 b') (d + 266) (m + 800),
  mux 32 (bus 32 (m + 760)) (bus 32 (m + 800)) (d + 267) (m + 840),
  mux 32 (bus 32 c) (constBits 32 0) (d + 266) (m + 880),
  mux 32 (bus 32 (m + 840)) (bus 32 (m + 880)) (d + 268) bitwise,
  -- the first half of a shift
  all [d + 261, d + 269, a + 31] fill, mux 32 (bus 32 a) (bus 32 a).reverse (d + 270) (m + 920),
  mux 32 (bus 32 (m + 920)) (bus 16 (m + 936) ++ List.replicate 16 (.net fill)) (b + 4) far,
  any [d + 269, d + 270] (m + 296)]

def rest : List Cell := open Gate in [
  any [isLd, isSt] (m + 297), not (m + 297) (m + 282), all [d + 270, late] (m + 283),
  mux 4 (constBits 4 0) (bus 4 b) late (m + 284), not late (m + 298)]

def cells : List Cell := operands ++ sums ++ words ++ rest

/-! ## What they compute -/

/-- What `d` shows. -/
abbrev micro (env : NetEnv) (t : Nat) : Micro := microOf (evalBitsW env t 284 (bus 284 d))

section

variable {env : NetEnv} {t : Nat}

/-- What `d` says, on the nets. -/
theorem micro_eq : micro env t =
    let net := fun k => evalBitsW env t 1 [.net (d + k)]
    let word := fun k => evalBitsW env t 32 (bus 32 (d + k))
    { a := pick (net 276) (net 277) (word 0) (word 96) (word 64) (word 128)
      b := pick (net 278) (net 279) (word 32) (word 96) (word 64) (word 160)
      c := pick (net 280) (net 281) (word 32) (word 96) (word 64) (word 192)
      pc4 := word 192, target := word 224, f3 := evalBitsW env t 3 (bus 3 (d + 256)), minus := net 259
      uns := net 260, alt := net 261, jalr := net 262, ld := net 263, st := net 264, late := net 265
      op := evalBitsW env t 3 (bus 3 (d + 266)), right := net 269, left := net 270, less := net 271
      sum := net 272, t := evalBitsW env t 3 (bus 3 (d + 273)), legal := net 282 } := by
  have h := fun i n (h : i + n ≤ 284) => bus_part (env := env) (t := t) (lo := d) i h
  simp only [micro, microOf, ← bus_one, h, Nat.reduceAdd, Nat.reduceLeDiff]

theorem flip {m : BitVec 1} {y : Word} : (y ^^^ if m = 1#1 then BitVec.allOnes 32 else 0#32) =
    if m = 1#1 then ~~~y else y := by
  rcases bit_cases m with rfl | rfl
  · simp
  · simp only [ite_true, BitVec.xor_allOnes]

theorem sign {f : BitVec 1} {x : BitVec 16} : (if f = 1#1 then BitVec.allOnes 16 else 0#16) ++ x =
    (f ++ x).signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have b : ∀ k, (f ++ x).getLsbD k = if k < 16 then x.getLsbD k else f.getLsbD (k - 16) :=
    fun k => BitVec.getLsbD_append
  simp only [BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last, b, BitVec.getLsbD_append]
  rcases bit_cases f with rfl | rfl <;>
    simp only [BitVec.reduceEq, ite_false, ite_true, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero] <;> grind

theorem test_eq {x y : Bool} {p l z : BitVec 1} : (if .ofBool y = 1#1 then l else .ofBool x &&& (p &&& ~~~l)) ^^^ z =
    (if y then l else if x then p &&& ~~~l else 0#1) ^^^ z := by
  cases x <;> cases y <;> simp

theorem mux4_eq {x₀ x₁ x₂ x₃ s₁ s₀ n z : Nat} (h : ∀ c ∈ mux4 x₀ x₁ x₂ x₃ s₁ s₀ n z, cellValid env c) :
    evalBitsW env t 32 (bus 32 z) = pick (evalBitsW env t 1 [.net s₁]) (evalBitsW env t 1 [.net s₀])
      (evalBitsW env t 32 (bus 32 x₀)) (evalBitsW env t 32 (bus 32 x₁)) (evalBitsW env t 32 (bus 32 x₂))
      (evalBitsW env t 32 (bus 32 x₃)) := by
  gates! [mux4] at h
  simp only [h, pick]

end

variable {env : NetEnv} (h : ∀ c ∈ cells, cellValid env c) (t : Nat)
include h

theorem operands_eq : evalBitsW env t 32 (bus 32 a) = (micro env t).a ∧
    evalBitsW env t 32 (bus 32 b) = (micro env t).b ∧ evalBitsW env t 32 (bus 32 c) = (micro env t).c := by
  simp only [cells, operands, List.forall_mem_append] at h
  rw [mux4_eq h.1.1.1.1.1, mux4_eq h.1.1.1.1.2, mux4_eq h.1.1.1.2, micro_eq]
  exact ⟨rfl, rfl, rfl⟩

theorem sums_eq : let net := fun k => evalBitsW env t 1 [.net k]
    evalBitsW env t 32 (bus 32 b') = (if (micro env t).minus = 1#1 then ~~~(micro env t).b else (micro env t).b) ∧
    evalBitsW env t 32 (bus 32 result) = (micro env t).result ∧ net isLess = (micro env t).isLess ∧
    net taken = (micro env t).taken := by
  obtain ⟨ha, hb, -⟩ := operands_eq h t
  have h : ∀ c ∈ sums, cellValid env c := fun c hc => h c (by simp [cells, hc])
  gates! [sums] at h
  have a₃ : evalBitsW env t 1 [.net (a + 31)] = _ := bus_bit (w := 32) 31 (by omega)
  have b₃ : evalBitsW env t 1 [.net (b' + 31)] = _ := bus_bit (w := 32) 31 (by omega)
  have r : evalBitsW env t 32 (bus 32 result) = _ := bus_part (w := 34) 1 (by omega)
  have l : evalBitsW env t 1 [.net isLess] = _ := bus_bit (w := 34) (lo := total) 33 (by omega)
  have p : evalBitsW env t 1 [.net (most + 32)] = _ := bus_part (w := 33) (n := 1) 32 (by omega)
  have cat : ∀ (n : Nat) (x : Bit), evalBitsW env t 33 (bus 32 n ++ [x]) =
    evalBitsW env t 1 [x] ++ evalBitsW env t 32 (bus 32 n) := fun n x => append_eq (m := 1) (n := 32) bus_length
  have t₀ : evalBitsW env t 1 [.net (d + 273)] = _ := bus_bit (w := 3) (lo := d + 273) 0 (by omega)
  have t₁ : evalBitsW env t 1 [.net (d + 274)] = _ := bus_bit (w := 3) (lo := d + 273) 1 (by omega)
  have t₂ : evalBitsW env t 1 [.net (d + 275)] = _ := bus_bit (w := 3) (lo := d + 273) 2 (by omega)
  have mi : (micro env t).minus = evalBitsW env t 1 [.net minus] := by rw [micro_eq]; rfl
  have un : (micro env t).uns = evalBitsW env t 1 [.net (d + 260)] := by rw [micro_eq]
  have hb' : evalBitsW env t 32 (bus 32 b') = if (micro env t).minus = 1#1 then ~~~(micro env t).b
      else (micro env t).b := by
    rw [h.1, hb, eval_replicate, flip, mi]
  have hr : evalBitsW env t 34 (bus 34 total) = (micro env t).total := by
    rw [h.2.2.2.1, Alu.wrap_eq, Alu.wrap_eq, h.2.1, h.2.2.1, a₃, b₃, hb', ha, ← mi, ← un]
    rfl
  have hp : evalBitsW env t 1 [.net (most + 32)] =
      Alu.atMost (micro env t).minus (micro env t).uns (micro env t).a (micro env t).b := by
    rw [p, h.2.2.2.2.1, cat, cat, h.2.1, h.2.2.1, a₃, b₃, hb', ha, ← un]
    rfl
  have hl : evalBitsW env t 1 [.net isLess] = (micro env t).isLess := by
    rw [l, hr, BitVec.getLsbD_eq_getElem (by omega), Micro.isLess]
  refine ⟨hb', by rw [r, hr, Micro.result], hl, ?_⟩
  obtain ⟨-, -, -, -, -, h₁, h₂, h₃, h₄, h₅⟩ := h
  dsimp only
  rw [h₅, h₄, h₃, h₂, h₁, hp, hl, t₀, t₁, t₂, test_eq, Micro.taken, micro_eq]

theorem words_eq : evalBitsW env t 32 (bus 32 bitwise) = (micro env t).bitwise ∧
    evalBitsW env t 1 [.net fill] = (micro env t).fill ∧
    evalBitsW env t 32 (bus 32 far) = firstShift (micro env t).left ((micro env t).b.extractLsb' 4 1)
      (micro env t).fill (micro env t).a ∧
    evalBitsW env t 1 [.net (m + 296)] = (micro env t).right ||| (micro env t).left := by
  obtain ⟨ha, hb, hc⟩ := operands_eq h t
  have hb' := (sums_eq h t).1
  have h : ∀ c ∈ words, cellValid env c := fun c hc => h c (by simp [cells, hc])
  gates! [words] at h
  have a₃ : evalBitsW env t 1 [.net (a + 31)] = _ := bus_bit (w := 32) 31 (by omega)
  have b₄ : evalBitsW env t 1 [.net (b + 4)] = _ := bus_part (w := 32) (n := 1) 4 (by omega)
  have o₀ : evalBitsW env t 1 [.net (d + 266)] = _ := bus_bit (w := 3) (lo := d + 266) 0 (by omega)
  have o₁ : evalBitsW env t 1 [.net (d + 267)] = _ := bus_bit (w := 3) (lo := d + 266) 1 (by omega)
  have o₂ : evalBitsW env t 1 [.net (d + 268)] = _ := bus_bit (w := 3) (lo := d + 266) 2 (by omega)
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := h
  have hf : evalBitsW env t 1 [.net fill] = (micro env t).fill := by
    rw [h₉, a₃, ha, micro_eq]
    rfl
  have cat := append_eq (env := env) (t := t) (m := 16) (l' := List.replicate 16 (.net fill)) (bus_length (w := 16) (lo := m + 936))
  have hi : evalBitsW env t 16 (bus 16 (m + 936)) = _ := bus_part (w := 32) (lo := m + 920) (n := 16) 16 (by omega)
  have op : (micro env t).op = evalBitsW env t 3 (bus 3 (d + 266)) := by rw [micro_eq]
  have left : (micro env t).left = evalBitsW env t 1 [.net (d + 270)] := by rw [micro_eq]
  have right : (micro env t).right = evalBitsW env t 1 [.net (d + 269)] := by rw [micro_eq]
  refine ⟨?_, hf, ?_, ?_⟩
  · simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, o₀, o₁, o₂, ha, hb', hc, Micro.bitwise, op, ofBool_eq_one]
  · simp only [h₁₀, h₁₁, b₄, cat, hi, hb, eval_replicate, hf, Alu.reverse_eq, ha, left, firstShift, sign]
  · rw [left, right, h₁₂]

/-- What goes into `e`. -/
theorem todo_eq : todoOf (evalBitsW env t 44 bits) = (micro env t).todo := by
  obtain ⟨-, hb, -⟩ := operands_eq h t
  obtain ⟨-, hr, -, -⟩ := sums_eq h t
  have hf := (words_eq h t).2.1
  have h : ∀ c ∈ rest, cellValid env c := fun c hc => h c (by simp [cells, hc])
  gates! [rest] at h
  obtain ⟨-, -, h₃, h₄, -⟩ := h
  have high : evalBitsW env t 30 (bus 30 (result + 2)) = _ := bus_part (w := 32) 2 (by omega)
  have low : evalBitsW env t 2 (bus 2 result) = _ := bus_part (w := 32) (lo := result) 0 (by omega)
  have amount : evalBitsW env t 4 (bus 4 b) = _ := bus_part (w := 32) (lo := b) 0 (by omega)
  have parts : todoOf (evalBitsW env t 44 bits) =
      let mem := memOf (evalBitsW env t 30 (bus 30 (result + 2))) (evalBitsW env t 3 (bus 3 (d + 256)))
        (evalBitsW env t 2 (bus 2 result))
      if evalBitsW env t 1 [.net isLd] = 1#1 then mem 0#1 else if evalBitsW env t 1 [.net isSt] = 1#1 then mem 1#1
      else .done (lastShift (evalBitsW env t 1 [.net (m + 283)]) (evalBitsW env t 1 [.net fill])
        (evalBitsW env t 4 (bus 4 (m + 284)))) := by
    simp only [todoOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
    rfl
  dsimp only at hr parts
  rw [parts, high, low, hr, hf, h₃, h₄, amount, hb, Micro.todo, Micro.turn, Micro.amount, micro_eq]
  rfl

/-- The bit that is there to be known early. -/
theorem todo_ok (one : (micro env t).ld &&& (micro env t).st = 0#1) : TodoOk (evalBitsW env t 44 bits) := by
  have h : ∀ c ∈ rest, cellValid env c := fun c hc => h c (by simp [cells, hc])
  gates! [rest] at h
  rw [micro_eq] at one
  simp only [TodoOk, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  exact ⟨(h.2.1 t).trans (congrArg _ (h.1 t)), one⟩

/-- The next address, from the wires that go to `p`. -/
theorem next_eq : (if evalBitsW env t 1 [.net taken] = 1#1 then evalBitsW env t 32 (bus 32 (d + 224)) else
    if evalBitsW env t 1 [.net (d + 262)] = 1#1 then evalBitsW env t 32 pointer else
      evalBitsW env t 32 (bus 32 (d + 192))) = (micro env t).next := by
  obtain ⟨-, hr, -, ht⟩ := sums_eq h t
  have even : evalBitsW env t 32 pointer = _ := even_eq
  dsimp only at hr ht
  rw [even, hr, ht, Micro.next, micro_eq]

/-- The word that `x` keeps, from the wires that go there. -/
theorem choice_eq : (⟨evalBitsW env t 1 [.net (d + 272)], evalBitsW env t 1 [.net (m + 296)],
    evalBitsW env t 1 [.net (d + 271)], evalBitsW env t 32 (bus 32 result), evalBitsW env t 32 (bus 32 far),
    evalBitsW env t 32 (bus 32 bitwise), evalBitsW env t 1 [.net isLess]⟩ : Board.Choice) = (micro env t).choice := by
  obtain ⟨-, hr, hl, -⟩ := sums_eq h t
  obtain ⟨w₁, -, w₃, w₄⟩ := words_eq h t
  dsimp only at hr hl
  rw [hr, hl, w₁, w₃, w₄, Micro.choice, micro_eq]

/-- **The gates do what the bits stand for.** -/
theorem steps (on : evalBitsW env t 1 [.net legal] = 1#1) (kept : Kept (evalBitsW env t 284 (bus 284 d))) :
    Pipeline.Steps (micro env t).token ((micro env t).next, ⟨(micro env t).late = 0#1, (micro env t).choice.word⟩)
      (todoOf (evalBitsW env t 44 bits)) := by
  rw [todo_eq h]
  exact Micro.steps (by rw [micro_eq]; exact on) kept.1

end Graphiti.AtomicActions.Rv32.Execute

#print axioms Graphiti.AtomicActions.Rv32.Execute.steps
#print axioms Graphiti.AtomicActions.Rv32.Execute.todo_eq
#print axioms Graphiti.AtomicActions.Rv32.Execute.next_eq
#print axioms Graphiti.AtomicActions.Rv32.Execute.choice_eq
