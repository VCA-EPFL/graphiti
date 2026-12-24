/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Act
import Graphiti.Projects.AtomicActions.Lowering.Gates

/-!
# The ALU

Gates only.  `f3` is the field `funct3` of the instruction, and `alt` chooses subtraction and
the arithmetic shift.  `y` is the result, `taken` says if a branch with this `funct3` is taken.
-/

namespace Graphiti.AtomicActions.Rv32

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering

/-- The operation of an arithmetic instruction. -/
def aluOp (f3 : BitVec 3) (alt : BitVec 1) : AluOp :=
  if f3 = 0#3 then if alt = 1#1 then .sub else .add
  else if f3 = 1#3 then .sll else if f3 = 2#3 then .slt else if f3 = 3#3 then .sltu
  else if f3 = 4#3 then .xor else if f3 = 5#3 then if alt = 1#1 then .sra else .srl
  else if f3 = 6#3 then .or else .and

def branchOp (f3 : BitVec 3) : BranchOp :=
  if f3 = 0#3 then .beq else if f3 = 1#3 then .bne else if f3 = 4#3 then .blt
  else if f3 = 5#3 then .bge else if f3 = 6#3 then .bltu else .bgeu

namespace Alu

/-- `y` is `bus 32 n`, `taken` is net `n + 32`. -/
def cells (f3 : Nat) (alt : Bit) (a b : List Bit) (n : Nat) : List Cell := [
  ⟨"alu.sum", .binary .add false false 32 32 32 a b (bus 32 (n + 100))⟩,
  ⟨"alu.diff", .binary .sub false false 32 32 32 a b (bus 32 (n + 200))⟩,
  ⟨"alu.sll", .binary .shl false false 32 5 32 a (b.take 5) (bus 32 (n + 300))⟩,
  ⟨"alu.lt", .binary .lt true true 32 32 1 a b [.net (n + 33)]⟩,
  ⟨"alu.ltu", .binary .lt false false 32 32 1 a b [.net (n + 34)]⟩,
  ⟨"alu.xor", .binary .xor false false 32 32 32 a b (bus 32 (n + 400))⟩,
  ⟨"alu.srl", .binary .shr false false 32 5 32 a (b.take 5) (bus 32 (n + 500))⟩,
  ⟨"alu.sra", .binary .sshr true false 32 5 32 a (b.take 5) (bus 32 (n + 600))⟩,
  ⟨"alu.or", .binary .or false false 32 32 32 a b (bus 32 (n + 700))⟩,
  ⟨"alu.and", .binary .and false false 32 32 32 a b (bus 32 (n + 800))⟩,
  ⟨"alu.y0", .mux 32 (bus 32 (n + 100)) (bus 32 (n + 200)) [alt] (bus 32 (n + 900))⟩,
  ⟨"alu.y5", .mux 32 (bus 32 (n + 500)) (bus 32 (n + 600)) [alt] (bus 32 (n + 1000))⟩,
  -- choose by the bits of `f3`
  ⟨"alu.y01", .mux 32 (bus 32 (n + 900)) (bus 32 (n + 300)) [.net f3] (bus 32 (n + 1100))⟩,
  ⟨"alu.y23", .mux 32 (.net (n + 33) :: List.replicate 31 .zero)
    (.net (n + 34) :: List.replicate 31 .zero) [.net f3] (bus 32 (n + 1200))⟩,
  ⟨"alu.y45", .mux 32 (bus 32 (n + 400)) (bus 32 (n + 1000)) [.net f3] (bus 32 (n + 1300))⟩,
  ⟨"alu.y67", .mux 32 (bus 32 (n + 700)) (bus 32 (n + 800)) [.net f3] (bus 32 (n + 1400))⟩,
  ⟨"alu.y03", .mux 32 (bus 32 (n + 1100)) (bus 32 (n + 1200)) [.net (f3 + 1)] (bus 32 (n + 1500))⟩,
  ⟨"alu.y47", .mux 32 (bus 32 (n + 1300)) (bus 32 (n + 1400)) [.net (f3 + 1)] (bus 32 (n + 1600))⟩,
  ⟨"alu.y", .mux 32 (bus 32 (n + 1500)) (bus 32 (n + 1600)) [.net (f3 + 2)] (bus 32 n)⟩,
  ⟨"alu.eq", .binary .eq false false 32 32 1 a b [.net (n + 35)]⟩,
  ⟨"alu.less", .mux 1 [.net (n + 33)] [.net (n + 34)] [.net (f3 + 1)] [.net (n + 36)]⟩,
  ⟨"alu.test", .mux 1 [.net (n + 35)] [.net (n + 36)] [.net (f3 + 2)] [.net (n + 37)]⟩,
  ⟨"alu.taken", .binary .xor false false 1 1 1 [.net (n + 37)] [.net f3] [.net (n + 32)]⟩]

theorem flip (b : Bool) : BitVec.ofBool b ^^^ 1#1 = .ofBool !b := by cases b <;> rfl

theorem f3_cases (f : BitVec 3) : f = 0#3 ∨ f = 1#3 ∨ f = 2#3 ∨ f = 3#3 ∨ f = 4#3 ∨ f = 5#3 ∨
    f = 6#3 ∨ f = 7#3 := by
  revert f; decide

variable {env : NetEnv} {f3 n : Nat} {alt : Bit} {a b : List Bit}

theorem cells_eq (h : ∀ c ∈ cells f3 alt a b n, cellValid env c) (t : Nat) :
    let net := fun w l => evalBitsW env t w l
    net 32 (bus 32 n) = execAluOp (aluOp (net 3 (bus 3 f3)) (net 1 [alt])) (net 32 a) (net 32 b) ∧
    (net 3 (bus 3 f3) ≠ 2#3 → net 3 (bus 3 f3) ≠ 3#3 → net 1 [.net (n + 32)] =
      .ofBool (execBranch (branchOp (net 3 (bus 3 f3))) (net 32 a) (net 32 b))) := by
  gates [cells] at h
  have b0 := bus_bit (env := env) (t := t) (w := 3) (lo := f3) 0 (by omega)
  have b1 := bus_bit (env := env) (t := t) (w := 3) (lo := f3) 1 (by omega)
  have b2 := bus_bit (env := env) (t := t) (w := 3) (lo := f3) 2 (by omega)
  have sh := extract_bits (env := env) (t := t) (w := 32) (l := b) (k := 0) (n := 5) (by omega)
  simp only [Nat.add_zero, List.drop_zero] at b0 sh
  simp only [h, b0, b1, b2, ← sh, bit_zext]
  clear h b0 b1 b2 sh
  generalize evalBitsW env t 3 (bus 3 f3) = f
  rcases f3_cases f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [aluOp, branchOp, execAluOp, execBranch, flip, bne] <;> split <;> simp_all

end Alu

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.Alu.cells_eq
