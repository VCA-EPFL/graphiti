/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Cells

/-!
# Block memories, and chips that have them

A block memory is the part `DP16KD`, with 18432 bits.  Only four of its forms are here.  Like `Cells.lean`, this file has to be trusted, and has
nothing else.  Yosys has no model of this part, so these are the rules of its library (`brams_16kd.txt`).

An answer comes in the next cycle, and stays until the next access.  The words at the start are part of the configuration of the chip.

**Output registers** (`REGMODE` is `OUTREG`).  `load` is the enable of the register for the outputs, if there is one: an answer first stays inside, and the outputs
take it from there.  The assumption is that this enable (`OCE`) alone loads the register, also in a cycle without an access: table 4.3 of the technical
note FPGA-TN-02204 calls it the clock enable for the output clock.  What the register and the word inside are at first is not known.
-/

namespace Graphiti.AtomicActions.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json

inductive BlockRam where
  /-- Words that are never written: 512 with 36 bits (`PDPW16KD`, without a write), or 2048 with 9 bits.  Outputs that are not used are not in `out`. -/
  | rom (init : Nat → Nat → Bool) (clk ce : Bit) (addr out : List Bit) (load : Option Bit := none)
  /-- 1024 words of 18 bits, on side A.  A write gives the old word (`READBEFOREWRITE`).  Each of the two `lanes` enables the write of 9 bits. -/
  | ram (init : Nat → Nat → Bool) (clk ce we : Bit) (lanes addr di out : List Bit) (load : Option Bit := none)
  /-- 4096 words of 4 bits, on side A.  `off` is the pin that selects the memory: when it is 1 nothing is written, and an access gives any word. -/
  | nibble (init : Nat → Nat → Bool) (clk ce we off : Bit) (addr di out : List Bit) (load : Option Bit := none)
deriving Inhabited

/-- The chip has this form. -/
def BlockRam.fits : BlockRam → Bool
  | rom _ _ _ addr out _ => addr.length == 9 && out.length ≤ 36 || addr.length == 11 && out.length ≤ 9
  | ram _ _ _ _ lanes addr di out _ => lanes.length == 2 && addr.length == 10 && di.length == 18 && out.length == 18
  | nibble _ _ _ _ _ addr di out _ => addr.length == 12 && di.length == 4 && out.length == 4

/-- The outputs take the word `inside` when `load` is 1. -/
def Loads (env : NetEnv) (load : Bit) (inside : Nat → Nat → Bool) (out : List Bit) : Prop := ∀ t, ∀ k < out.length,
  evalBit env (t + 1) (out.getD k .zero) = if evalBit env t load then inside t k else evalBit env t (out.getD k .zero)

/-- What a memory with words of 4 bits contains (`m`), and what its accesses give. -/
def BlockRam.Small (env : NetEnv) (init : Nat → Nat → Bool) (ce we off : Bit) (addr di : List Bit) (m : Nat → Nat → Nat → Bool) (inside : Nat → Nat → Bool) : Prop :=
  m 0 = init ∧ ∀ t, let v := evalBit env t
    (∀ a, ∀ k < 4, m (t + 1) a k = if v ce ∧ v we ∧ v off = false ∧ evalBitsNat env t addr = a then v (di.getD k .zero) else m t a k) ∧
    ∀ k < 4, if v ce then v off = false → inside (t + 1) k = m t (evalBitsNat env t addr) k else inside (t + 1) k = inside t k

/-- The wires of the memory have values that it allows. -/
def BlockRam.Holds (env : NetEnv) : BlockRam → Prop
  | rom init _ ce addr out none => ∀ t, ∀ k < out.length, let v := evalBit env t
      evalBit env (t + 1) (out.getD k .zero) = if v ce then init (evalBitsNat env t addr) k else v (out.getD k .zero)
  | ram init _ ce we lanes addr di out none => ∃ m : Nat → Nat → Nat → Bool, m 0 = init ∧ ∀ t, let v := evalBit env t
      (∀ a, ∀ k < 18, m (t + 1) a k =
        if v ce ∧ v we ∧ v (lanes.getD (k / 9) .zero) ∧ evalBitsNat env t addr = a then v (di.getD k .zero) else m t a k) ∧
      ∀ k < out.length, evalBit env (t + 1) (out.getD k .zero) = if v ce then m t (evalBitsNat env t addr) k else v (out.getD k .zero)
  | rom init _ ce addr out (some load) => ∃ inside : Nat → Nat → Bool, Loads env load inside out ∧ ∀ t, ∀ k < out.length, let v := evalBit env t
      inside (t + 1) k = if v ce then init (evalBitsNat env t addr) k else inside t k
  | ram init _ ce we lanes addr di out (some load) => ∃ (m : Nat → Nat → Nat → Bool) (inside : Nat → Nat → Bool), m 0 = init ∧ Loads env load inside out ∧
      ∀ t, let v := evalBit env t
      (∀ a, ∀ k < 18, m (t + 1) a k =
        if v ce ∧ v we ∧ v (lanes.getD (k / 9) .zero) ∧ evalBitsNat env t addr = a then v (di.getD k .zero) else m t a k) ∧
      ∀ k < out.length, inside (t + 1) k = if v ce then m t (evalBitsNat env t addr) k else inside t k

  | nibble init _ ce we off addr di out none => ∃ (m : Nat → Nat → Nat → Bool) (inside : Nat → Nat → Bool), Small env init ce we off addr di m inside ∧
      ∀ t, ∀ k < out.length, evalBit env t (out.getD k .zero) = inside t k
  | nibble init _ ce we off addr di out (some load) => ∃ (m : Nat → Nat → Nat → Bool) (inside : Nat → Nat → Bool), Small env init ce we off addr di m inside ∧
      Loads env load inside out

/-- What the FPGA is configured to be. -/
structure Chip where
  logic : Netlist
  blocks : List BlockRam

namespace Chip

/-- The executions of the chip. -/
def valid (c : Chip) (env : NetEnv) : Prop := c.logic.valid env ∧ ∀ b ∈ c.blocks, b.Holds env

/-- All registers and memories have this clock. -/
def clockedBy (c : Chip) (clk : Bit) : Bool :=
  c.logic.clockedBy clk && c.blocks.all fun | .rom _ k .. | .ram _ k .. | .nibble _ k .. => k == clk

end Chip

end Graphiti.AtomicActions.Ecp5
