/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Cells

/-!
# Block memories, and chips that have them

A block memory is the part `DP16KD`, with 18432 bits.  Only two of its forms are here.  Like `Cells.lean`, this file has to be trusted, and has
nothing else.  Yosys has no model of this part, so these are the rules of its library (`brams_16kd.txt`).

An answer comes in the next cycle, and stays until the next access.  The words at the start are part of the configuration of the chip.
-/

namespace Graphiti.AtomicActions.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json

inductive BlockRam where
  /-- 512 words of 36 bits that are never written (`PDPW16KD`, without a write).  Outputs that are not used are not in `out`. -/
  | rom (init : Nat → Nat → Bool) (clk ce : Bit) (addr out : List Bit)
  /-- 1024 words of 18 bits, on side A.  A write gives the old word (`READBEFOREWRITE`).  Each of the two `lanes` enables the write of 9 bits. -/
  | ram (init : Nat → Nat → Bool) (clk ce we : Bit) (lanes addr di out : List Bit)
deriving Inhabited

/-- The chip has this form. -/
def BlockRam.fits : BlockRam → Bool
  | rom _ _ _ addr out => addr.length == 9 && out.length ≤ 36
  | ram _ _ _ _ lanes addr di out => lanes.length == 2 && addr.length == 10 && di.length == 18 && out.length == 18

/-- The wires of the memory have values that it allows. -/
def BlockRam.Holds (env : NetEnv) : BlockRam → Prop
  | rom init _ ce addr out => ∀ t, ∀ k < out.length, let v := evalBit env t
      evalBit env (t + 1) (out.getD k .zero) = if v ce then init (evalBitsNat env t addr) k else v (out.getD k .zero)
  | ram init _ ce we lanes addr di out => ∃ m : Nat → Nat → Nat → Bool, m 0 = init ∧ ∀ t, let v := evalBit env t
      (∀ a, ∀ k < 18, m (t + 1) a k =
        if v ce ∧ v we ∧ v (lanes.getD (k / 9) .zero) ∧ evalBitsNat env t addr = a then v (di.getD k .zero) else m t a k) ∧
      ∀ k < out.length, evalBit env (t + 1) (out.getD k .zero) = if v ce then m t (evalBitsNat env t addr) k else v (out.getD k .zero)

/-- What the FPGA is configured to be. -/
structure Chip where
  logic : Netlist
  blocks : List BlockRam

namespace Chip

/-- The executions of the chip. -/
def valid (c : Chip) (env : NetEnv) : Prop := c.logic.valid env ∧ ∀ b ∈ c.blocks, b.Holds env

/-- All registers and memories have this clock. -/
def clockedBy (c : Chip) (clk : Bit) : Bool :=
  c.logic.clockedBy clk && c.blocks.all fun | .rom _ k .. | .ram _ k .. => k == clk

end Chip

end Graphiti.AtomicActions.Ecp5
