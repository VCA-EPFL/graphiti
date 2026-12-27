/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Mux
import Graphiti.Projects.RTLIL.TimedJson

/-!
# Wires of an ECP5, and what can drive them

All circuits of the chip are cells of `YosysModule`, so they have both meanings that this project already has: one in clock cycles
(`cellValid`), one in time (`cellTimedValid`).  A cell that computes is always a truth table (`lut`).

**Numbers.**  A tile has the place `(x, y)`.  Its wires have the numbers `tile x y + n`, with `n < 512`.  The wire `n` of the next tile to the
east has 512 more, and the one of the next tile to the south `512 * 256` more.

**Delays** are not part of a circuit.  They are an assumption, `Delays`: the smallest and the largest delay from the inputs of a cell to
the wire that it drives, in steps of time of any size.
-/

namespace Graphiti.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json Graphiti.RTLIL.Timed

/-- The first wire of a tile.  The 8 is there for the wires of the tiles before it. -/
def tile (x y : Nat) : Wire := 512 * (x + 8) + 512 * 256 * (y + 8)

/-- The smallest and the largest delay to each wire. -/
abbrev Delays := Wire → Nat × Nat

/-- `out` is the row `ins` of a truth table, the first input being the lowest digit. -/
def lut (table : Nat) (ins : List Bit) (out : Wire) : Cell := ⟨"", .lut ins.length table ins [.net out]⟩

/-- The multiplexer that drives `snk` is set to `src`. -/
def arc (snk src : Wire) : Cell := lut 2 [.net src] snk

/-- A wire that is always 0, or always 1. -/
def tie (w : Wire) (b : Bool) : Cell := lut b.toNat [] w

/-- The wire that a cell drives, if it is a truth table. -/
def driven (c : Cell) : Wire :=
  match c.spec with
  | .lut _ _ _ [.net n] => n
  | _ => 0

/-- The library of delays that `TimedJson` expects. -/
def timing (d : Delays) (rt : RegTiming) : CellTiming where
  combDelay c := d (driven c)
  regTiming _ := rt

section

variable {env : NetEnv} {ns : NsNetEnv} {clk : ClockDomain} {d : Delays} {rt : RegTiming} {snk src : Wire}

theorem ofBool_inj {a b : Bool} : BitVec.ofBool a = BitVec.ofBool b ↔ a = b := by cases a <;> cases b <;> decide

theorem evalLut_buffer (a : BitVec 1) : evalLut 2 a = a := by
  revert a
  decide

theorem bits_lt (t : Nat) (l : List Bit) : evalBitsNat env t l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [evalBitsNat, List.length_cons]; grind

/-- **In cycles, a table gives the row that its inputs say.** -/
theorem lut_valid {table : Nat} {ins : List Bit} {out : Wire} :
    cellValid env (lut table ins out) ↔ ∀ t, env t out = table.testBit (evalBitsNat env t ins) := by
  have e : ∀ t, evalLut table (evalBitsW env t ins.length ins) = BitVec.ofBool (table.testBit (evalBitsNat env t ins)) := by
    intro t
    simp only [evalLut, evalBitsW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bits_lt t ins)]
    cases table.testBit (evalBitsNat env t ins) <;> rfl
  simp only [lut, cellValid, e, evalBitsW_singleton, evalBit, ofBool_inj]

/-- **In cycles, an arc is an equality.** -/
theorem arc_valid : cellValid env (arc snk src) ↔ ∀ t, env t snk = env t src := by
  simp only [arc, lut, cellValid, List.length_singleton, evalLut_buffer, evalBitsW_singleton, evalBit, ofBool_inj]

/-- In cycles, a tie is a constant. -/
theorem tie_valid {w : Wire} {b : Bool} : cellValid env (tie w b) ↔ ∀ t, env t w = b := by
  have e : ∀ a : BitVec 0, evalLut (w := 0) b.toNat a = BitVec.ofBool b := by cases b <;> decide
  simp only [tie, lut, cellValid, List.length_nil, e, evalBitsW_singleton, evalBit, ofBool_inj]

/-- The value of one wire over time. -/
abbrev wave (ns : NsNetEnv) (w : Wire) : NsSignal (BitVec 1) := fun t => evalBitsW ns t 1 [.net w]

/-- **In time, an arc is a delay.** -/
theorem arc_timed : cellTimedValid (timing d rt) clk ns (arc snk src) ↔ HasCombDelay (d snk).1 (d snk).2 id (wave ns src) (wave ns snk) := by
  have e : evalLut (w := 1) 2 = id := funext evalLut_buffer
  simp only [arc, lut, cellTimedValid, timing, driven, List.length_singleton, e]

/-- Only the delay to the wire that a cell drives matters. -/
theorem timed_congr {c : Cell} {d' : Delays} (e : d' (driven c) = d (driven c)) (h : cellTimedValid (timing d rt) clk ns c) :
    cellTimedValid (timing d' rt) clk ns c := by
  cases e' : c.spec <;> simp only [cellTimedValid, e', timing, e] at h ⊢ <;> assumption

end

end Graphiti.Ecp5
