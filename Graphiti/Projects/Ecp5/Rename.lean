/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Wire

/-!
# Other wires for a cell

A cell stays valid when its wires are replaced by wires with the same values (`rename_valid`).
-/

namespace Graphiti.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json

variable (f : Bit → Bit)

def renameWrite (p : MemWrPort) : MemWrPort :=
  { p with clkBits := p.clkBits.map f, addrBits := p.addrBits.map f, dataBits := p.dataBits.map f, enBits := p.enBits.map f }

def renameRead (p : MemRdPort) : MemRdPort :=
  { p with clkBits := p.clkBits.map f, addrBits := p.addrBits.map f, dataBits := p.dataBits.map f, enBits := p.enBits.map f, srstBits := p.srstBits.map f }

def renameSpec : CellSpec → CellSpec
  | .unary op s wA wY a y => .unary op s wA wY (a.map f) (y.map f)
  | .binary op s s' wA wB wY a b y => .binary op s s' wA wB wY (a.map f) (b.map f) (y.map f)
  | .mux w a b s y => .mux w (a.map f) (b.map f) (s.map f) (y.map f)
  | .pmux w sw a b s y => .pmux w sw (a.map f) (b.map f) (s.map f) (y.map f)
  | .lut w m a y => .lut w m (a.map f) (y.map f)
  | .ff w d q => .ff w (d.map f) (q.map f)
  | .dff w p clk d q => .dff w p (clk.map f) (d.map f) (q.map f)
  | .dffe w p e clk d en q => .dffe w p e (clk.map f) (d.map f) (en.map f) (q.map f)
  | .sdff w p r v clk d rst q => .sdff w p r v (clk.map f) (d.map f) (rst.map f) (q.map f)
  | .sdffe w p r e v clk d en rst q => .sdffe w p r e v (clk.map f) (d.map f) (en.map f) (rst.map f) (q.map f)
  | .sdffce w p r e v clk d en rst q => .sdffce w p r e v (clk.map f) (d.map f) (en.map f) (rst.map f) (q.map f)
  | .mem w n o k init wr rd => .mem w n o k init (wr.map (renameWrite f)) (rd.map (renameRead f))
  | .unknown t => .unknown t

def rename (c : Cell) : Cell := ⟨c.name, renameSpec f c.spec⟩

variable {f} {env env' : NetEnv}

theorem renamed_word (h : ∀ t b, evalBit env' t (f b) = evalBit env t b) (t w : Nat) (l : List Bit) :
    evalBitsW env' t w (l.map f) = evalBitsW env t w l := by
  have : evalBitsNat env' t (l.map f) = evalBitsNat env t l := by
    induction l <;> simp_all only [List.map_nil, List.map_cons, evalBitsNat]
  simp only [evalBitsW, this]

theorem renamed_mask (h : ∀ t b, evalBit env' t (f b) = evalBit env t b) (w k t j : Nat) (wr : List MemWrPort) (p : MemWrPort) :
    effectiveWrMask w k env' t (wr.map (renameWrite f)) j (renameWrite f p) = effectiveWrMask w k env t wr j p := by
  simp only [effectiveWrMask, renameWrite, renamed_word h, List.length_map, List.getElem?_map]
  congr 1
  funext en i
  cases wr[i]? <;> simp only [Option.map_none, Option.map_some, renameWrite, renamed_word h]

theorem renamed_writes (h : ∀ t b, evalBit env' t (f b) = evalBit env t b) (o n w k t : Nat) (wr : List MemWrPort) (l : List Nat) (m : MemArray w) :
    applyMemWritesIdx o n w k env' t (wr.map (renameWrite f)) l m = applyMemWritesIdx o n w k env t wr l m := by
  induction l generalizing m with
  | nil => rfl
  | cons j l ih =>
    simp only [applyMemWritesIdx, List.getElem?_map]
    cases wr[j]? with
    | none => simp only [Option.map_none, ih]
    | some p => simp only [Option.map_some, ih, renamed_mask h]; simp only [renameWrite, renamed_word h]

theorem renamed_write (h : ∀ t b, evalBit env' t (f b) = evalBit env t b) (o n w k t : Nat) (wr : List MemWrPort) (m : MemArray w) :
    applyMemWrites o n w k env' t (wr.map (renameWrite f)) m = applyMemWrites o n w k env t wr m := by
  match wr with
  | [] => rfl
  | [p] => simp only [applyMemWrites, List.map_cons, List.map_nil, renameWrite, renamed_word h]
  | p :: q :: wr =>
    have := renamed_writes h o n w k t (p :: q :: wr) (List.range (wr.length + 2)) m
    simpa only [applyMemWrites, List.map_cons, List.length_cons, List.length_map] using this

theorem renamed_read (h : ∀ t b, evalBit env' t (f b) = evalBit env t b) (o n w k : Nat) (wr : List MemWrPort) (mem : Nat → MemArray w) (p : MemRdPort) :
    memReadPortValid o n w k env' (wr.map (renameWrite f)) mem (renameRead f p) ↔ memReadPortValid o n w k env wr mem p := by
  simp only [memReadPortValid, renameRead, readPortMemView, renamed_word h, renamed_writes h, List.length_map]
  rfl

/-- **A cell does the same on wires with the same values.** -/
theorem rename_valid (h : ∀ t b, evalBit env' t (f b) = evalBit env t b) (c : Cell) : cellValid env' (rename f c) ↔ cellValid env c := by
  obtain ⟨name, spec⟩ := c
  cases spec <;> simp only [rename, renameSpec, cellValid, renamed_word h, renamed_write h, List.forall_mem_map, renamed_read h]

end Graphiti.Ecp5

#print axioms Graphiti.Ecp5.rename_valid
