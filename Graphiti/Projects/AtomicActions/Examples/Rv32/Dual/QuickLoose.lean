/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.OnePass
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickNet

/-!
# The cells of `quick`, of memories that always answer, and the copies of registers

`QuickAlone.lean` puts these cells in dependency order and says what they are for.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Lowering
open Ecp5 hiding Cell
open Fast (bad0)
open Exp (mux)
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

/-! ## The netlist -/

/-- The wires of a word. -/
def wiresOf {w : Nat} : Exp w → List Bit
  | .net n w => bus w n
  | _ => []

/-- A register for the word `z`. -/
def memoryRegister (z : Exp 32) (d : List Bit) (en : Exp 1) : CellSpec := .dffe 32 true true [.net 2] d (wiresOf en) (wiresOf z)

/-- The registers that are in the block memories of the chip. -/
def loaders : List CellSpec :=
  [memoryRegister word0 ((wiresOf irespD).take 32) free, memoryRegister word1 ((wiresOf irespD).drop 32) free, memoryRegister putLoad (wiresOf drespD) moves]

def isLoader (c : CellSpec) : Bool := match c with
  | .dffe _ _ _ _ _ _ q => loaders.any fun | .dffe _ _ _ _ _ _ q' => q == q' | _ => false
  | _ => false

/-- Wires that `quick` does not have: 0 to 3 are those of `Handshake.cells` for both memories, 4 to 7 the outputs of the data memory that are not used,
and then the copies. -/
def spare : Nat := 35000

/-- What `Handshake.cells` say. -/
def shake (valid ready respValid respReady : Exp 1) (n : Nat) : List Line :=
  let take : Exp 1 := .net n 1
  let next : Exp 1 := .net (n + 1) 1
  [ready ::= ~~~respValid ||| respReady, take ::= valid &&& (~~~respValid ||| respReady), next ::= valid &&& (~~~respValid ||| respReady) ||| respValid &&& ~~~respReady,
    .reg respValid next none (some 0)]

/-- A register that `quick` does not have: may there be a test of a branch?  Only if its adder subtracts or the instruction is illegal. -/
def tests : Exp 1 := .net (spare + 40) 1

/-- What the chip has in place of `upTaken` and `up2Taken`: only if `up` or `up2` is 1, it is the same.  Any value can come in (`ghostIn`). -/
def ghostIn : Exp 1 := .net (spare + 50) 1
def ghost : Exp 1 := .net (spare + 51) 1
def ghost2 : Exp 1 := .net (spare + 53) 1
def ghosts : List (Exp 1 × Exp 1) := [(ghost, ghostIn), (ghost2, ghost)]
def copy : Exp 1 → Exp 1
  | .net n w => .net (n + 1) w
  | e => e

def shakes : YosysModule :=
  netlist "shake" [] (shake ireqV ireqR irespV irespR spare ++ shake dreqV dreqR drespV drespR (spare + 2) ++
    [.reg tests (mux (queue 0 .unit) (ctl insn0 .minus ||| bad0) (ctl insn1 .minus)) leave none] ++
    ghosts.flatMap fun (q, d) => [.reg q d none none, .reg (copy q) d none none]) (spare + 100)

/-- The registers for which `Invariants.lean` needs a copy, because the mapped netlist uses what their values have to do with others:

- an operand of a store that is not a number is also a second register (`uB`), a test of a branch is for an adder that subtracts (`tests`), and the target of
  `auipc` is a multiple of 4;
- the handshake with the data memory: `asks`, `takesM`, `holds`, `memory`;
- no instruction is in the pipeline after an illegal one (`stay`);
- which opcodes are legal, for the instructions in the queue (`jK`, `illA`).  Two facts about one register need two copies. -/
def limited : List Bit :=
  (List.range 4).flatMap (fun i => wiresOf (Quick.more i .uB)) ++ wiresOf testL0 ++ wiresOf testE0 ++ wiresOf testN0 ++ (wiresOf target).take 2 ++
    wiresOf asks ++ wiresOf takesM ++ wiresOf holds ++ wiresOf memory ++ wiresOf stay ++
    (List.range 3).flatMap (fun i => wiresOf (Quick.more (i + 1) .jK) ++ wiresOf (Quick.more (i + 1) .jK)) ++
    (List.range 4).flatMap fun i => wiresOf (Quick.more i .illA) ++ wiresOf (Quick.more i .illA)

/-- One more register of `net` that has what the wire `b` has, on the wire `q`. -/
def copyOf (net : YosysModule) (b : Bit) (q : Nat) : List Cell := net.cells.filterMap fun c => match c.spec with
  | .dff _ p clk d q' => bif q'.contains b then some ⟨"copy", .dff 1 p clk [d.getD (q'.idxOf b) .zero] [.net q]⟩ else none
  | .dffe _ p e clk d en q' => bif q'.contains b then some ⟨"copy", .dffe 1 p e clk [d.getD (q'.idxOf b) .zero] en [.net q]⟩ else none
  | _ => none

/-- The cells of `net` that stay, with the `more` ones and the copies. -/
def unordered (more net : YosysModule) : List Cell :=
  more.cells ++ net.cells.filter (fun c => !isLoader c.spec) ++ (limited.zipIdx (spare + 8)).flatMap fun (b, q) => copyOf net b q

/-- The cells and the first values of the registers. -/
def looseOf (more net : YosysModule) : YosysModule where
  name := "loose"
  ports := []
  cells := unordered more net
  inits := more.inits ++ net.inits

def loose : YosysModule := looseOf shakes quickNet

set_option maxRecDepth 100000 in
yosys_literal looseNet of loose

attribute [implemented_by loose] looseNet

theorem unordered_eq : looseNet.cells = unordered shakes quickNet := by rw [looseNet.same]; rfl

theorem loose_inits : looseNet.inits = shakes.inits ++ quickNet.inits := by rw [looseNet.same]; rfl

end Graphiti.AtomicActions.Rv32.Dual
