/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Dataflow.BluespecPackage
public meta import Graphiti.Core.Dataflow.BluespecPackage

@[expose] public section

namespace Graphiti.Bluespec.Test

/-! ## Buffer placement -/

/- A pipeline has no loop and nothing to balance. -/
/-- info: #[none, none] -/
#guard_msgs in
#eval Flow.placeBuffers { latency := #[0, 5, 0], edges := #[{ src := 0, dst := 1 }, { src := 1, dst := 2 }] }

/- A loop with a mux (1) at its head: only the edge that comes back into the mux is cut. -/
/-- info: #[none, none, some { slots := 2, transparent := false }, none] -/
#guard_msgs in
#eval Flow.placeBuffers
  { latency := #[0, 0, 0, 0]
    edges := #[{ src := 0, dst := 1, sync := .select }, { src := 1, dst := 2 }, { src := 2, dst := 1, sync := .select },
               { src := 2, dst := 3 }] }

/- Two nested loops with the heads 1 and 2. -/
/-- info: #[none, none, none, some { slots := 2, transparent := false }, some { slots := 2, transparent := false }] -/
#guard_msgs in
#eval Flow.placeBuffers
  { latency := #[0, 0, 0, 0]
    edges := #[{ src := 0, dst := 1, sync := .select }, { src := 1, dst := 2, sync := .select }, { src := 2, dst := 3 },
               { src := 3, dst := 2, sync := .select }, { src := 3, dst := 1, sync := .select }] }

/- The merge 2 in the body of a loop also depends on its own output, but the head of the loop is the mux 1. -/
/-- info: #[none, none, none, none, some { slots := 2, transparent := false }] -/
#guard_msgs in
#eval Flow.cutLoops
  { latency := #[0, 0, 0, 0]
    edges := #[{ src := 0, dst := 1, sync := .select }, { src := 1, dst := 2, sync := .any }, { src := 1, dst := 2, sync := .any },
               { src := 2, dst := 3 }, { src := 3, dst := 1, sync := .select }] }

/- A cycle without a head still gets a buffer. -/
/-- info: #[some { slots := 2, transparent := false }, none] -/
#guard_msgs in
#eval Flow.placeBuffers { latency := #[0, 0], edges := #[{ src := 0, dst := 1 }, { src := 1, dst := 0 }] }

/- The short path from 0 to 2 has to wait for 10 cycles. -/
/-- info: #[none, none, some { slots := 11, transparent := true }] -/
#guard_msgs in
#eval Flow.placeBuffers
  { latency := #[0, 10, 0], edges := #[{ src := 0, dst := 1 }, { src := 1, dst := 2 }, { src := 0, dst := 2 }] }

/--
A tagger (1 and 2), a loop with the merge 3 and a body with the reconvergent paths from 4 to 6, and an edge around the tagger
from 0 to 7.
-/
def taggedLoop (tags : Nat) : Flow :=
  { latency := #[0, 0, 0, 0, 0, 9, 0, 0], tags, taggers := [(1, 2)]
    edges := #[{ src := 0, dst := 1 }, { src := 1, dst := 3, sync := .any, tagged := true },
               { src := 3, dst := 4, tagged := true }, { src := 4, dst := 5 }, { src := 5, dst := 6 }, { src := 4, dst := 6 },
               { src := 6, dst := 3, sync := .any, tagged := true }, { src := 6, dst := 2, sync := .any, tagged := true },
               { src := 2, dst := 7 }, { src := 0, dst := 7 }] }

/- The buffer of the loop is behind the merge and has space for all tags, just like the edge around the tagger. -/
/-- info: [(2, 20, false), (5, 10, true), (9, 21, true)] -/
#guard_msgs in
#eval (taggedLoop 20).placeBuffers.toList.zipIdx.filterMap fun (b, i) => b.map fun b => (i, b.slots, b.transparent)

/- There is never more than one token for each tag. -/
/-- info: [(2, 4, false), (5, 4, true), (9, 10, true)] -/
#guard_msgs in
#eval (taggedLoop 4).placeBuffers.toList.zipIdx.filterMap fun (b, i) => b.map fun b => (i, b.slots, b.transparent)

/-! ## Identifiers and literals -/

/-- info: ["load_5", "n_4ca899df8269e99f", "fb0c477cb9e93732", "mc_a_shard_1", "join_", "n_mkmux", "n__x", "a_b", "n_"] -/
#guard_msgs in
#eval ["load_5", "4ca899df8269e99f", "fb0c477cb9e93732", "MC_a_shard_1", "join", "mkmux", "_x", "a.b", ""].map toIdent

/-- info: ["a", "a_1", "a_2", "b"] -/
#guard_msgs in
#eval StateT.run' (m := Id) (["a", "a", "a", "b"].mapM freshName) ∅

/-- info: ["32'h3F333333", "32'h00000000", "32'h0000001E", "True", "False"] -/
#guard_msgs in
#eval IO.ofExcept do
  let numbers ← ["0x3F333333", "0x0", "0x1e"].mapM (literal .nat)
  return numbers ++ (← ["0x00000001", "0x00000000"].mapM (literal .bool))

/-- info: "the value '0x123456789' does not fit into 32 bits" -/
#guard_msgs in
#eval match literal .nat "0x123456789" with | .ok v => v | .error e => e

/-! ## Netlists -/

/-- Read a DOT graph like the executable does with `--no-python --parse-only`. -/
def fromDot (s : String) (tags : Nat := 0) : Except String Netlist := do
  let (g, attributes, names) ← s.toExprHigh
  let (g, _) := (← g.take_first_word_in_type).to_typed_exprhigh
  let some g := (g.renameModules names).normaliseNames_fast | throw "could not normalise names"
  Netlist.ofGraph g (← g.infer_equalities ⟨∅, ∅⟩) attributes { name := "test", tags }

def edge (src dst : String) (port := "in1") (srcPort := "out1") : String :=
  s!"\"{src}\" -> \"{dst}\" [from = \"{srcPort}\", to = \"{port}\"];\n"

def sink (node width : String) : String := s!"\"{node}\" [type = \"Sink\", in = \"in1:{width}\"];\n"

def fork (node width : String) : String :=
  s!"\"{node}\" [type = \"Fork\", in = \"in1:{width}\", out = \"out1:{width} out2:{width}\"];\n"

/-- The error, or the instances and the edges with buffers. -/
def summary (n : Except String Netlist) : String :=
  match n with
  | .error e => s!"error: {e}"
  | .ok n =>
    let instances := n.instances.toList.map (fun i => s!"{i.name}: {i.component.module}{i.component.args}") |>.mergeSort
    let buffers := n.edges.filterMap (fun e => e.buffer.map fun b => s!"{e.name}: {b.slots}, transparent: {b.transparent}")
      |>.mergeSort
    "\n".intercalate (instances ++ buffers)

/-- `alpha + 1`, where the constant is triggered by the start signal. -/
def adder (op : String) : String := "digraph { \"start_0\" [type = \"Entry\", in = \"in1:0\", out = \"out1:0\"];
  \"alpha\" [type = \"Entry\", in = \"in1:32\", out = \"out1:32\"];
  \"1f\" [type = \"Constant\", in = \"in1:0\", out = \"out1:32\", value = \"0x00000001\"];
  \"add_1\" [type = \"Operator\", in = \"in1:32 in2:32\", out = \"out1:32\", op = \"" ++ op ++ "\"];
  \"end_0\" [type = \"Exit\", in = \"in1:0*e in2:32\", out = \"out1:32\"];\n" ++
  edge "start_0" "1f" ++ edge "1f" "add_1" ++ edge "alpha" "add_1" "in2" ++ edge "add_1" "end_0" "in2" ++ "}"

/--
info: // Printed by Graphiti.
package test;

import GetPut::*;
import arithmetici::*;
import buf_sizedfifo::*;
import constant::*;

interface Test_ifc;
  interface Put#(Bit#(32)) alpha;
  interface Put#(void) start_0;
  method ActionValue#(Bit#(32)) result();
endinterface

(* synthesize *)
module mktest(Test_ifc);

  Constant_ifc#(Bit#(32)) n_1f <- mkconstant(32'h00000001);
  Arithmetici_ifc#(Bit#(32)) add_1 <- mkarithmetici(ADD);
  Buffer_ifc#(Bit#(32)) alpha_in <- mkbuffer(2);
  Buffer_ifc#(Bit#(32)) end_0 <- mkbuffer(2);
  Buffer_ifc#(void) start_0_in <- mkbuffer(2);

  (* fire_when_enabled *)
  rule n_1f_out1_to_add_1_in1;
    let tok <- n_1f.set_op1();
    add_1.get_ip1(tok);
  endrule

  (* fire_when_enabled *)
  rule add_1_out1_to_end_0_in2;
    let tok <- add_1.set_op1();
    end_0.get_ip1(tok);
  endrule

  (* fire_when_enabled *)
  rule alpha_in_out1_to_add_1_in2;
    let tok <- alpha_in.set_op1();
    add_1.get_ip2(tok);
  endrule

  (* fire_when_enabled *)
  rule start_0_in_out1_to_n_1f_in1;
    let tok <- start_0_in.set_op1();
    n_1f.get_ip1(tok);
  endrule

  interface Put alpha;
    method Action put(Bit#(32) tok);
      alpha_in.get_ip1(tok);
    endmethod
  endinterface

  interface Put start_0;
    method Action put(void tok);
      start_0_in.get_ip1(tok);
    endmethod
  endinterface

  method ActionValue#(Bit#(32)) result();
    let tok <- end_0.set_op1();
    return tok;
  endmethod

endmodule

endpackage
-/
#guard_msgs in
#eval do IO.println <| (← IO.ofExcept <| fromDot (adder "add_op")).placeBuffers.assignNames.toBluespec "test"

/-- info: "error: add_1 (operator2): unknown operation 'fdiv_op'" -/
#guard_msgs in
#eval summary <| fromDot (adder "fdiv_op")

/--
A loop over a value from `alpha`.  The merge `phi_n0` selects between the initial value and the one of the previous iteration, and
`head` connects it to the constant `cst_0` and to the mux `phi_0`.
-/
def loop (head : String) : String := "digraph { \"start_0\" [type = \"Entry\", in = \"in1:0\", out = \"out1:0\"];
  \"alpha\" [type = \"Entry\", in = \"in1:32\", out = \"out1:32\"];
  \"cst_0\" [type = \"Constant\", in = \"in1:0\", out = \"out1:1\", value = \"0x00000000\"];
  \"phi_n0\" [type = \"Merge\", in = \"in1:1 in2:1\", out = \"out1:1\"];
  \"phi_0\" [type = \"Mux\", in = \"in1?:1 in2:32 in3:32\", out = \"out1:32\"];
  \"fork_0\" [type = \"Fork\", in = \"in1:32\", out = \"out1:32 out2:32 out3:32\"];
  \"icmp_0\" [type = \"Operator\", in = \"in1:32 in2:32\", out = \"out1:1\", op = \"icmp_ult_op\"];
  \"fork_1\" [type = \"Fork\", in = \"in1:1\", out = \"out1:1 out2:1\"];
  \"branch_0\" [type = \"Branch\", in = \"in1:32 in2?:1\", out = \"out1+:32 out2-:32\"];
  \"end_0\" [type = \"Exit\", in = \"in1:32\", out = \"out1:32\"];\n" ++
  edge "start_0" "cst_0" ++ head ++ edge "alpha" "phi_0" "in2" ++ edge "phi_0" "fork_0" ++
  edge "fork_0" "icmp_0" ++ edge "fork_0" "icmp_0" "in2" "out2" ++ edge "fork_0" "branch_0" "in1" "out3" ++
  edge "icmp_0" "fork_1" ++ edge "fork_1" "branch_0" "in2" ++ edge "fork_1" "phi_n0" "in1" "out2" ++
  edge "branch_0" "phi_0" "in3" ++ edge "branch_0" "end_0" "in1" "out2" ++ "}"

def compile (dot : String) : String := summary <| return (← fromDot dot).initLoopHeads.placeBuffers.assignNames

/- The merge becomes an init node with a separate sink, and both of the cycles through the head of the loop are cut. -/
/--
info: alpha_in: mkbuffer[2]
branch_0: mkbranch[]
cst_0: mkconstant[False]
end_0: mkbuffer[2]
fork_0: mkeagerfork[]
fork_1: mkeagerfork[]
icmp_0: mkcompi[LT]
phi_0: mkmux[]
phi_n0: mkinit[False]
sink_phi_n0: mksink[]
start_0_in: mkbuffer[2]
branch_0_out1_to_phi_0_in3: 2, transparent: false
fork_1_out2_to_phi_n0_in1: 2, transparent: false
-/
#guard_msgs in
#eval IO.println <| compile <| loop <|
  edge "cst_0" "phi_n0" "in2" ++ edge "phi_n0" "phi_0"

/- The constant can reach the merge through a fork. -/
/--
info: alpha_in: mkbuffer[2]
branch_0: mkbranch[]
cst_0: mkconstant[False]
end_0: mkbuffer[2]
fork_0: mkeagerfork[]
fork_1: mkeagerfork[]
fork_2: mkeagerfork[]
icmp_0: mkcompi[LT]
phi_0: mkmux[]
phi_n0: mkinit[False]
sink_0: mksink[]
sink_phi_n0: mksink[]
start_0_in: mkbuffer[2]
branch_0_out1_to_phi_0_in3: 2, transparent: false
fork_1_out2_to_phi_n0_in1: 2, transparent: false
-/
#guard_msgs in
#eval IO.println <| compile <| loop <|
  fork "fork_2" "1" ++ edge "cst_0" "fork_2" ++ edge "fork_2" "phi_n0" "in2" ++ sink "sink_0" "1" ++
   edge "fork_2" "sink_0" "in1" "out2" ++ edge "phi_n0" "phi_0"

/- The output of this merge is also used as a value, so it is not changed. -/
/--
info: alpha_in: mkbuffer[2]
branch_0: mkbranch[]
cst_0: mkconstant[False]
end_0: mkbuffer[2]
fork_0: mkeagerfork[]
fork_1: mkeagerfork[]
fork_2: mkeagerfork[]
icmp_0: mkcompi[LT]
phi_0: mkmux[]
phi_n0: mkmerge[]
sink_0: mksink[]
start_0_in: mkbuffer[2]
branch_0_out1_to_phi_0_in3: 2, transparent: false
fork_1_out2_to_phi_n0_in1: 2, transparent: false
-/
#guard_msgs in
#eval IO.println <| compile <| loop <|
  fork "fork_2" "1" ++ edge "cst_0" "phi_n0" "in2" ++ edge "phi_n0" "fork_2" ++ edge "fork_2" "phi_0" ++ sink "sink_0" "1" ++
   edge "fork_2" "sink_0" "in1" "out2"

end Graphiti.Bluespec.Test
