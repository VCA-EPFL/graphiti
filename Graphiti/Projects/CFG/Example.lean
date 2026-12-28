/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.Semantics.Check
-- The kernel has to evaluate `Nat.repr` to look up an instruction.
import all Init.Data.Repr

/-!
# The control-flow graph of GCD

This is the CFG of the function `f` in `GraphitiTest/Projects/CFG.lean`.  It has a meaning and follows the RTL code.
-/

@[expose] public section

namespace Graphiti.CFG.GCD

def gcdCFG : ExprHigh String DFGandCFG := [graphv2|
    i [io];
    o [io];

    n10 [type=$(.cfg (.Iop .Omove [2] 5 9))];
    n9 [type=$(.cfg (.Iop .Omove [1] 4 8))];
    n8 [type=$(.cfg (.Inop 7))];
    merge [type=$(.dfg (.merge .state))];
    n7 [type=$(.cfg (.Icond (.Ccompimm .Cne 0) [4] 6 2))];
    n6 [type=$(.cfg (.Iop .Omove [4] 3 5))];
    n5 [type=$(.cfg (.Iop .Omod [5, 4] 4 4))];
    n4 [type=$(.cfg (.Iop .Omove [3] 5 3))];
    n3 [type=$(.cfg (.Inop 7))];
    n2 [type=$(.cfg (.Iop .Omove [5] 6 1))];
    n1 [type=$(.cfg (.Ireturn (some 6)))];

    i -> n10 [to="in1"];
    n10 -> n9 [from="out1", to="in1"];
    n9 -> n8 [from="out1", to="in1"];
    n8 -> merge [from="out1", to="in1"];
    merge -> n7 [from="out1", to="in1"];
    n7 -> n6 [from="out1", to="in1"];
    n6 -> n5 [from="out1", to="in1"];
    n5 -> n4 [from="out1", to="in1"];
    n4 -> n3 [from="out1", to="in1"];
    n3 -> merge [from="out1", to="in2"];
    n7 -> n2 [from="out2", to="in1"];
    n2 -> n1 [from="out1", to="in1"];
    n1 -> o [from="out1"];
  ]

-- The kernel can evaluate `insert`, but not `ofList`.
def gcdCode : Std.TreeMap String Instruction :=
  [("10", .Iop .Omove [2] 5 9), ("9", .Iop .Omove [1] 4 8), ("8", .Inop 7), ("7", .Icond (.Ccompimm .Cne 0) [4] 6 2),
    ("6", .Iop .Omove [4] 3 5), ("5", .Iop .Omod [5, 4] 4 4), ("4", .Iop .Omove [3] 5 3), ("3", .Inop 7),
    ("2", .Iop .Omove [5] 6 1), ("1", .Ireturn (some 6))].foldr
    (fun (p : String × Instruction) (c : Std.TreeMap String Instruction) => c.insert p.1 p.2) ∅

/-- The function that `gcdCFG` is generated from. -/
def gcdFunction : Function where
  params := [2, 1]
  stacksize := 0
  code := gcdCode
  entrypoint := 10

def gcdLabels : Labels := .ofGraph gcdCFG gcdFunction.entrypoint

variable {ge : Genv}

theorem gcdCFG_meaningful : Meaningful ge gcdCFG := meaningful_of_check (by decide +kernel)

theorem gcdCFG_follows : gcdLabels.check gcdFunction gcdCFG := by decide +kernel

end Graphiti.CFG.GCD
