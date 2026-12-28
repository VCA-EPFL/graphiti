/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.Example
public meta import Graphiti.Projects.CFG.Example
public import Graphiti.Projects.CFG.Build
public meta import Graphiti.Projects.CFG.Build

@[expose] public section

namespace Graphiti.CFG.Test

def random := "
{
\"f\": {
  \"params\": [2, 1],
  \"entrypoint\": 10,
  \"stacksize\": 0,
  \"code\": {
    \"10\": {\"Iop\": {\"dest\": 5, \"operation\": \"Omove\", \"regs\": [2], \"next\": 9}},
    \"9\": {\"Iop\": {\"dest\": 4, \"operation\": \"Omove\", \"regs\": [1], \"next\": 8}},
    \"8\": {\"Inop\": {\"next\": 7}},
    \"7\": {\"Icond\": {\"cond\": {\"Ccompimm\": {\"comp\": \"Cne\", \"imm\": 0}}, \"regs\": [4], \"true_next\": 6, \"false_next\": 2}},
    \"6\": {\"Iop\": {\"dest\": 3, \"operation\": \"Omove\", \"regs\": [4], \"next\": 5}},
    \"5\": {\"Iop\": {\"dest\": 4, \"operation\": \"Omod\", \"regs\": [5, 4], \"next\": 4}},
    \"4\": {\"Iop\": {\"dest\": 5, \"operation\": \"Omove\", \"regs\": [3], \"next\": 3}},
    \"3\": {\"Inop\": {\"next\": 7}},
    \"2\": {\"Iop\": {\"dest\": 6, \"operation\": \"Omove\", \"regs\": [5], \"next\": 1}},
    \"1\": {\"Ireturn\": {\"reg\": 6}}
  }
},
\"main\": {
  \"params\": [],
  \"entrypoint\": 6,
  \"stacksize\": 0,
  \"code\": {
    \"6\": {\"Iop\": {\"dest\": 3, \"operation\": {\"Ointconst\": {\"imm\": 10}}, \"regs\": [], \"next\": 5}},
    \"5\": {\"Iop\": {\"dest\": 4, \"operation\": {\"Ointconst\": {\"imm\": 12}}, \"regs\": [], \"next\": 4}},
    \"4\": {\"Icall\": {\"dest\": 1, \"function\": {\"inr\": {\"val\": \"f\"}}, \"args\": [3, 4], \"next\": 3}},
    \"3\": {\"Iop\": {\"dest\": 2, \"operation\": \"Omove\", \"regs\": [1], \"next\": 1}},
    \"2\": {\"Iop\": {\"dest\": 2, \"operation\": {\"Ointconst\": {\"imm\": 0}}, \"regs\": [], \"next\": 1}},
    \"1\": {\"Ireturn\": {\"reg\": 2}}
  }
}
}
"

def prog : Function := (Lean.Json.parse random >>= Lean.fromJson? (α := Program)).toOption.get! |> (·.get! "f")

def cccfg' := ((codeToCCCFG prog.code).toOption.get!).standardiseNames |>.get!

/- The graph that is generated from the RTL code has a meaning, so the correctness of the lowering applies to it. -/
#guard check cccfg'
#guard check GCD.gcdCFG

/-- Replace the instruction of the node `n5`. -/
def replaceN5 (i : Instruction) : ExprHigh String DFGandCFG :=
  { GCD.gcdCFG with modules := GCD.gcdCFG.modules.mapVal fun k v => if k = "n5" then (v.1, .cfg i) else v }

#guard check (replaceN5 (.Iop .Omod [4, 5] 4 4))
/- The wrong number of arguments. -/
#guard !check (replaceN5 (.Iop .Omod [5] 4 4))
/- The successor expects a state, but gets the result of the function. -/
#guard !check (replaceN5 (.Ireturn none))

/- The generated graph also follows the RTL code that it was generated from. -/
#guard (Labels.ofGraph cccfg' prog.entrypoint).check prog cccfg'
#guard GCD.gcdLabels.check prog GCD.gcdCFG

/- Another instruction, or the wrong entry point. -/
#guard !GCD.gcdLabels.check prog (replaceN5 (.Iop .Omod [4, 5] 4 4))
#guard !(Labels.ofGraph cccfg' 9).check prog cccfg'

/-! ### The front-end -/

end Graphiti.CFG.Test
