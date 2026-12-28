/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.Example
public meta import Graphiti.Projects.CFG.Example
public import Graphiti.Projects.CFG.Frontend
public meta import Graphiti.Projects.CFG.Frontend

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

/-- Translate a function of a program in JSON. -/
def translates (json : String) (name : Option String := none) : Bool :=
  (Function.parse json name >>= Function.toCFG).isOk

#guard translates random "f"
/- The program has two functions, `main` has a call, and `g` does not exist. -/
#guard !translates random
#guard !translates random "main"
#guard !translates random "g"

/- The output of CompCert for `tests/cfg/gcd.c`. -/
#guard translates (include_str "../../tests/cfg/gcd.rtl.json")

/- Only the selected function has to be supported. -/
def withTailcall := r#"{
"f": {"params": [1], "stacksize": 0, "entrypoint": 1, "code": {"1": {"Ireturn": {"reg": 1}}}},
"g": {"params": [1], "stacksize": 0, "entrypoint": 1, "code": {"1": {"Itailcall": {"function": {"inr": {"val": "f"}}, "args": [1]}}}}
}"#

#guard translates withTailcall "f"
#guard !translates withTailcall "g"

def withCode (entrypoint : Node) (code : List (String × Instruction)) : Function :=
  { params := [1], stacksize := 0, entrypoint, code := Std.TreeMap.ofList code compare }

#guard (withCode 2 [("2", .Iop .Omove [1] 3 1), ("1", .Ireturn (some 3))]).toCFG.isOk
/- Code that is not reachable is ignored. -/
#guard (withCode 2 [("9", .Inop 2), ("2", .Iop .Omove [1] 3 1), ("1", .Ireturn (some 3))]).toCFG.isOk
/- A missing node, the wrong number of registers, and a loop through the entry point. -/
#guard !(withCode 2 [("2", .Iop .Omove [1] 3 8), ("1", .Ireturn (some 3))]).toCFG.isOk
#guard !(withCode 2 [("2", .Iop .Oadd [1] 3 1), ("1", .Ireturn (some 3))]).toCFG.isOk
#guard !(withCode 2 [("2", .Icond (.Ccompimm .Cne 0) [1] 2 1), ("1", .Ireturn (some 3))]).toCFG.isOk

/-! ### Reducing joins and splits -/

/- The components `a.1.1` and `a.2` of a value that is split into `((_, _), _)`. -/
#guard bringTogether [("a", true), ("b", true)] [("a", false)] =
  some [⟨.splitComm, "b"⟩, ⟨.pureSplitLeft, "a"⟩, ⟨.splitAssocR, "a"⟩]
/- A common prefix does not matter, and the order of the components does. -/
#guard bringTogether [("c", true), ("a", true)] [("c", true), ("a", false)] = some []
#guard bringTogether [("a", false)] [("a", true)] = some [⟨.splitComm, "a"⟩]
/- The components of different values, or a value and its component. -/
#guard bringTogether [("a", true)] [("b", false)] = none
#guard bringTogether [("a", true)] [("a", true), ("b", true)] = none

/-- The number of nodes that satisfy `p` after lowering a function without an oracle. -/
def countLowered (p : DFGandCFG → Bool) (f : Function) : Option Nat := do
  let g ← f.toCFG.toOption
  let g ← resToOption (lowerToDFG noOracle g |>.run { (default : RewriteState String DFGandCFG) with log_graphs := false })
  return g.modules.toList.countP (p ·.2.2)

/-- A loop `while (r1 != 0) { body }` for every body, and then `r9 = r2; return r9`. -/
def loops (bodies : List (List (Operation × List Reg × Reg))) : Function :=
  let ret := (2, [("2", .Iop .Omove [2] 9 1), ("1", .Ireturn (some 9))])
  let (entry, code) := bodies.foldr (init := ret) fun body (exit, code) =>
    let head := code.length + 1
    let entry := head + body.length + 1
    (entry, code ++ [(toString head, .Icond (.Ccompimm .Cne 0) [1] (entry - 1) exit), (toString entry, .Inop head)] ++
      body.reverse.mapIdx fun i (op, args, dest) => (toString (head + i + 1), .Iop op args dest (head + i)))
  withCode entry code

/-- Every loop is lowered to a pure node for the condition and one for the body, without joins and splits. -/
def reduces (bodies : List (List (Operation × List Reg × Reg))) : Bool :=
  countLowered (JSType.isPure ·) (loops bodies) = some (2 * bodies.length) &&
  countLowered (fun t => JSType.isJoin t || JSType.isSplit t) (loops bodies) = some 0

/- Values that are used several times, a permutation of the registers, and a value that is not used. -/
#guard reduces [[(.Omul, [2, 3], 4), (.Oadd, [4, 2], 3), (.Oaddimm (-1), [1], 1)]]
#guard reduces [[(.Omove, [2], 4), (.Omove, [3], 2), (.Omove, [4], 3), (.Oaddimm (-1), [1], 1)]]
#guard reduces [[(.Omul, [2, 3], 4), (.Oxor, [2, 3], 4), (.Oadd, [4, 2], 2), (.Oaddimm (-1), [1], 1)]]
/- The body of a loop on which the oracle did not finish. -/
#guard reduces [[(.Omul, [5, 3], 8), (.Oadd, [8, 2], 5), (.Oxor, [2, 1], 2), (.Omul, [1, 5], 7), (.Oadd, [7, 3], 1),
  (.Oaddimm (-1), [4], 4)]]
/- Every loop is normalised, not only the first match, and none at all is fine as well. -/
#guard reduces [[(.Oadd, [2, 3], 2), (.Oaddimm (-1), [1], 1)], [(.Omul, [2, 1], 2), (.Oaddimm (-2), [1], 1)],
  [(.Oxor, [2, 1], 3), (.Omove, [3], 2), (.Oaddimm (-1), [1], 1)]]
#guard reduces []

/- The first loop contains an `if`, so its body is not a single pure node.  This does not keep the second one from being
normalised: `while (r1 != 0) { if (r2 != 0) r1 = r1 - 1; else r1 = r1 - 2 }; while (r1 != 0) { r1 = r1 - 1 }; return r1`.
Two of the four pure nodes belong to the `if`. -/
#guard countLowered (JSType.isPure ·) (withCode 9 [("9", .Inop 8), ("8", .Icond (.Ccompimm .Cne 0) [1] 7 4),
  ("7", .Icond (.Ccompimm .Cne 0) [2] 6 5), ("6", .Iop (.Oaddimm (-1)) [1] 1 8), ("5", .Iop (.Oaddimm (-2)) [1] 1 8),
  ("4", .Inop 3), ("3", .Icond (.Ccompimm .Cne 0) [1] 2 1), ("2", .Iop (.Oaddimm (-1)) [1] 1 3), ("1", .Ireturn (some 1))]) = some 4

#guard toString (Operation.Oaddimm (-1)) = "Oaddimm (-1)"
#guard toString (Operation.Ocmp (.Ccompimm .Cne 0)) = "Ocmp (Ccompimm Cne 0)"

end Graphiti.CFG.Test
