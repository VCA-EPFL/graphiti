/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.MoveRW
public import Graphiti.Projects.CFG.Semantics.Refinement

/-!
# `rw_noteq` and `rw_eq` are not refinements

Both rewrites let a read overtake a write.  In the left-hand sides a value only leaves on `o_v` after the write received
both the state on `i_ctx` and the value on `i_v`.  In the right-hand side of `rw_noteq` the value leaves as soon as the
state arrived, and in the right-hand side of `rw_eq` as soon as the value to be written arrived.  An environment can
observe the difference: it can wait for `o_v` before it sends the other token.

No other meaning of `writes` helps.  The `fork` of the left-hand side is a queue, so the write would have to emit its new
state before it knows the value that is written, and the very same state later leaves on `o_ctx`.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG.MoveRW

/-- Unsound rewrite: lets a read of a different register overtake a write. -/
def rw_noteq : RewriteHigh String DFGandCFG where
  params := 3
  lhs := fun l _ => [graphv2|
    i_ctx [io];
    i_v [io];
    o_ctx [io];
    o_v [io];

    write [type=$(.rw (.writes (extractList l[0])))];
    fork [type=$(.dfg .fork)];
    read [type=$(.rw (.reads (extractList l[2])))];

    i_v -> write [to="in2"];
    i_ctx -> write [to="in1"];
    fork -> o_ctx [from="out2"];
    read -> o_v [from="out1"];

    write -> fork [from="out1", to="in1"];
    fork -> read [from="out1", to="in1"];
  ]
  rhs := fun l _ => [graphv2|
    i_ctx [io];
    i_v [io];
    o_ctx [io];
    o_v [io];

    write [type=$(.rw (.writes (extractList l[0])))];
    fork [type=$(.dfg .fork)];
    read [type=$(.rw (.reads (extractList l[2])))];

    i_ctx -> fork [to="in1"];
    i_v -> write [to="in2"];
    write -> o_ctx [from="out1"];
    read -> o_v [from="out1"];

    fork -> write [from="out2", to="in1"];
    fork -> read [from="out1", to="in1"];
  ]
  predicate := fun v =>
    let l0 := extractList v[0].type
    let l1 := extractList v[2].type
    l0.length == 1
    && l1.length == 1
    && (l0[0]?.getD 0) != (l1[0]?.getD 0)
  name := "rw-noteq"

/-- Unsound rewrite: lets a read of the same register overtake a write. -/
def rw_eq : RewriteHigh String DFGandCFG where
  params := 3
  lhs := fun l _ => [graphv2|
    i_ctx [io];
    i_v [io];
    o_ctx [io];
    o_v [io];

    write [type=$(.rw (.writes (extractList l[0])))];
    fork [type=$(.dfg .fork)];
    read [type=$(.rw (.reads (extractList l[2])))];

    i_v -> write [to="in2"];
    i_ctx -> write [to="in1"];
    fork -> o_ctx [from="out2"];
    read -> o_v [from="out1"];

    write -> fork [from="out1", to="in1"];
    fork -> read [from="out1", to="in1"];
  ]
  rhs := fun l _ => [graphv2|
    i_ctx [io];
    i_v [io];
    o_ctx [io];
    o_v [io];

    write [type=$(.rw (.writes (extractList l[0])))];
    fork [type=$(.dfg (.fork .val))];

    i_v -> fork [to="in1"];
    i_ctx -> write [to="in1"];
    write -> o_ctx [from="out1"];
    fork -> o_v [from="out1"];

    fork -> write [from="out2", to="in2"];
  ]
  predicate := fun v =>
    let l0 := extractList v[0].type
    let l1 := extractList v[2].type
    l0.length == 1
    && l1.length == 1
    && (l0[0]?.getD 0) == (l1[0]?.getD 0)
  name := "rw-eq"

variable {ge : Genv}

def exampleState : State := ⟨.undef, fun _ => .undef, {}⟩

def exampleNodes (r₁ r₂ : Reg) : Vector (Graphiti.Node String DFGandCFG) 3 :=
  #v[⟨"write", default, .rw (.writes [r₁])⟩, ⟨"fork", default, .dfg .fork⟩, ⟨"read", default, .rw (.reads [r₂])⟩]

theorem extractList_exampleNodes (r₁ r₂ : Reg) :
    extractList (exampleNodes r₁ r₂)[0].type = [r₁] ∧ extractList (exampleNodes r₁ r₂)[2].type = [r₂] := ⟨rfl, rfl⟩

/-- The read emits its value before the value to be written arrives. -/
theorem not_rw_noteq_sound : ¬ Sound ge rw_noteq := by
  intro h
  refine absurd (h.built (exampleNodes 0 1) default (I := ?I) (S := ?S) (imod := ?im) (smod := ?sm) (by decide)
    ?wf ?hi ?hs) ?_
  all_goals try (dsimp only [rw_noteq]; cfg_lower; simp only [extractList_exampleNodes])
  case wf => cfg_well_formed [List.length_cons, List.length_nil]
  case hi => cfg_build [List.length_cons, List.length_nil]
  case hs => cfg_build [List.length_cons, List.length_nil]
  let σ := exampleState
  refine not_refines_of_invariant (i := ⟨.top, "i_ctx"⟩) (o := ⟨.top, "o_v"⟩) (ks := [0])
    (fun (⟨⟨_, w⟩, ⟨a, b⟩, q⟩ : (List State × (Nat → List Val)) × (List State × List State) × (Nat → List Val)) =>
      w 0 = [] ∧ a = [] ∧ b = [] ∧ q 0 = [])
    (s₀ := (([], fun _ => []), ([], []), fun _ => [])) (s₁ := (([], fun _ => []), ([σ], [σ]), fun _ => []))
    (s₂ := (([], fun _ => []), ([], [σ]), fun k => ([1][k]?.map σ.regs).toList))
    (s₃ := (([], fun _ => []), ([], [σ]), Function.update (fun k => ([1][k]?.map σ.regs).toList) 0 []))
    (v := σ) (w := σ.regs 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals dsimp only [PortMap.getIO, reduceAssocListfind?, Runs, Module.liftL, Module.liftR]
  all_goals simp
  all_goals grind

/-- The value to be written leaves before the state arrives. -/
theorem not_rw_eq_sound : ¬ Sound ge rw_eq := by
  intro h
  refine absurd (h.built (exampleNodes 0 0) default (I := ?I) (S := ?S) (imod := ?im) (smod := ?sm) (by decide)
    ?wf ?hi ?hs) ?_
  all_goals try (dsimp only [rw_eq]; cfg_lower; simp only [extractList_exampleNodes])
  case wf => cfg_well_formed [List.length_cons, List.length_nil]
  case hi => cfg_build [List.length_cons, List.length_nil]
  case hs => cfg_build [List.length_cons, List.length_nil]
  let v : Val := .undef
  refine not_refines_of_invariant (i := ⟨.top, "i_v"⟩) (o := ⟨.top, "o_v"⟩) (ks := [])
    (fun (⟨⟨s, _⟩, ⟨a, b⟩, q⟩ : (List State × (Nat → List Val)) × (List State × List State) × (Nat → List Val)) =>
      s = [] ∧ a = [] ∧ b = [] ∧ q 0 = [])
    (s₀ := (([], fun _ => []), ([], []))) (s₁ := (([], fun _ => []), ([v], [v])))
    (s₂ := (([], fun _ => []), ([v], [v]))) (s₃ := (([], fun _ => []), ([], [v])))
    (v := v) (w := v) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals dsimp only [PortMap.getIO, reduceAssocListfind?, Runs, Module.liftL, Module.liftR]
  all_goals simp
  grind

/-- info: 'Graphiti.CFG.MoveRW.not_rw_noteq_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_rw_noteq_sound

/-- info: 'Graphiti.CFG.MoveRW.not_rw_eq_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_rw_eq_sound

end Graphiti.CFG.MoveRW
