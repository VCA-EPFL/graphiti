/-
Copyright (c) 2024 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Simp
public import Graphiti.Core.TreeMap.Lemmas
public import Graphiti.Core.Graph.Module
public import Graphiti.Core.Graph.ExprHigh
public import Graphiti.Core.Graph.Environment
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Dataflow.TypeExpr

@[expose] public section

namespace Graphiti.NatModule

@[drunfold, drcomponents] def io (T : Type) : NatModule (List T) :=
  {
    inputs := .ofList [(0, ⟨ T, λ s tt s' => s' = s.concat tt ⟩)],
    outputs := .ofList [(0, ⟨ T, λ s tt s' => s = tt :: s' ⟩)],
    init_state := λ s => s = [],
  }

@[drunfold, drcomponents]
def merge_inputs {S} (mod : NatModule S) (in1 in2 : InternalPort Nat) : Option (NatModule S)  := do
  let in1_t ← mod.inputs[in1]?
  let in2_t ← mod.inputs[in2]?
  let rmin2 := mod.inputs.erase in2
  some {
    inputs := rmin2.insert in2 ⟨ in1_t.1 × in2_t.1, λ s (v1,v2) s' =>
      ∃ s_int, in1_t.2 s v1 s_int ∧ in2_t.2 s_int v2 s'⟩,
    outputs := mod.outputs,
    internals := mod.internals,
    init_state := mod.init_state,
  }

@[drunfold, drcomponents]
def merge_outputs {S} (mod : NatModule S) (out1 out2 : InternalPort Nat) : Option (NatModule S) := do
  let out1_t ← mod.outputs[out1]?
  let out2_t ← mod.outputs[out2]?
  let rmout2 := mod.outputs.erase out2
  some {
    inputs := mod.inputs
    outputs := rmout2.insert out2 ⟨ out1_t.1 × out2_t.1, λ s (v1,v2) s' =>
      ∃ s_int, out1_t.2 s v1 s_int ∧ out2_t.2 s_int v2 s' ⟩,
    internals := mod.internals,
    init_state := mod.init_state,
  }

abbrev Named (s : String) (T : Type _) := T

@[drunfold, drcomponents] def merge T (n : Nat) (name : String := "merge") : NatModule (Named name (List T)) :=
  {
    inputs := .ofList <| List.range n |>.map (Prod.mk ↑·
      ⟨ T, λ oldList newElement newList => newList = newElement :: oldList ⟩
    ),
    outputs := .ofList [
      (0, ⟨ T, λ oldList oldElement newList =>
        ∃ i, newList = oldList.remove i ∧ oldElement = oldList.get i ⟩)
    ],
    init_state := λ s => s = [],
  }

-- Strictest definition of a merge, where input are totally ordered
@[drunfold, drcomponents]
def merge' T (n : Nat) (name : String := "merge'") : NatModule (Named name (List T)) :=
  {
    inputs := .ofList <| List.range n |>.map (Prod.mk ↑·
      ⟨ T, λ oldList newElement newList => newList = oldList.concat newElement ⟩
    ),
    outputs := .ofList [
      (0, ⟨ T, λ oldList oldElement newList => oldList = oldElement :: newList⟩)
    ],
    init_state := λ s => s = [],
  }

@[drunfold, drcomponents]
def cntrl_merge T (name : String := "cntrl_merge") : NatModule (Named name (List T × List Bool)) :=
  {
    inputs := .ofList [ (0, ⟨ T, λ (oldListL, oldListR) newElement (newListL, newListR) =>
                    newListL = oldListL.concat newElement ∧ newListR = oldListR.concat true ⟩)
              , (1, ⟨ T, λ (oldListL, oldListR) newElement (newListL, newListR) =>
                    newListL = oldListL.concat newElement ∧ newListR = oldListR.concat false ⟩)
              ],
    outputs := .ofList [ (0, ⟨ T, λ (oldListL, oldListR) oldElement (newListL, newListR) =>
                    oldElement :: newListL = oldListL ∧ newListR = oldListR ⟩)
               , (1, ⟨ Bool, λ (oldListL, oldListR) oldElement (newListL, newListR) =>
                    oldElement :: newListR = oldListR ∧ newListL = oldListL ⟩)
               ],
    init_state := λ s => s = ⟨[], []⟩,
  }

@[drunfold, drcomponents]
def cntrl_merge_n T (n : Nat) (name : String := "cntrl_merge_n") : NatModule (Named name (List T × List Nat)) :=
  {
    inputs := .ofList <| List.range n |>.map (Prod.mk ↑· (⟨ T, λ (oldListL, oldListR) newElement (newListL, newListR) =>
                newListL = oldListL.concat newElement ∧ newListR = oldListR.concat n ⟩)),
    outputs := .ofList [ (0, ⟨ T, λ (oldListL, oldListR) oldElement (newListL, newListR) =>
                       oldElement :: newListL = oldListL ∧ newListR = oldListR ⟩)
               , (1, ⟨ Nat, λ (oldListL, oldListR) oldElement (newListL, newListR) =>
                       oldElement :: newListR = oldListR ∧ newListL = oldListL ⟩)
               ],
    init_state := λ s => s = ⟨[], []⟩,
  }

-- @[drunfold] def fork T (n : Nat) : NatModule (Named name (List T)) :=
--   { inputs := .ofList [(0, ⟨ T, λ oldList newElement newList => newList = oldList.concat newElement ⟩)],
--     outputs := .ofList <| List.range n |>.map (Prod.mk ↑· ⟨ T, λ oldList oldElement newList => oldElement :: newList = oldList⟩)
--   }

@[drunfold, drcomponents]
def fork2 T (name := "fork2") : NatModule (Named name (List T × List T)) :=
  {
    inputs := .ofList [
      (0, ⟨ T, λ (oldListL, oldListR) newElement (newListL, newListR) =>
        newListR = oldListR.concat newElement ∧ newListL = oldListL.concat newElement ⟩),
    ],
    outputs := .ofList [
      (0, ⟨ T, λ (oldListL, oldListR) oldElement (newListL, newListR) =>
        oldElement :: newListL = oldListL ∧ newListR = oldListR ⟩),
      (1, ⟨ T, λ (oldListL, oldListR) oldElement (newListL, newListR) =>
        oldElement :: newListR = oldListR ∧ newListL = oldListL ⟩),
    ]
    init_state := λ s => s = ⟨[], []⟩,
  }

def push_n {T} (n : Nat) (l : List (List T)) (t : T) : Option (List (List T)) :=
  List.range n |>.foldlM (λ m i => l[i]? >>= λ l' => m.set i (l'.concat t)) (List.replicate n [])

def cons_n {T} (n : Nat) (l : List (List T)) (t : T) : Option (List (List T)) :=
  l[n]? >>= λ l' => l.set n (t :: l')

@[drunfold, drcomponents] def fork T (n : Nat) : NatModule (List (List T)) :=
  {
    inputs := .ofList [(0, ⟨ T, λ ol el nl => .some nl = push_n n ol el ⟩)],
    outputs := .ofList <| List.range n |>.map (
        λ (ind : Nat) => ((ind : InternalPort Nat), ⟨ T, λ ol el nl =>
          .some ol = cons_n ind nl el
      ⟩)),
    init_state := λ s => s = List.replicate n [],
  }

@[drunfold, drcomponents] def queue T (name := "queue") : NatModule (Named name (List T)) :=
  {
    inputs := .ofList [
      (0, ⟨ T, λ oldList newElement newList => newList = oldList.concat newElement ⟩)
    ],
    outputs := .ofList [
      (0, ⟨ T, λ oldList oldElement newList =>  oldElement :: newList = oldList ⟩)
    ]
    init_state := λ s => s = [],
  }

@[drunfold, drcomponents]
def init T (default : T) (name := "init") : NatModule (Named name (List T × Bool)) :=
  {
    inputs := .ofList [
      (0, ⟨ T, λ (oldList, oldState) newElement (newList, newState) =>
        newList = oldList.concat newElement ∧ oldState = newState ⟩)
    ],
    outputs := .ofList [(0, ⟨ T, λ (oldList, oldState) oldElement (newList, newState) =>
      if oldState then
        oldElement :: newList = oldList ∧ oldState = newState
      else
        newList = oldList ∧ newState = true ∧ oldElement = default ⟩)
    ],
    init_state := λ s => s = ⟨[], false⟩,
  }

@[drunfold, drcomponents]
def join T T' (name := "join") : NatModule (Named name (List T × List T')) :=
  {
    inputs := .ofList [
      (0, ⟨ T, λ ol el nl => nl.1 = ol.1.concat el ∧ nl.2 = ol.2⟩),
      (1, ⟨ T', λ ol el nl => nl.2 = ol.2.concat el ∧ nl.1 = ol.1⟩),
    ],
    outputs := .ofList [
      (0, ⟨ T × T', λ ol el nl => ol.1 = el.1 :: nl.1 ∧ ol.2 = el.2 :: nl.2 ⟩),
    ]
    init_state := λ s => s = ⟨[], []⟩,
  }

@[drunfold, drcomponents]
def split T T' (name := "split") : NatModule (Named name (List T × List T')) :=
  {
    inputs := .ofList [
      (0, ⟨ T × T', λ (oldListL, oldListR) (newElementL, newElementR) (newListL, newListR) =>
        newListL = oldListL.concat newElementL ∧ newListR = oldListR.concat newElementR⟩)
    ],
    outputs := .ofList [
      (0, ⟨ T, λ (oldListL, oldListR) oldElementL (newListL, newListR) =>
        oldListL = oldElementL :: newListL ∧ oldListR = newListR ⟩),
      (1, ⟨ T', λ (oldListL, oldListR) oldElementR (newListL, newListR) =>
         oldListR = oldElementR :: newListR ∧ oldListL = newListL ⟩)
    ],
    init_state := λ s => s = ⟨[], []⟩,
  }

/--
The oldest value of a `branch` whose condition is `b`, with the values and conditions that remain.  A value is paired
with the condition at the same position.  Older pairs whose condition is `!b` stay where they are, so each output of a
`branch` stays in order but does not wait for the other output.
-/
@[simp] def branchPop {T} (b : Bool) : List T → List Bool → Option (T × List T × List Bool)
  | [], _ => none
  | _ :: _, [] => none
  | v :: vs, c :: cs =>
    if c = b then some (v, vs, cs) else (branchPop b vs cs).map fun p => (p.1, v :: p.2.1, c :: p.2.2)

section BranchPop

variable {T : Type _} {b : Bool} {vs vs' : List T} {cs cs' : List Bool} {x : T}

theorem branchPop_append_vals {ws : List T} (h : branchPop b vs cs = some (x, vs', cs')) :
    branchPop b (vs ++ ws) cs = some (x, vs' ++ ws, cs') := by
  fun_induction branchPop b vs cs generalizing vs' cs' <;> simp_all [Option.map_eq_some_iff] <;> grind

theorem branchPop_append_conds {ds : List Bool} (h : branchPop b vs cs = some (x, vs', cs')) :
    branchPop b vs (cs ++ ds) = some (x, vs', cs' ++ ds) := by
  fun_induction branchPop b vs cs generalizing vs' cs' <;> simp_all [Option.map_eq_some_iff] <;> grind

theorem branchPop_length (h : branchPop b vs cs = some (x, vs', cs')) :
    vs.length = vs'.length + 1 ∧ cs.length = cs'.length + 1 := by
  fun_induction branchPop b vs cs generalizing vs' cs' <;> simp_all [Option.map_eq_some_iff] <;> grind

theorem branchPop_perm (h : branchPop b vs cs = some (x, vs', cs')) :
    (vs.zip cs).Perm ((x, b) :: vs'.zip cs') := by
  fun_induction branchPop b vs cs generalizing vs' cs' <;> simp_all [Option.map_eq_some_iff]
  rename_i ih
  obtain ⟨_, _, h, rfl, rfl⟩ := h
  apply ((ih h).cons _).trans
  apply List.Perm.swap

/-- The pairs with condition `b` lose their oldest element. -/
theorem branchPop_filter_eq (h : branchPop b vs cs = some (x, vs', cs')) :
    (vs.zip cs).filter (·.2 == b) = (x, b) :: (vs'.zip cs').filter (·.2 == b) := by
  fun_induction branchPop b vs cs generalizing vs' cs' <;> simp_all [Option.map_eq_some_iff]
  rename_i ih
  obtain ⟨_, _, h, rfl, rfl⟩ := h
  simp_all [ih h]

/-- The pairs with condition `!b` are unchanged. -/
theorem branchPop_filter_ne (h : branchPop b vs cs = some (x, vs', cs')) :
    (vs.zip cs).filter (·.2 == !b) = (vs'.zip cs').filter (·.2 == !b) := by
  fun_induction branchPop b vs cs generalizing vs' cs' <;> simp_all [Option.map_eq_some_iff]
  rename_i c _ _ ih
  obtain ⟨_, _, h, rfl, rfl⟩ := h
  have := ih h
  cases b <;> cases c <;> simp_all

theorem branchPop_replicate {pv rv : List T} {rc : List Bool} :
    branchPop b (pv ++ x :: rv) (List.replicate pv.length (!b) ++ b :: rc)
      = some (x, pv ++ rv, List.replicate pv.length (!b) ++ rc) := by
  induction pv <;> simp_all [List.replicate_succ]

/-- `branchPop b` skips a prefix of pairs whose condition is `!b` and removes the first pair whose condition is `b`. -/
theorem branchPop_eq_some_iff :
    branchPop b vs cs = some (x, vs', cs') ↔
    ∃ pv rv rc, vs = pv ++ x :: rv ∧ cs = List.replicate pv.length (!b) ++ b :: rc
      ∧ vs' = pv ++ rv ∧ cs' = List.replicate pv.length (!b) ++ rc := by
  refine ⟨fun h => ?_, ?_⟩
  · fun_induction branchPop b vs cs generalizing vs' cs' <;>
      simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq, Option.map_eq_some_iff, *] at h
    · refine ⟨[], ?_⟩
      simp_all
    · rename_i v _ c _ hc ih
      obtain ⟨⟨y, vs'', cs''⟩, h, e⟩ := h
      simp only at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨pv, rv, rc, rfl, rfl, rfl, rfl⟩ := ih h
      refine ⟨v :: pv, rv, rc, ?_⟩
      cases b <;> cases c <;> simp_all [List.replicate_succ]
  · rintro ⟨pv, rv, rc, rfl, rfl, rfl, rfl⟩
    apply branchPop_replicate

end BranchPop

/--
A `branch` sends each value to `out1` if its condition is `true` and to `out2` if it is `false`.  Each output emits its
values in order, but the two outputs do not wait for each other, as if each output had its own buffer.
-/
@[drunfold, drcomponents]
def branch T (name := "branch") : NatModule (Named name (List T × List Bool)) :=
  {
    inputs := .ofList [
      (0, ⟨ T, λ (oldValList, oldBoolList) val (newValList, newBoolList) =>
       newValList = oldValList.concat val ∧ newBoolList = oldBoolList ⟩),
      (1, ⟨ Bool, λ (oldValList, oldBoolList) b (newValList, newBoolList) =>
       newValList = oldValList ∧ newBoolList = oldBoolList.concat b ⟩)
    ]
    outputs := .ofList [
      (0, ⟨ T, λ (oldValList, oldBoolList) val (newValList, newBoolList) =>
        branchPop true oldValList oldBoolList = some (val, newValList, newBoolList) ⟩),
      (1, ⟨ T, λ (oldValList, oldBoolList) val (newValList, newBoolList) =>
        branchPop false oldValList oldBoolList = some (val, newValList, newBoolList) ⟩)
    ],
    init_state := λ s => s = ⟨[], []⟩,
  }

@[drunfold, drcomponents]
def mux T (name := "mux") : NatModule (Named name (List T × List T × List Bool)) :=
  {
    inputs := .ofList [
      (2, ⟨ T, λ (oldTrueList, oldFalseList, oldBoolList) val (newTrueList, newFalseList, newBoolList) =>
        newTrueList = oldTrueList.concat val ∧ newFalseList = oldFalseList ∧ newBoolList = oldBoolList ⟩),
      (1, ⟨ T, λ (oldTrueList, oldFalseList, oldBoolList) val (newTrueList, newFalseList, newBoolList) =>
       newTrueList = oldTrueList ∧ newFalseList = oldFalseList.concat val ∧ newBoolList = oldBoolList ⟩),
      (0, ⟨ Bool, λ (oldTrueList, oldFalseList, oldBoolList) b (newTrueList, newFalseList, newBoolList) =>
       newTrueList = oldTrueList ∧ newFalseList = oldFalseList ∧ newBoolList = oldBoolList.concat b ⟩)
    ]
    outputs := .ofList [
      (0, ⟨ T, λ (oldTrueList, oldFalseList, oldBoolList) val (newTrueList, newFalseList, newBoolList) =>
        ∃ b, b :: newBoolList = oldBoolList
        ∧ if b then val :: newTrueList = oldTrueList ∧ newFalseList = oldFalseList
         else newTrueList = oldTrueList ∧ val :: newFalseList = oldFalseList ⟩)
    ],
    init_state := λ s => s = ⟨[], [], []⟩,
  }

@[drunfold, drcomponents]
def muxC T (name := "muxC") : NatModule (Named name (List T × List T × List Bool)) :=
  {
    inputs := .ofList [
      (2, ⟨ T, λ (oldTrueList, oldFalseList, oldBoolList) val (newTrueList, newFalseList, newBoolList) =>
        newTrueList = oldTrueList.concat val ∧ newFalseList = oldFalseList ∧ newBoolList = oldBoolList ⟩),
      (1, ⟨ T, λ (oldTrueList, oldFalseList, oldBoolList) val (newTrueList, newFalseList, newBoolList) =>
         newTrueList = oldTrueList ∧ newFalseList = oldFalseList.concat val ∧ newBoolList = oldBoolList ⟩),
      (0, ⟨ Bool, λ (oldTrueList, oldFalseList, oldBoolList) b (newTrueList, newFalseList, newBoolList) =>
         newTrueList = oldTrueList ∧ newFalseList = oldFalseList ∧ newBoolList = oldBoolList.concat b ⟩)
    ]
    outputs := .ofList [
      (0, ⟨ T × Bool, λ (oldTrueList, oldFalseList, oldBoolList) (val, b) (newTrueList, newFalseList, newBoolList) =>
        b :: newBoolList = oldBoolList
        ∧ if b then val :: newTrueList = oldTrueList ∧ newFalseList = oldFalseList
        else newTrueList = oldTrueList ∧ val :: newFalseList = oldFalseList ⟩)
    ],
    init_state := λ s => s = ⟨[], [], []⟩,
  }

@[drunfold, drcomponents]
def joinC T T' T'' (name := "joinC") : NatModule (Named name (List T × List (T'× T''))) :=
  {
    inputs := .ofList [
      (0, ⟨ T, λ (oldListL, oldListR) newElement (newListL, newListR) =>
        newListL = oldListL.concat newElement ∧ newListR = oldListR⟩),
      (1, ⟨ T' × T'', λ (oldListL, oldListR) newElement (newListL, newListR) =>
       newListR = oldListR.concat newElement ∧ newListL = oldListL⟩),
    ],
    outputs := .ofList [
      (0, ⟨ T × T', λ (oldListL, oldListR) (oldElementL, oldElementR) (newListL, newListR) =>
         ∃ x, oldListL =  oldElementL :: newListL ∧ oldListR = (oldElementR, x) :: newListR ⟩)
    ],
    init_state := λ s => s = ⟨[], []⟩,
  }

@[drunfold, drcomponents] def empty (name := "empty") : NatModule (Named name Unit) :=
  {
    inputs := ∅,
    outputs := ∅,
    init_state := λ _ => True,
  }

@[drunfold, drcomponents] def bag T (name := "bag") : NatModule (Named name (List T)) :=
  {
    inputs := .ofList [
      (0, ⟨ T, λ oldList newElement newList => newList = oldList.concat newElement ⟩)
    ],
    outputs := .ofList [
      (0, ⟨ T, λ oldList oldElement newList => ∃ i, newList = oldList.remove i ∧ oldElement = oldList.get i ⟩)
    ],
    init_state := λ s => s = [],
  }

@[drunfold, drcomponents]
def tagger_untagger (TagT : Type 0) [_i: Key TagT] (T : Type 0) (name := "tagger_untagger") : NatModule (Named name (List TagT × (Std.ExtTreeMap TagT T))) :=
  {
    inputs := .ofList [
      -- Complete computation
      (0, ⟨ TagT × T, λ (oldOrder, oldMap) (tag,el) (newOrder, newMap) =>
        -- Tag must be used, but no value ready, otherwise block:
        (tag ∈ oldOrder ∧ oldMap[tag]? = none) ∧
        newMap = oldMap.insert tag el ∧ newOrder = oldOrder⟩)
    ],
    outputs := .ofList [
      -- Allocate fresh tag
      (0, ⟨ TagT, λ (oldOrder, oldMap) (tag) (newOrder, newMap) =>
        -- Tag must be unused otherwise block (alternatively we
        -- could an implication to say undefined behavior):
        (tag ∉ oldOrder ∧ oldMap[tag]? = none) ∧
        newMap = oldMap ∧ newOrder = tag :: oldOrder⟩),
        -- Dequeue + free tag
      (1, ⟨ T, λ (oldorder, oldmap) el (neworder, newmap) =>
        -- tag must be used otherwise, but no value brought, undefined behavior:
        ∃ l tag , oldorder = l.cons tag ∧ oldmap[tag]? = some el ∧
        newmap = oldmap.erase tag ∧ neworder = l ⟩),
    ],
    init_state := λ s => s = ⟨[], ∅⟩,
  }

/--
Essentially tagger + join without internal rule
-/
@[drunfold, drcomponents]
def tagger_untagger_val (TagT : Type 0) [_i: Key TagT] (T T' : Type 0) (name := "tagger_untagger_val") : NatModule (Named name (List TagT × Std.ExtTreeMap TagT T' × List T)) :=
  {
    inputs := .ofList [
      -- Complete computation
      -- Models the input of the Cal + Untagger (coming from a previously tagged region)
      (0, ⟨ TagT × T', λ (oldOrder, oldMap, oldVal) (tag,el) (newOrder, newMap, newVal) =>
        -- Tag must be used, but no value ready, otherwise block:
        (tag ∈ oldOrder ∧ oldMap[tag]? = none) ∧
        newMap = oldMap.insert tag el ∧ newOrder = oldOrder ∧ newVal = oldVal ⟩),
      -- Enq a value to be tagged
      -- Models the input of the Tagger (coming from outside)
      (1, ⟨ T, λ (oldOrder, oldMap, oldVal) v (newOrder, newMap, newVal) =>
        newMap = oldMap ∧ newOrder = oldOrder ∧ newVal = oldVal.concat v ⟩)
    ],
    outputs := .ofList [
      -- Allocate fresh tag and output with value
      -- Models the output of the Tagger
      (0, ⟨ TagT × T, λ (oldOrder, oldMap, oldVal) (tag, v) (newOrder, newMap, newVal) =>
        -- Tag must be unused otherwise block (alternatively we
        -- could an implication to say undefined behavior):
        (tag ∉ oldOrder ∧ oldMap[tag]? = none) ∧
        newMap = oldMap ∧ newOrder = oldOrder.concat tag ∧ v :: newVal = oldVal⟩),
        -- Dequeue + free tag
        -- Models the output of the Cal + Untagger
      (1, ⟨ T', λ (oldorder, oldmap, oldVal) el (neworder, newmap, newVal) =>
        -- tag must be used otherwise, but no value brought, undefined behavior:
        ∃ tag , oldorder = tag :: neworder ∧ oldmap[tag]? = some el ∧
        newmap = oldmap.erase tag ∧ newVal = oldVal ⟩),
    ],
    init_state := λ s => s = ⟨[], ∅, []⟩,
  }

@[drunfold, drcomponents]
def tagger (TagT : Type) [DecidableEq TagT] T (name := "tagger") : NatModule (Named name (List (TagT × T) × List TagT)) :=
  {
    inputs := .ofList [
      -- Allocate tag
      (0, ⟨ T, λ (oldEl, oldOrder) el (newEl, newOrder) =>
        ∃ tag, tag ∉ oldOrder ∧ newEl = oldEl.concat (tag, el) ∧ newOrder = oldOrder.concat tag ⟩),
      -- Free tag
      (1, ⟨ TagT, λ (oldEl, oldOrder) t (newEl, newOrder) =>
        newOrder = oldOrder.erase t ∧ newEl = oldEl ⟩)
    ],
    outputs := .ofList [
      (0, ⟨ TagT × T, λ (oldEl, oldOrder) el (newEl, newOrder) =>
        el :: newEl = oldEl ∧ newOrder = oldOrder⟩)
    ],
    init_state := λ s => s = ⟨[], []⟩,
  }

@[drunfold, drcomponents]
def aligner TagT [DecidableEq TagT] T (name := "aligner") : NatModule (Named name (List (TagT × T) × List (TagT × T))) :=
  {
    inputs := .ofList [
      (0, ⟨ TagT × T, λ (oldListL, oldListR) newElement (newListL, newListR) =>
          newListL = oldListL.concat newElement ⟩),
      (1, ⟨ TagT × T, λ (oldListL, oldListR) newElement (newListL, newListR) =>
          newListR = oldListR.concat newElement ⟩)
    ],
    outputs := .ofList [
      (0, ⟨ (TagT × T) × (TagT × T), λ (oldListL, oldListR) oldElement (newListL, newListR) =>
         ∃ t v v', (t, v) ∈ oldListL ∧ (t, v') ∈ oldListR
           ∧ newListL = oldListL.eraseP (·.fst = t)
           ∧ newListR = oldListR.eraseP (·.fst = t)
           ∧ oldElement = ((t, v), (t, v')) ⟩)
    ],
    init_state := λ s => s = ⟨[], []⟩,
  }

@[drunfold, drcomponents]
def sink (T : Type _) (sz : Nat) (name := "sink") : NatModule (Named name Unit) :=
  {
    inputs := .ofList <| List.range sz |>.map (λ n => ⟨n, ⟨T, λ _ _ _ => True⟩⟩),
    outputs := ∅,
    init_state := λ _ => True,
  }

@[drunfold, drcomponents]
def unary_op {α R} (f : α → R) (name := "unary_op"): NatModule (Named name (List α)) :=
  {
    inputs := .ofList [
      (0, ⟨ α, λ oldList newElement newList => newList = oldList.concat newElement ⟩)
    ],
    outputs := .ofList [
      (0, ⟨ R, λ oldList oldElement newList => ∃ a, a :: newList = oldList ∧ oldElement = f a ⟩)
    ],
    init_state := λ s => s = [],
  }

@[drunfold, drcomponents]
def binary_op {α β R} (f : α → β → R) (name := "binary_op"): NatModule (Named name (List α × List β)) :=
  {
    inputs := .ofList [
        (0, ⟨ α, λ ol el nl => nl.1 = ol.1.concat el ∧ nl.2 = ol.2 ⟩),
        (1, ⟨ β, λ ol el nl => nl.2 = ol.2.concat el ∧ nl.1 = ol.1 ⟩),
      ],
    outputs := .ofList [
      (0, ⟨ R, λ ol el nl =>
        ∃ a b, ol.1 = a :: nl.1 ∧ ol.2 = b :: nl.2 ∧ el = f a b ⟩)
    ],
    init_state := λ s => s = ⟨[], []⟩,
  }

@[drunfold, drcomponents]
def ternary_op {α β γ R} (f : α → β → γ → R) (name := "ternary_op"): NatModule (Named name (List α × List β × List γ)) :=
  {
    inputs := .ofList [
      (0, ⟨ α, λ ol el nl => nl.1 = ol.1.concat el ∧ nl.2 = ol.2 ⟩),
      (1, ⟨ β, λ ol el nl => nl.2.1 = ol.2.1.concat el ∧ nl.1 = ol.1 ∧ nl.2.2 = ol.2.2 ⟩),
      (2, ⟨ γ, λ ol el nl => nl.2.2 = ol.2.2.concat el ∧ nl.1 = ol.1 ∧ nl.2.1 = ol.2.1 ⟩),
    ],
    outputs := .ofList [
      (0, ⟨ R, λ ol el nl =>
        ∃ a b g, ol.1 = a :: nl.1 ∧ ol.2.1 = b :: nl.2.1 ∧ ol.2.2 = g :: nl.2.2 ∧ el = f a b g ⟩)
    ],
    init_state := λ s => s = ⟨[], [], []⟩
  }

@[drunfold, drcomponents]
def constant {T} (t : T) (name := "constant") : NatModule (Named name (List Unit)) :=
  {
    inputs := .ofList [
      (0, ⟨ Unit, λ oldList newElement newList => newList = oldList.concat newElement ⟩)
    ],
    outputs := .ofList [
      (0, ⟨ T, λ oldList oldElement newList => ∃ a, a :: newList = oldList ∧ oldElement = t ⟩)
    ],
    init_state := λ s => s = [],
  }

@[drunfold, drcomponents]
def sync {T S} (name := "sync") : NatModule (Named name (List S × List T)) :=
  {
    inputs := .ofList [
      (0, ⟨ S, λ (lo, ro) s (ln, rn) => lo.concat s = ln ∧ ro = rn ⟩),
      (1, ⟨ T, λ (lo, ro) t (ln, rn) => ro.concat t = rn ∧ lo = ln ⟩)
    ],
    outputs := .ofList [
      (0, ⟨ T, λ (lo, ro) t (ln, rn) => ∃ s, lo = s :: ln ∧ ro = t :: rn ⟩)
    ],
    init_state := λ s => s = ⟨[], []⟩,
  }

@[drunfold, drcomponents]
def sync1 {T S} (name := "sync1") : NatModule (Named name (Option S × List T)) :=
  {
    inputs := .ofList [
      (0, ⟨ S, λ (lo, ro) s (ln, rn) => lo = none ∧ ln = some s ∧ ro = rn ⟩),
      (1, ⟨ T, λ (lo, ro) t (ln, rn) => ro.concat t = rn ∧ lo = ln ⟩)
    ],
    outputs := .ofList [
      (0, ⟨ T, λ (lo, ro) t (ln, rn) => ∃ s, lo = some s ∧ ln = none ∧ ro = t :: rn ⟩)
    ],
    init_state := λ s => s = ⟨none, []⟩,
  }

@[drunfold, drcomponents]
def dsync {T S} (f : T → S) (name := "dsync") : NatModule (Named name (List S × List T)) :=
  {
    inputs := .ofList [
        (0, ⟨ T, λ (lo, ro) t (ln, rn) => lo.concat (f t) = ln ∧ ro.concat t = rn ⟩),
      ],
    outputs := .ofList [
      (0, ⟨ S, λ (lo, ro) s (ln, rn) => lo = s :: ln ⟩),
      (1, ⟨ T, λ (lo, ro) t (ln, rn) => ro = t :: rn ⟩)
    ],
    init_state := λ s => s = ⟨[], []⟩,
  }

@[drunfold, drcomponents]
def dsyncU {T} (name := "dsyncU") : NatModule (Named name (List Unit × List T)) :=
  dsync (λ _ => ())

@[drunfold, drcomponents]
def dsync1 {T S} (f : T → S) (name := "dsync1") : NatModule (Named name (Option S × List T)) :=
  {
    inputs := .ofList [
      (0, ⟨ T, λ (lo, ro) t (ln, rn) => lo = none ∧ ln = some (f t) ∧ ro.concat t = rn ⟩),
    ],
    outputs := .ofList [
      (0, ⟨ S, λ (lo, ro) s (ln, rn) => lo = some s ∧ ln = none ⟩),
      (1, ⟨ T, λ (lo, ro) t (ln, rn) => ro = t :: rn ⟩)
    ],
    init_state := λ s => s = ⟨none, []⟩,
  }

@[drunfold, drcomponents]
def dsync1U {T} (name := "dsync1U") : NatModule (Named name (Option Unit × List T)) :=
  dsync1 (λ _ => ()) (name := name)

@[drunfold, drcomponents]
def load S T (name := "load") : NatModule (Named name (List S × List T)) :=
  {
    inputs := .ofList [
      (0, ⟨S, λ before el after => after.1 = before.1.concat el ∧ after.2 = before.2⟩),
      (1, ⟨T, λ before el after => after.2 = before.2.concat el ∧ after.1 = before.1⟩),
    ],
    outputs := .ofList [
      (0, ⟨S, λ before el after => el :: after.1 = before.1 ∧ after.2 = before.2⟩),
      (1, ⟨T, λ before el after => el :: after.2 = before.2 ∧ after.1 = before.1⟩),
    ],
    init_state := λ s => s = ⟨[], []⟩,
  }

@[drunfold, drcomponents]
def pure {S T} (f : S → T) (name := "pure") : NatModule (Named name (List T)) :=
  {
    inputs := .ofList [
      (0, ⟨S, λ before el after => after = before.concat (f el)⟩)
    ],
    outputs := .ofList [
      (0, ⟨T, λ before el after => el :: after = before⟩)
    ],
    init_state := λ s => s = [],
  }

section
variable {T} [Inhabited T]
opaque polymorphic_add : T → T → T
opaque polymorphic_sub : T → T → T
opaque polymorphic_mult : T → T → T
opaque polymorphic_div : T → T → T
opaque polymorphic_shift_left : T → T → T
opaque polymorphic_getelemptr : T → T → T → T

variable (T) in
opaque op0_function : String → T

opaque op1_function {T₁} : String → T₁ → T
opaque op2_function {T₁ T₂} : String → T₁ → T₂ → T
opaque op3_function {T₁ T₂ T₃} : String → T₁ → T₂ → T₃ → T

opaque constant_a : T
opaque constant_b : T
opaque constant_c : T
opaque constant_d : T
opaque constant_e : T
opaque constant_f : T
opaque constant_g : T
end

def operator1 T₁ T [Inhabited T] (s : String) :=
  unary_op (name := s!"operator1 {s}") (@op1_function T _ T₁ s)

def operator2 T₁ T₂ T [Inhabited T] (s : String) :=
  binary_op (name := s!"operator2 {s}") (@op2_function T _ T₁ T₂ s)

def operator3 T₁ T₂ T₃ T [Inhabited T] (s : String) :=
  ternary_op (name := s!"operator3 {s}") (@op3_function T _ T₁ T₂ T₃ s)

def cast S T [Inhabited T] :=
  unary_op (name := s!"cast") (@op1_function T _ S "cast")

/--
Essentially tagger + join without internal rule
-/
@[drunfold, drcomponents] def tagger_untagger_val_ghost (TagT : Type 0) [_i: Key TagT] (T : Type 0) (name := "tagger_untagger_val_ghost") : NatModule (NatModule.Named name (List (TagT × T) × Std.ExtTreeMap TagT (T × (Nat × T)) × List (T × (Nat × T)))) :=
  {
    inputs := .ofList [
      -- Complete computation
      -- Models the input of the Cal + Untagger (coming from a previously tagged region)
      (0, ⟨ (TagT × T) × (Nat × T), λ (oldOrder, oldMap, oldVal) ((tag,el), r) (newOrder, newMap, newVal) =>
        -- Tag must be used, but no value ready, otherwise block:
        (tag ∈ oldOrder.map Prod.fst ∧ oldMap[tag]? = none) ∧
        newMap = oldMap.insert tag (el, r) ∧ newOrder = oldOrder ∧ newVal = oldVal ⟩),
      -- Enq a value to be tagged
      -- Models the input of the Tagger (coming from outside)
      (1, ⟨ T, λ (oldOrder, oldMap, oldVal) v (newOrder, newMap, newVal) =>
        newMap = oldMap ∧ newOrder = oldOrder ∧ newVal = oldVal.concat (v, 0, v) ⟩)
    ],
    outputs := .ofList [
      -- Allocate fresh tag and output with value
      -- Models the output of the Tagger
      (0, ⟨ (TagT × T) × (Nat × T), λ (oldOrder, oldMap, oldVal) ((tag, v), z) (newOrder, newMap, newVal) =>
        -- Tag must be unused otherwise block (alternatively we
        -- could an implication to say undefined behavior):
        (tag ∉ oldOrder.map Prod.fst ∧ oldMap[tag]? = none) ∧
        newMap = oldMap ∧ newOrder = oldOrder.concat (tag, v) ∧ (v, z) :: newVal = oldVal⟩),
      -- Dequeue + free tag
      -- Models the output of the Cal + Untagger
      (1, ⟨ T, λ (oldorder, oldmap, oldVal) el (neworder, newmap, newVal) =>
        -- tag must be used otherwise, but no value brought, undefined behavior:
        ∃ tag r, oldorder = tag :: neworder ∧ oldmap[tag.fst]? = some (el, r) ∧
        newmap = oldmap.erase tag.fst ∧ newVal = oldVal ⟩),
    ],
    init_state := λ s => s = ⟨[], ∅, []⟩,
  }

namespace FixedSize

def BoundedList T n := { ls : List T // ls.length <= n }

def BoundedList.empty T n : BoundedList T n := ⟨[], by simpa⟩

@[drunfold, drcomponents]
def join T T' n : NatModule (BoundedList T n × BoundedList T' n) :=
  {
    inputs := .ofList [
      (0, ⟨ T, λ (oldListL, oldListR) newElement (newListL, newListR) =>
        newListL.val = newElement :: oldListL.val ∧ newListR = oldListR ⟩),
      (1, ⟨ T', λ (oldListL, oldListR) newElement (newListL, newListR) =>
        newListR.val = newElement :: oldListR.val ∧ newListL = oldListL⟩),
    ],
    outputs := .ofList [
      (0, ⟨ T × T', λ (oldListL, oldListR) (oldElementL, oldElementR) (newListL, newListR) =>
        oldListL.val = newListL.val.concat oldElementL
        ∧ oldListR.val = newListR.val.concat oldElementR ⟩)
    ],
    init_state := λ s => s = ⟨BoundedList.empty T n, BoundedList.empty T' n⟩,
  }

@[drunfold, drcomponents]
def joinL T T' T'' n : NatModule (BoundedList (T × T') n × BoundedList T'' n) :=
  {
    inputs := .ofList [
      (0, ⟨ T × T', λ (oldListL, oldListR) newElement (newListL, newListR) =>
        newListL.val = newElement :: oldListL.val ∧ newListR = oldListR ⟩),
      (1, ⟨ T'', λ (oldListL, oldListR) newElement (newListL, newListR) =>
        newListR.val = newElement :: oldListR.val ∧ newListL = oldListL⟩)
    ],
    outputs := .ofList [
      (0, ⟨ T × T' × T'', λ (oldListL, oldListR) (oldElementL₁, oldElementL₂, oldElementR) (newListL, newListR) =>
        oldListL.val = newListL.val.concat (oldElementL₁, oldElementL₂)
        ∧ oldListR.val = newListR.val.concat oldElementR⟩)
    ],
    init_state := λ s => s = ⟨
      BoundedList.empty (T × T') n,
      BoundedList.empty T'' n
    ⟩,
  }

end FixedSize

end Graphiti.NatModule

namespace Graphiti.StringModule

@[drunfold, drcomponents] def empty := NatModule.empty |>.stringify

@[drunfold, drcomponents] def bag T := NatModule.bag T |>.stringify

@[drunfold, drcomponents] def merge T n := NatModule.merge T n |>.stringify

@[drunfold, drcomponents] def merge' T n := NatModule.merge' T n |>.stringify

@[drunfold, drcomponents] def fork T n := NatModule.fork T n |>.stringify

@[drunfold, drcomponents] def cntrl_merge T := NatModule.cntrl_merge T |>.stringify

@[drunfold, drcomponents] def queue T := NatModule.queue T |>.stringify

@[drunfold, drcomponents] def fork2 T := NatModule.fork2 T|>.stringify

@[drunfold, drcomponents] def join T T' := NatModule.join T T' |>.stringify

@[drunfold, drcomponents] def split T T' := NatModule.split T T' |>.stringify

@[drunfold, drcomponents] def sink T n := NatModule.sink T n |>.stringify

/-- A sink whose only port is `in1` has a single input. -/
theorem sink_eq_one_of_keys {T n} (h : [⟨.top, "in1"⟩] = (sink T n).inputs.keys) : n = 1 := by
  have hk (k : InternalPort String) : k = ⟨.top, "in1"⟩ ↔ ∃ i < n, ⟨.top, NatModule.stringify_input i⟩ = k := by
    rw [← List.mem_singleton, h, Std.ExtTreeMap.mem_keys]
    simp [sink, NatModule.sink, NatModule.stringify, Module.mapIdent, Std.ExtTreeMap.mem_mapKey, InternalPort.map]
  obtain _ | _ | n := n
  · simpa using hk ⟨.top, "in1"⟩
  · rfl
  · simpa [NatModule.stringify_input] using (hk ⟨.top, "in2"⟩).mpr ⟨1, by omega, rfl⟩

@[drunfold, drcomponents] def branch T := NatModule.branch T |>.stringify
  -- |>.mapIdent (λ | 0 => "val" | _ => "cond") (λ | 0 => "true" | _ => "false")

@[drunfold, drcomponents] def mux T := NatModule.mux T
  |>.stringify

@[drunfold, drcomponents] def tagger TagT [DecidableEq TagT] T := NatModule.tagger TagT T
  |>.stringify

@[drunfold, drcomponents] def aligner TagT [DecidableEq TagT] T := NatModule.aligner TagT T
  |>.stringify

@[drunfold, drcomponents] def unary_op {α R} (f : α → R) := NatModule.unary_op f
  |>.stringify

@[drunfold, drcomponents] def binary_op {α β R} (f : α → β → R) := NatModule.binary_op f
  |>.stringify

@[drunfold, drcomponents] def init T default := NatModule.init T default |>.stringify

@[drunfold, drcomponents] def constant {T} (t : T) := NatModule.constant t |>.stringify

@[drunfold, drcomponents] def sync {T S} := @NatModule.sync T S |>.stringify

@[drunfold, drcomponents] def sync1 {T S} := @NatModule.sync1 T S |>.stringify

@[drunfold, drcomponents] def dsync {T S} f := @NatModule.dsync T S f |>.stringify

@[drunfold, drcomponents] def dsyncU {T} := @NatModule.dsyncU T |>.stringify

@[drunfold, drcomponents] def dsync1 {T S} f := @NatModule.dsync1 T S f |>.stringify

@[drunfold, drcomponents] def dsync1U {T} := @NatModule.dsync1U T |>.stringify

@[drunfold, drcomponents] def pure {S T} f := @NatModule.pure S T f |>.stringify

@[drunfold, drcomponents] def operator1 T₁ T [Inhabited T] s := NatModule.operator1 T₁ T s |>.stringify

@[drunfold, drcomponents] def operator2 T₁ T₂ T [Inhabited T] s := NatModule.operator2 T₁ T₂ T s |>.stringify

@[drunfold, drcomponents] def operator3 T₁ T₂ T₃ T [Inhabited T] s := NatModule.operator3 T₁ T₂ T₃ T s |>.stringify

@[drunfold, drcomponents] def cast S T [Inhabited T] := NatModule.cast S T |>.stringify

@[drunfold, drcomponents] def load S T := NatModule.load S T |>.stringify

@[drunfold, drcomponents] def tagger_untagger_val TagT [Key TagT] T T' :=
  NatModule.tagger_untagger_val TagT T T' |>.stringify

@[drunfold, drcomponents] def tagger_untagger_val_ghost TagT [Key TagT] T :=
  NatModule.tagger_untagger_val_ghost TagT T |>.stringify

-- -- Associate the above modules with a String name to be used in the matcher of each rewrite
-- -- Essentially, those constitute our primitives
-- def ε (Tag : Type) [DecidableEq Tag] (T : Type) [Inhabited T] : Env :=
--   .ofList [ ("Join", ⟨_, StringModule.join T T⟩)
--   , ("TaggedJoin", ⟨_, StringModule.join Tag T⟩)

--   , ("Split", ⟨_, StringModule.split T T⟩)
--   , ("TaggedSplit", ⟨_, StringModule.split Tag T⟩)

--   , ("Merge", ⟨_, StringModule.merge T 2⟩)
--   , ("TaggedMerge", ⟨_, StringModule.merge (Tag × T) 2⟩)

--   , ("Sink", ⟨_, StringModule.sink T 1⟩)
--   , ("TaggedSink", ⟨_, StringModule.sink Tag 1⟩)

--   -- , ("Fork", ⟨_, StringModule.fork T 2⟩)
--   -- , ("Fork3", ⟨_, StringModule.fork T 3⟩)
--   -- , ("Fork4", ⟨_, StringModule.fork T 4⟩)
--   -- , ("Fork5", ⟨_, StringModule.fork T 5⟩)
--   -- , ("Fork6", ⟨_, StringModule.fork T 6⟩)
--   -- , ("TagggedFork", ⟨_, StringModule.fork (Tag × T) 2⟩)

--   , ("CntrlMerge", ⟨_, StringModule.cntrl_merge T⟩)
--   , ("TagggedCntrlMerge", ⟨_, StringModule.cntrl_merge (Tag × T)⟩)

--   , ("Branch", ⟨_, StringModule.branch T⟩)
--   , ("BranchC", ⟨_, StringModule.branch Unit⟩)
--   , ("TaggedBranch", ⟨_, StringModule.branch (Tag × T)⟩)

--   , ("Mux", ⟨_, StringModule.mux T⟩)
--   , ("MuxC", ⟨_, StringModule.mux Unit⟩)
--   , ("TagggedMux", ⟨_, StringModule.mux (Tag × T)⟩)

--   , ("Buffer", ⟨_, StringModule.queue T⟩)
--   , ("BufferC", ⟨_, StringModule.queue Unit⟩)
--   , ("BufferB", ⟨_, StringModule.queue Bool⟩)
--   , ("TagggedBuffer", ⟨_, StringModule.queue (Tag × T)⟩)

--   , ("Bag", ⟨_, StringModule.bag (Tag × T)⟩)

--   , ("Aligner", ⟨_, StringModule.aligner Tag T⟩)
--   , ("TaggerCntrlAligner", ⟨_, StringModule.tagger_untagger_val Tag T T⟩)

--   -- , ("ConstantA", ⟨_, StringModule.constant (@constant_a T)⟩)
--   -- , ("ConstantB", ⟨_, StringModule.constant (@constant_b T)⟩)
--   -- , ("ConstantC", ⟨_, StringModule.constant (@constant_c T)⟩)
--   -- , ("ConstantD", ⟨_, StringModule.constant (@constant_d T)⟩)
--   -- , ("ConstantE", ⟨_, StringModule.constant (@constant_e T)⟩)
--   -- , ("ConstantF", ⟨_, StringModule.constant (@constant_f T)⟩)
--   -- , ("ConstantG", ⟨_, StringModule.constant (@constant_g T)⟩)

--   -- , ("Add", ⟨_, StringModule.binary_op (@polymorphic_add T _)⟩)
--   -- , ("Mul", ⟨_, StringModule.binary_op (@polymorphic_mult T _)⟩)
--   -- , ("Div", ⟨_, StringModule.binary_op (@polymorphic_div T _)⟩)
--   -- , ("Shl", ⟨_, StringModule.binary_op (@polymorphic_shift_left T _)⟩)
--   -- , ("Sub", ⟨_, StringModule.binary_op (@polymorphic_sub T _)⟩)
--   ]

@[drunfold, drcomponents] def muxC T := NatModule.muxC T |>.stringify

@[drunfold, drcomponents] def joinC T T' T'' := NatModule.joinC T T' T'' |>.stringify

def ε_global' (s : String) (args : List FuncExpr) : Option (Σ (T : Type), StringModule T) :=
  match s, args with
  | "merge", [.typ t] => .some ⟨ _, merge t.denote 2 ⟩
  | "cntrl_merge", [.typ t] => .some ⟨ _, cntrl_merge t.denote ⟩
  | "fork2", [.typ t] => .some ⟨ _, fork2 t.denote ⟩
  | "queue", [.typ t] => .some ⟨ _, queue t.denote ⟩
  | "init", [.typ b, .val v] =>
    if h: v.type = b
    then .some ⟨ _, init b.denote (h ▸ v.denote) ⟩
    else .none
  | "join", [.typ t1, .typ t2] => .some ⟨ _, join t1.denote t2.denote ⟩
  | "split", [.typ t1, .typ t2] => .some ⟨ _, split t1.denote t2.denote ⟩
  | "branch", [.typ t] => .some ⟨ _, branch t.denote ⟩
  | "mux", [.typ t] => .some ⟨ _, mux t.denote ⟩
  | "muxC", [.typ t] => .some ⟨ _, muxC t.denote ⟩
  | "joinC", [.typ t1, .typ t2, .typ t3] => .some ⟨ _, joinC t1.denote t2.denote t3.denote ⟩
  | "bag", [.typ t] => .some ⟨ _, bag t.denote ⟩
  | "tagger_untagger_val", [.typ t1, .typ t2] => .some ⟨ _, tagger_untagger_val Nat t1.denote t2.denote ⟩
  | "aligner", [.typ t] => .some ⟨ _, aligner Nat t.denote ⟩
  | "sink", [.typ t] => .some ⟨ _, sink t.denote 1 ⟩
  -- | "pure", [f] => .some ⟨ _, pure f ⟩
  | _, _ => .none

namespace FixedSize

@[drunfold, drcomponents] def join T T' n := NatModule.FixedSize.join T T' n |>.stringify

@[drunfold, drcomponents] def joinL T T' T'' n := NatModule.FixedSize.joinL T T' T'' n |>.stringify

end FixedSize
end Graphiti.StringModule

namespace Graphiti.Env

def well_formed'' (s : String) (m : TModule1 String) : Prop :=
  match s with
  | "branch" => ∃ T, m = ⟨_, StringModule.branch T⟩
  | "cntrl_merge" => ∃ T, m = ⟨_, StringModule.cntrl_merge T⟩
  | "constant" => ∃ (T : Sigma id), m = ⟨_, StringModule.constant T.2⟩
  | "constantNat" => ∃ (T : Sigma id), m = ⟨_, StringModule.constant T.2⟩
  | "constantBool" => ∃ (T : Sigma id), m = ⟨_, StringModule.constant T.2⟩
  | "fork" => ∃ (T : Type _ × Nat), m = ⟨_, StringModule.fork T.1 T.2⟩
  | "fork2" => ∃ T, m = ⟨_, StringModule.fork2 T⟩
  | "fork3" => ∃ T, m = ⟨_, StringModule.fork T 3⟩
  | "fork4" => ∃ T, m = ⟨_, StringModule.fork T 4⟩
  | "fork5" => ∃ T, m = ⟨_, StringModule.fork T 5⟩
  | "fork6" => ∃ T, m = ⟨_, StringModule.fork T 6⟩
  | "fork7" => ∃ T, m = ⟨_, StringModule.fork T 7⟩
  | "fork8" => ∃ T, m = ⟨_, StringModule.fork T 8⟩
  | "fork9" => ∃ T, m = ⟨_, StringModule.fork T 9⟩
  | "fork10" => ∃ T, m = ⟨_, StringModule.fork T 10⟩
  | "init" => ∃ (T : Sigma id), m = ⟨_, StringModule.init T.1 T.2⟩
  | "initBool" => m = ⟨_, StringModule.init Bool false⟩
  | "join" => ∃ (T : Type _ × Type _), m = ⟨_, StringModule.join T.1 T.2⟩
  | "load" => ∃ (T : Type _ × Type _), m = ⟨_, StringModule.load T.1 T.2⟩
  | "merge" => ∃ (T : Type _ × Nat), m = ⟨_, StringModule.merge T.1 T.2⟩
  | "merge2" => ∃ T, m = ⟨_, StringModule.merge T 2⟩
  | "mux" => ∃ T, m = ⟨_, StringModule.mux T⟩
  | "operator1" => ∃ (T : Type _ × (Sigma (λ x => Inhabited x)) × String), m = ⟨_, @StringModule.operator1 T.1 T.2.1.1 T.2.1.2 T.2.2⟩
  | "cond_operator1" => ∃ (T : Type _ × (Sigma (λ x => Inhabited x)) × String), m = ⟨_, @StringModule.operator1 T.1 T.2.1.1 T.2.1.2 T.2.2⟩
  | "operator2" => ∃ (T : Type _ × Type _ × (Sigma (λ x => Inhabited x)) × String), m = ⟨_, @StringModule.operator2 T.1 T.2.1 T.2.2.1.1 T.2.2.1.2 T.2.2.2⟩
  | "cond_operator2" => ∃ (T : Type _ × Type _ × (Sigma (λ x => Inhabited x)) × String), m = ⟨_, @StringModule.operator2 T.1 T.2.1 T.2.2.1.1 T.2.2.1.2 T.2.2.2⟩
  | "operator3" => ∃ (T : Type _ × Type _ × Type _ × (Sigma (λ x => Inhabited x)) × String), m = ⟨_, @StringModule.operator3 T.1 T.2.1 T.2.2.1 T.2.2.2.1.1 T.2.2.2.1.2 T.2.2.2.2⟩
  | "pure" => ∃ (T : Σ R, Σ S, R → S), m = ⟨_, StringModule.pure T.2.2⟩
  | "queue" => ∃ T, m = ⟨_, StringModule.queue T⟩
  | "sink" => ∃ (T : Type _ × Nat), m = ⟨_, StringModule.sink T.1 T.2⟩
  | "split" => ∃ (T : Type _ × Type _), m = ⟨_, StringModule.split T.1 T.2⟩
  | "tagger_untagger_val" => ∃ (T : Sigma (λ x => Key x) × Type _ × Type _), m = ⟨_, @StringModule.tagger_untagger_val T.1.1 T.1.2 T.2.1 T.2.2⟩
  | "tag_untagger_val" => ∃ (T : Sigma (λ x => Key x) × Type _ × Type _), m = ⟨_, @StringModule.tagger_untagger_val T.1.1 T.1.2 T.2.1 T.2.2⟩
  | "tagger_untagger_val_ghost" => ∃ (T : Sigma (λ x => Key x) × Type _), m = ⟨_, @StringModule.tagger_untagger_val_ghost T.1.1 T.1.2 T.2⟩
  | _ => True

def well_formed' {α} (ε : Env String (String × α)) (s : String × α) : Prop :=
  match s.1 with
  | "branch" => ∃ T, ε s = some ⟨_, StringModule.branch T⟩
  | "cntrl_merge" => ∃ T, ε s = some ⟨_, StringModule.cntrl_merge T⟩
  | "constant" => ∃ (T : Sigma id), ε s = some ⟨_, StringModule.constant T.2⟩
  | "constantNat" => ∃ (T : Sigma id), ε s = some ⟨_, StringModule.constant T.2⟩
  | "constantBool" => ∃ (T : Sigma id), ε s = some ⟨_, StringModule.constant T.2⟩
  | "fork" => ∃ (T : Type _ × Nat), ε s = some ⟨_, StringModule.fork T.1 T.2⟩
  | "fork2" => ∃ T, ε s = some ⟨_, StringModule.fork2 T⟩
  | "fork3" => ∃ T, ε s = some ⟨_, StringModule.fork T 3⟩
  | "fork4" => ∃ T, ε s = some ⟨_, StringModule.fork T 4⟩
  | "fork5" => ∃ T, ε s = some ⟨_, StringModule.fork T 5⟩
  | "fork6" => ∃ T, ε s = some ⟨_, StringModule.fork T 6⟩
  | "fork7" => ∃ T, ε s = some ⟨_, StringModule.fork T 7⟩
  | "fork8" => ∃ T, ε s = some ⟨_, StringModule.fork T 8⟩
  | "fork9" => ∃ T, ε s = some ⟨_, StringModule.fork T 9⟩
  | "fork10" => ∃ T, ε s = some ⟨_, StringModule.fork T 10⟩
  | "init" => ∃ (T : Sigma id), ε s = some ⟨_, StringModule.init T.1 T.2⟩
  | "initBool" => ε s = some ⟨_, StringModule.init Bool false⟩
  | "join" => ∃ (T : Type _ × Type _), ε s = some ⟨_, StringModule.join T.1 T.2⟩
  | "load" => ∃ (T : Type _ × Type _), ε s = some ⟨_, StringModule.load T.1 T.2⟩
  | "merge" => ∃ (T : Type _ × Nat), ε s = some ⟨_, StringModule.merge T.1 T.2⟩
  | "merge2" => ∃ T, ε s = some ⟨_, StringModule.merge T 2⟩
  | "mux" => ∃ T, ε s = some ⟨_, StringModule.mux T⟩
  | "operator1" => ∃ (T : Type _ × (Sigma (λ x => Inhabited x)) × String), ε s = some ⟨_, @StringModule.operator1 T.1 T.2.1.1 T.2.1.2 T.2.2⟩
  | "cond_operator1" => ∃ (T : Type _ × (Sigma (λ x => Inhabited x)) × String), ε s = some ⟨_, @StringModule.operator1 T.1 T.2.1.1 T.2.1.2 T.2.2⟩
  | "operator2" => ∃ (T : Type _ × Type _ × (Sigma (λ x => Inhabited x)) × String), ε s = some ⟨_, @StringModule.operator2 T.1 T.2.1 T.2.2.1.1 T.2.2.1.2 T.2.2.2⟩
  | "cond_operator2" => ∃ (T : Type _ × Type _ × (Sigma (λ x => Inhabited x)) × String), ε s = some ⟨_, @StringModule.operator2 T.1 T.2.1 T.2.2.1.1 T.2.2.1.2 T.2.2.2⟩
  | "operator3" => ∃ (T : Type _ × Type _ × Type _ × (Sigma (λ x => Inhabited x)) × String), ε s = some ⟨_, @StringModule.operator3 T.1 T.2.1 T.2.2.1 T.2.2.2.1.1 T.2.2.2.1.2 T.2.2.2.2⟩
  | "pure" => ∃ (T : Σ R, Σ S, R → S), ε s = some ⟨_, StringModule.pure T.2.2⟩
  | "queue" => ∃ T, ε s = some ⟨_, StringModule.queue T⟩
  | "sink" => ∃ (T : Type _ × Nat), ε s = some ⟨_, StringModule.sink T.1 T.2⟩
  | "split" => ∃ (T : Type _ × Type _), ε s = some ⟨_, StringModule.split T.1 T.2⟩
  | "tagger_untagger_val" => ∃ (T : Sigma (λ x => Key x) × Type _ × Type _), ε s = some ⟨_, @StringModule.tagger_untagger_val T.1.1 T.1.2 T.2.1 T.2.2⟩
  | "tag_untagger_val" => ∃ (T : Sigma (λ x => Key x) × Type _ × Type _), ε s = some ⟨_, @StringModule.tagger_untagger_val T.1.1 T.1.2 T.2.1 T.2.2⟩
  | "tagger_untagger_val_ghost" => ∃ (T : Sigma (λ x => Key x) × Type _), ε s = some ⟨_, @StringModule.tagger_untagger_val_ghost T.1.1 T.1.2 T.2⟩
  | _ => True

def well_formed {α} (ε : Env String (String × α)) : Prop :=
  ∀ s, (ε s).isSome → well_formed' ε s

def well_formed_alt {α} (ε : Env String (String × α)) : Prop :=
  ∀ s y, ε s = some y → well_formed'' s.1 y

theorem well_formed'_eq {α} {ε : Env String (String × α)} {s m} (h : ε s = some m) :
    well_formed' ε s = well_formed'' s.1 m := by
  unfold well_formed' well_formed''
  simp only [h, Option.some.injEq]

theorem well_formed_alt_correct {α} {ε : Env String (String × α)} :
  well_formed ε ↔ well_formed_alt ε := by
  dsimp [well_formed, well_formed_alt]
  constructor
  · intro hwf s y hsome
    simpa [well_formed'_eq hsome, hsome] using hwf s
  · intro hwf s hsome
    obtain ⟨y, h⟩ := Option.isSome_iff_exists.mp hsome
    simpa [well_formed'_eq h] using hwf _ _ h

end Graphiti.Env

namespace Graphiti

def ExprLow.well_formed_wrt {α} (ε : Env String (String × α)) : ExprLow String (String × α) → Prop
| product e1 e2 =>
  e1.well_formed_wrt ε ∧ e2.well_formed_wrt ε
| connect c e => e.well_formed_wrt ε
| base inst t => ε.well_formed' t

theorem ExprLow.well_formed_wrt_from_well_typed {α} {e : ExprLow String (String × α)} {ε : Env String (String × α)} :
  e.well_formed ε →
  ε.well_formed →
  e.well_formed_wrt ε := by
  induction e <;> (dsimp [well_formed, Env.well_formed, well_formed_wrt] at *; grind)

end Graphiti
