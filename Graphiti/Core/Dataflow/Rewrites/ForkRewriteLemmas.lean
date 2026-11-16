/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Graph.ModuleReduction

@[expose] public section

/-!
# Lemmas shared by the `ForkNRewrite` proofs

Each `ForkNRewrite` replaces an `N`-way fork by a `fork2` whose second output feeds an `(N-1)`-way fork.  The `N`-way
fork `NatModule.fork T N` keeps one queue per output; `push_n` appends an input to all queues and `cons_n k` describes
the removal of the head of queue `k`.
-/

namespace Graphiti.ForkRewrite

open NatModule

/-- After the first `m` steps of `push_n n l t`, the first `m` queues of `l` have been extended by `t`. -/
theorem push_n_aux {T} {n : Nat} {l : List (List T)} {t : T} (h : l.length = n) (m : Nat) (hm : m ≤ n) :
    (List.range m).foldlM (fun (r : List (List T)) i => l[i]? >>= fun l' => (r.set i (l'.concat t) : Option _))
      (List.replicate n []) = some ((l.take m).map (·.concat t) ++ List.replicate (n - m) []) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := ⟨n - m - 1, by omega⟩
    rw [show n - (m + 1) = k by omega]
    simp only [List.range_succ, List.foldlM_append, ih (by omega), hk]
    simp [List.getElem?_eq_getElem (show m < l.length by omega), List.replicate_succ, h,
      Nat.min_eq_left (show m ≤ n by omega)]
    rw [List.take_add_one]
    simp [List.getElem?_eq_getElem (show m < l.length by omega)]

/-- Pushing into a fork with the right number of queues appends the element to every queue. -/
theorem push_n_eq {T} {n : Nat} {l : List (List T)} {t : T} (h : l.length = n) :
    push_n n l t = some (l.map (·.concat t)) := by
  have := push_n_aux (t := t) h n (by omega)
  subst h; simp_all [push_n]

/-- `cons_n k l' v = some l` holds when queue `k` of `l` is queue `k` of `l'` with `v` added at its head. -/
theorem some_eq_cons_n_iff {T} {k : Nat} {l l' : List (List T)} {v : T} :
    some l = cons_n k l' v ↔ ∃ x, l'[k]? = some x ∧ l = l'.set k (v :: x) := by
  simp only [cons_n]; cases l'[k]? <;> simp [eq_comm]

end Graphiti.ForkRewrite

/--
`dr_reduce_module`, followed by the computation of the output ports of `fork T n`, which are built from `List.range n`.
-/
macro "fork_reduce_module" : tactic =>
  `(tactic|
     (dr_reduce_module
      dsimp -failIfUnchanged [List.range, List.range.loop, List.map, List.toAssocList, Batteries.AssocList.mapKey,
        Graphiti.InternalPort.map, Graphiti.reduceAssocListfind?]
      simp -failIfUnchanged only [Graphiti.NatModule.stringify_output, Bool.beq_eq_decide_eq,
        Graphiti.InternalPort.mk.injEq, String.reduceEq, and_false, decide_false, decide_true, Option.getD_some]))
