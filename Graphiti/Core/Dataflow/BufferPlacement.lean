/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Lean

/-!
# Buffer placement

Decides where a circuit of transparent components needs buffers.  This only looks at how tokens flow through the circuit, so
it does not depend on the hardware language that is printed.

1. `Flow.cutLoops` puts an opaque buffer on every cycle.
2. `Flow.balance` puts transparent buffers on the short side of paths that split and join again.
-/

public section

namespace Graphiti

/-- A FIFO with space for `slots` tokens.  A token can pass a transparent buffer in the cycle in which it arrives. -/
structure Buffer where
  slots : Nat
  transparent : Bool
deriving Repr, DecidableEq, Inhabited

/-- What the vertex at the end of an edge does with the token. -/
inductive Sync where
/-- It waits for a token on all of its edges. -/
| all
/-- Same, but this token comes either from outside of a loop or from the previous iteration, like the data of a mux. -/
| select
/-- It takes a token from any of its edges, so none of them has to wait for the others. -/
| any
/-- It already produced a first token, so this edge can only close a loop. -/
| init
deriving Repr, DecidableEq, Inhabited

structure FlowEdge where
  src : Nat
  dst : Nat
  sync : Sync := .all
  /-- The token carries a tag. -/
  tagged : Bool := false
deriving Repr, Inhabited

/--
How tokens flow through a circuit.  A vertex is a part of a component: ports only belong to the same vertex when tokens
travel between them, so the address and the data side of a load are two vertices.
-/
structure Flow where
  /-- Number of cycles that a token spends in each vertex. -/
  latency : Array Nat
  edges : Array FlowEdge
  /-- The vertices of each tagger that hand out a tag and that take it back. -/
  taggers : List (Nat × Nat) := []
  /-- Number of tags of each tagger. -/
  tags : Nat := 0
deriving Repr, Inhabited

namespace Flow

/-- The successors of each vertex along the edges that satisfy `keep`. -/
def successors (f : Flow) (keep : Nat → Bool) : Array (List Nat) :=
  f.edges.zipIdx.foldl (fun succ (e, i) => if keep i then succ.modify e.src (e.dst :: ·) else succ)
    (.replicate f.latency.size [])

/-- The vertices that can be reached from `start`, including itself. -/
def reachable (succ : Array (List Nat)) (start : Nat) : Array Bool := Id.run do
  let mut seen := Array.replicate succ.size false
  let mut todo := [start]
  repeat
    let v :: rest := todo | break
    todo := rest
    unless seen[v]! do
      seen := seen.set! v true
      todo := succ[v]! ++ todo
  return seen

/--
The opaque buffers, for each edge.  A loop is cut where it is entered: at a component that receives a token from outside of the
loop and one from the previous iteration.  Removing these edges uncovers the loops that are nested inside.

All the tags can be in a tagged loop at the same time, and tokens leave it in any order.  Its buffer therefore has space for
all of them, so that the body can always drain.  It is behind the merge, which also separates the two sides of the tagger.
-/
def cutLoops (f : Flow) : Array (Option Buffer) := Id.run do
  let mut buffers := Array.replicate f.edges.size none
  let edges := f.edges.toList.zipIdx
  repeat
    -- A tagged region behaves like an edge that cannot be cut, because results leave in the order of the inputs.
    let succ := f.taggers.foldl (fun succ (tag, untag) => succ.modify tag (untag :: ·)) <|
      f.successors (buffers[·]!.isNone)
    let reach := (Array.range f.latency.size).map (reachable succ)
    let cyclic := fun (e, i) => buffers[i]!.isNone && reach[e.dst]![e.src]!
    let entry := fun (e, i) => cyclic (e, i) && match e.sync with
      | .init => true
      | .all => false
      | .select | .any => edges.any fun (e', i') => e'.dst == e.dst && e'.sync == e.sync && !cyclic (e', i')
    let cut ← match edges.filter entry, edges.find? cyclic with
      | [], none => break
      | [], some e => pure [e]
      | es, _ => pure <| es.flatMap fun (e, i) =>
        if e.sync == .any && e.tagged then edges.filter (·.1.src == e.dst) else [(e, i)]
    for (e, i) in cut do
      buffers := buffers.set! i <| some ⟨if e.tagged then max f.tags 2 else 2, false⟩
  return buffers

/--
The cycle in which the first token arrives at each vertex, when edges with a buffer are ignored.  A tagged region counts as one
cycle per tag, so that paths around it have space for a token of each tag.
-/
def arrival (f : Flow) (buffers : Array (Option Buffer)) : Array Nat := Id.run do
  let constraints := (f.edges.toList.zipIdx.filter (buffers[·.2]!.isNone)).map
      (fun (e, _) => (e.src, e.dst, f.latency[e.src]!))
    ++ f.taggers.map fun (tag, untag) => (tag, untag, f.tags)
  let mut time := Array.replicate f.latency.size 0
  for _ in f.latency do
    let next := constraints.foldl (fun t (src, dst, delay) => t.modify dst (max (t[src]! + delay))) time
    if next == time then break
    time := next
  return time

/-- The vertices between the two sides of a tagger, where there is at most one token for each tag on every edge. -/
def tagged (f : Flow) : Array Bool :=
  let succ := f.taggers.foldl (fun succ (_, untag) => succ.map (·.filter (· != untag))) <| f.successors fun _ => true
  f.taggers.foldl (fun inside (tag, _) => inside.zipWith (· || ·) (reachable succ tag)) (.replicate f.latency.size false)

/--
Adds the transparent buffers.  A token that arrives `s` cycles before the token it is waiting for needs `s + 1` slots, so
that a new token can arrive in every cycle.
-/
def balance (f : Flow) (buffers : Array (Option Buffer)) : Array (Option Buffer) :=
  let time := f.arrival buffers
  let inside := f.tagged
  f.edges.zipWith (bs := buffers) fun e buffer =>
    let slack := time[e.dst]! - (time[e.src]! + f.latency[e.src]!)
    if buffer.isSome || slack == 0 || e.sync == .any then buffer
    else some ⟨if inside[e.src]! then min (slack + 1) f.tags else slack + 1, true⟩

/-- The buffer on each edge, if there is one. -/
def placeBuffers (f : Flow) : Array (Option Buffer) := f.balance f.cutLoops

end Flow
end Graphiti
