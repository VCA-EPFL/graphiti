/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Rules
import Graphiti.Projects.AtomicActions.Lowering.Subst

/-!
# Netlists inside a netlist

An `Instance` puts a copy of a netlist in a bigger one, as in Verilog: it says which nets
the ports of the copy are connected to.  `assemble` computes the netlist of some gates and
some instances.

`Instance.fits` checks that a netlist contains the copy.  Then every execution of the
bigger netlist is one of the copy (`PartOf.valid`), so what is proved about the copy
alone still holds: `Instance.inside`.
-/

namespace Graphiti.AtomicActions.Lowering

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

/-! ## A part of a netlist -/

/-- The first net that a cell drives.  Two equal cells have the same, and it is quick to
compare. -/
def firstOut (s : CellSpec) : Nat :=
  let first := fun l : List Bit => match l with
    | .net n :: _ => n
    | _ => 0
  match s with
  | .unary _ _ _ _ _ y | .binary _ _ _ _ _ _ _ _ y | .mux _ _ _ _ y => first y
  | .dff _ _ _ _ q | .dffe _ _ _ _ _ _ q => first q
  | _ => 0

/-- `rtl` contains the netlist `m`, on the nets `σ`, with the initial values in the same
order.  Each port in `wires` is connected to the given bits. -/
def PartOf (m rtl : YosysModule) (σ : Nat → Bit) (wires : List (String × List Bit)) : Bool :=
  m.cells.all (fun c => rtl.cells.any fun d =>
    Nat.beq (firstOut d.spec) (firstOut (c.spec.subst σ)) && decide (d.spec = c.spec.subst σ)) &&
  decide ((m.inits.map fun p => (σ p.1, p.2)).Sublist (rtl.inits.map fun p => (.net p.1, p.2))) &&
  wires.all fun p => decide (substBits σ (m.portBits p.1) = p.2)

section

variable {m rtl : YosysModule} {σ : Nat → Bit} {wires : List (String × List Bit)} {env : NetEnv}

theorem PartOf.valid (h : PartOf m rtl σ wires) (hv : rtl.valid env) : m.valid (env.via σ) := by
  simp only [PartOf, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  refine ⟨fun p hp => ?_, fun c hc => ?_⟩
  · have := h.1.2.subset (List.mem_map_of_mem hp)
    simp only [List.mem_map, Prod.mk.injEq] at this
    obtain ⟨⟨n, b⟩, hn, hσ, rfl⟩ := this
    simpa [NetEnv.via, ← hσ] using hv.1 _ hn
  · obtain ⟨⟨n, c'⟩, hc', -, rfl⟩ := h.1.1 c hc
    exact cellValid_subst.mp (hv.2 _ hc')

theorem PartOf.wire (h : PartOf m rtl σ wires) {p} (hp : p ∈ wires) {t w} :
    evalBitsW env t w p.2 = evalBitsW (env.via σ) t w (m.portBits p.1) := by
  simp only [PartOf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rw [← h.2 p hp, evalBitsW_subst]

end

/-! ## Gates in dependency order -/

/-- The nets that a cell drives in the same cycle, and those that it needs for it. -/
def nowNets (c : Cell) : List Bit × List Bit :=
  let ds := now (fun _ _ _ => 0) c.spec
  (ds.flatMap (·.out), ds.flatMap (·.reads))

/-- Put gates after the gates that they read. -/
def settle : Nat → List Cell → List Cell
  | 0, l => l
  | n + 1, l =>
    match l.find? fun c => l.all fun d => bitsDisjoint (nowNets d).1 (nowNets c).2 with
    | some c => c :: settle n (l.erase c)
    | none => l

/-! ## Instances -/

/-- A copy of the netlist `part`.  The nets that are not on a port are numbered from
`base` on. -/
structure Instance where
  name : String
  part : YosysModule
  base : Nat
  /-- What each port is connected to. -/
  wires : List (String × List Bit)

namespace Instance

variable (u : Instance)

/-- The last net of the ports.  Above it, `net` does not search. -/
def lastPort : Nat :=
  u.part.ports.foldl (fun m p => p.bits.foldl (fun m b => match b with
    | .net n => max m n
    | _ => m) m) 0

/-- What the nets of the copy become. -/
def net (n : Nat) : Bit :=
  if u.lastPort < n then .net (u.base + n) else
    ((u.wires.flatMap fun p => (u.part.portBits p.1).zip p.2).lookup (.net n)).getD
      (.net (if n < 2 then n else u.base + n))

/-- `rtl` contains the copy, and no port is left open. -/
def fits (rtl : YosysModule) : Bool :=
  PartOf u.part rtl u.net u.wires && u.part.ports.all fun p => (u.wires.lookup p.name).isSome

/-- The value of the ports in a cycle. -/
def view {V : Type} (i : Pinout V) (env : NetEnv) (t : Nat) : V :=
  i.read fun n w => evalBitsW env t w ((u.wires.lookup n).getD [])

variable {u}

theorem view_eq {V : Type} {i : Pinout V} {rtl} (h : u.fits rtl) {env t} :
    u.view i env t = i.view u.part (env.via u.net) t := by
  simp only [fits, Bool.and_eq_true, List.all_eq_true] at h
  unfold view Pinout.view
  congr 1
  funext n w
  cases hn : u.wires.lookup n with
  | some b =>
    obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.mp hn
    exact PartOf.wire (p := (n, b)) h.1 (by simp [hl])
  | none =>
    have : u.part.portBits n = [] := by
      have : u.part.ports.find? (·.name == n) = none := by
        refine List.find?_eq_none.mpr fun p hp hpn => ?_
        have := h.2 p hp
        rw [beq_iff_eq.mp hpn, hn] at this
        simp at this
      simp [this]
    rw [YosysModule.portSig, this]
    rfl

theorem valid {rtl} (h : u.fits rtl) {env} (hv : rtl.valid env) : u.part.valid (env.via u.net) := by
  simp only [fits, Bool.and_eq_true] at h
  exact PartOf.valid h.1 hv

/-- A copy follows its spec.  What is known about the whole netlist can be used for it. -/
theorem inside_of {V S : Type} {i : Pinout V} {m : StringModule S} {cm rtl} (h : u.fits rtl)
    (hm : m.internals = []) (fit : i.Fits m)
    (sound : ∀ env, rtl.valid env →
      ∃ Inv, Tracks m cm (fun t => i.handshakes (i.view u.part (env.via u.net) t)) Inv) :
    Inside rtl m cm i.refs fun env t => i.handshakes (u.view i env t) where
  internals := hm
  owns r hr := by simpa [fit.owns] using hr
  nodup := fit.nodup
  calls env t := i.handshakes_refs _
  cycles env hv := by
    simp only [view_eq h]
    exact sound env hv

/-- **What is proved about a netlist holds for its copies.** -/
theorem inside {V S : Type} {i : Pinout V} {m : StringModule S} {cm rtl} (h : u.fits rtl)
    (hm : m.internals = []) (fit : i.Fits m)
    (sound : ∀ env, u.part.valid env →
      ∃ Inv, Tracks m cm (fun t => i.handshakes (i.view u.part env t)) Inv) :
    Inside rtl m cm i.refs fun env t => i.handshakes (u.view i env t) :=
  inside_of h hm fit fun _ hv => sound _ (valid h hv)

end Instance

/-- The netlist made of `glue`, which has the ports and some gates, and of the
instances `us`. -/
def assemble (glue : YosysModule) (us : List Instance) : YosysModule :=
  let l := glue.cells ++ us.flatMap fun u =>
    u.part.cells.map fun c => ⟨u.name ++ "." ++ c.name, c.spec.subst u.net⟩
  { glue with
    cells := settle l.length l
    inits := glue.inits ++ us.flatMap fun u => u.part.inits.filterMap fun p =>
      match u.net p.1 with
      | .net n => some (n, p.2)
      | _ => none
    netnames := glue.netnames ++ us.flatMap fun u =>
      u.part.netnames.map fun p => (u.name ++ "." ++ p.1, substBits u.net p.2) }

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.Instance.inside
