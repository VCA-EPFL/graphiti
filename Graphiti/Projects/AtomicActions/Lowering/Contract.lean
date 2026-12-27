/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Receptive
import Graphiti.Projects.RTLIL.DownliftRV
import Graphiti.Projects.AtomicActions.Traces

/-!
# What it means to lower a module to a netlist

A `Pinout` says which wires form which port: every port of the module is a
ready/valid channel.  `Lowers m cm rtl i` says that the netlist `rtl` implements
the module `m`, used under the matrix `cm`, on this pinout:

- `ports`: the netlist has exactly the wires of the pinout;
- `clocked`: every register is clocked by the clock of the pinout.  The meaning of
  a netlist ignores clock pins, so this has to be asked for.  The same for the write
  ports of memories;
- `runs`: it has an execution for all inputs, so nothing below is vacuous;
- `cycles`: every execution follows `m`.  One clock cycle is any number of
  internal steps of `m`, together with one port event per handshake of the cycle,
  **in every order that `cm` allows**; there is at least one.  And the netlist
  makes progress: what `m` can output is eventually offered, and what `m` can
  accept is eventually accepted.

The handshakes of a cycle happen at once, so a circuit has no order between
ports.  The matrix is the only place where one is written, as for rules.  For a
`Design`, it is `Design.matrix`.

`Sound` is `Lowers` without progress: the netlist never does anything wrong.  This
is the part that composes (`Compose.lean`), and that a spec inherits (`Sound.spec`).

`Sound.refines` turns it into a refinement of whole signals, for every module
that `m` refines, so a proof about the rules carries over to the netlist.
-/

open Batteries (AssocList)

namespace Graphiti.AtomicActions.Lowering

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV
open Module

/-! ## Channels -/

/-- A port as a ready/valid channel.  `V` is the value of all wires in a cycle. -/
structure Chan (V : Type) where
  name : InternalPort String
  T : Type
  valid : V → BitVec 1
  ready : V → BitVec 1
  data : V → T

abbrev Chan.fires {V} (c : Chan V) (v : V) : Prop := c.valid v = 1#1 ∧ c.ready v = 1#1

structure Pinout (V : Type) where
  /-- The wires of the netlist: name, direction, width. -/
  ports : List (String × Direction × Nat)
  /-- The wire that is the clock. -/
  clock : String
  /-- Their values, from the value of each wire. -/
  read : (String → (w : Nat) → BitVec w) → V
  ins : List (Chan V)
  outs : List (Chan V)

namespace Pinout

variable {V S : Type} (i : Pinout V)

/-- The wires of `rtl` at cycle `t`. -/
def view (rtl : YosysModule) (env : NetEnv) (t : Nat) : V :=
  i.read fun name w => rtl.portSig env name w t

/-- The handshakes of one cycle, as events of the module. -/
def handshakes (v : V) : List (Ev String) :=
  (i.outs.filter (·.fires v)).map (fun c => .out c.name ⟨c.T, c.data v⟩) ++
    (i.ins.filter (·.fires v)).map (fun c => .inp c.name ⟨c.T, c.data v⟩)

/-- The channels are the ports of `m`. -/
structure Fits (m : StringModule S) : Prop where
  ins : m.inputs.mapVal (fun _ => Sigma.fst) = (i.ins.map fun c => (c.name, c.T)).toAssocList
  outs : m.outputs.mapVal (fun _ => Sigma.fst) = (i.outs.map fun c => (c.name, c.T)).toAssocList
  ins_nodup : (i.ins.map Chan.name).Nodup
  outs_nodup : (i.outs.map Chan.name).Nodup

end Pinout

/-! ## The contract -/

section

variable {V S : Type} (m : StringModule S)

/-- `m` goes from `s` to `s'`, with internal steps anywhere and the events `tr`. -/
abbrev Does (s : S) (tr : Trace String) (s' : S) : Prop :=
  @star _ _ (state_transition m) ⟨s, m⟩ tr ⟨s', m⟩

/-- `m` can output on `c`, perhaps after internal steps. -/
def CanOutput (c : Chan V) (s : S) : Prop := ∃ x s', Does m s [.output c.name ⟨c.T, x⟩] s'

/-- `m` can accept any value on `c`, perhaps after internal steps. -/
def CanInput (c : Chan V) (s : S) : Prop := ∀ x, ∃ s', Does m s [.input c.name ⟨c.T, x⟩] s'

/-- From now on, whatever is offered on the outputs is taken. -/
def Pinout.Taking (i : Pinout V) (v : Nat → V) : Prop :=
  ∀ t, ∀ c ∈ i.outs, c.ready (v t) = 1#1

/-- From now on, every input is offered. -/
def Pinout.Offering (i : Pinout V) (v : Nat → V) : Prop :=
  ∀ t, ∀ c ∈ i.ins, c.valid (v t) = 1#1

/-- `m`, used under `cm`, can do the port events `H t` in each cycle `t`: in every
order that `cm` allows, and there is one.  `Inv t` holds of the states that `m` may
be in when cycle `t` starts. -/
structure Tracks (cm : CM String) (H : Nat → List (Ev String)) (Inv : Nat → S → Prop) : Prop where
  start : ∃ s, m.init_state s ∧ Inv 0 s
  ordered : ∀ t, ∃ tr : List (Ev String), tr.Perm (H t) ∧ cm.Admissible tr
  cycle : ∀ t s (tr : List (Ev String)), Inv t s → tr.Perm (H t) → cm.Admissible tr →
    ∃ s', Does m s (tr.map Ev.toIO) s' ∧ Inv (t + 1) s'

/-- The wires `v` follow `m`, and make progress. -/
structure Follows (cm : CM String) (i : Pinout V) (v : Nat → V) (Inv : Nat → S → Prop) : Prop
    extends Tracks m cm (fun t => i.handshakes (v t)) Inv where
  outputs : ∀ t s, Inv t s → ∀ c ∈ i.outs, CanOutput m c s → i.Taking (fun k => v (t + k)) →
    ∃ k, c.valid (v (t + k)) = 1#1
  inputs : ∀ t s, Inv t s → ∀ c ∈ i.ins, CanInput m c s → i.Taking (fun k => v (t + k)) →
    i.Offering (fun k => v (t + k)) → ∃ k, c.ready (v (t + k)) = 1#1

/-- Every register of `rtl` updates on the rising edge of the wire `clk`. -/
def ClockedBy (rtl : YosysModule) (clk : String) : Bool :=
  rtl.cells.all fun c => match c.spec with
    | .ff .. | .unknown _ => false
    | .mem _ _ _ _ _ wps _ =>
      wps.all (·.clkEnable) && c.spec.clockDomains.all (· == (rtl.portBits clk, true))
    | s => s.clockDomains.all (· == (rtl.portBits clk, true))

/-- The netlist `rtl` is a circuit with the wires of the pinout `i`. -/
structure Usable (rtl : YosysModule) (i : Pinout V) : Prop where
  ports : rtl.ports.map (fun p => (p.name, p.direction, p.bits.length)) = i.ports
  clocked : ClockedBy rtl i.clock = true
  runs : Receptive rtl

/-- The netlist `rtl` does only what the module `m` can do. -/
structure Sound (cm : CM String) (rtl : YosysModule) (i : Pinout V) : Prop extends Usable rtl i where
  cycles : ∀ env, rtl.valid env → ∃ Inv, Tracks m cm (fun t => i.handshakes (i.view rtl env t)) Inv

/-- The netlist `rtl` implements the module `m`, used under `cm`, on the pinout `i`. -/
structure Lowers (cm : CM String) (rtl : YosysModule) (i : Pinout V) : Prop
    extends Usable rtl i where
  cycles : ∀ env, rtl.valid env → ∃ Inv, Follows m cm i (i.view rtl env) Inv

theorem Lowers.sound {m : StringModule S} {cm rtl} {i : Pinout V} (h : Lowers m cm rtl i) :
    Sound m cm rtl i :=
  ⟨h.toUsable, fun env hv => (h.cycles env hv).imp fun _ => Follows.toTracks⟩

/-- One run of `m`, a state for each cycle, with the events in an order `b t` that the matrix allows. -/
theorem Tracks.run_in {m : StringModule S} {cm H Inv} (h : Tracks m cm H Inv) {b : Nat → List (Ev String)}
    (hp : ∀ t, (b t).Perm (H t)) (ha : ∀ t, cm.Admissible (b t)) :
    ∃ s : Nat → S, m.init_state (s 0) ∧ ∀ t, Does m (s t) ((b t).map Ev.toIO) (s (t + 1)) := by
  obtain ⟨s₀, hs₀, hi₀⟩ := h.start
  have : Nonempty S := ⟨s₀⟩
  choose! next hdoes hnext using fun t s hs => h.cycle t s (b t) hs (hp t) (ha t)
  let s : Nat → S := fun t => t.rec s₀ next
  have hinv : ∀ t, Inv t (s t) := by
    intro t
    induction t with
    | zero => exact hi₀
    | succ t ih => exact hnext t _ ih
  exact ⟨s, hs₀, fun t => hdoes t _ (hinv t)⟩

theorem Tracks.run {m : StringModule S} {cm H Inv} (h : Tracks m cm H Inv) :
    ∃ s : Nat → S, m.init_state (s 0) ∧
      ∀ t, ∃ tr : List (Ev String), tr.Perm (H t) ∧ Does m (s t) (tr.map Ev.toIO) (s (t + 1)) := by
  choose tr hperm hadm using h.ordered
  exact (h.run_in hperm hadm).imp fun _ h => ⟨h.1, fun t => ⟨_, hperm t, h.2 t⟩⟩

/-- **A netlist for `m` is one for every spec of `m`**, so whoever uses the
netlist needs to know the spec only. -/
theorem Sound.spec {S' : Type} {m : StringModule S} {spec : StringModule S'} {cm cm' rtl}
    {i : Pinout V} (h : Sound m cm rtl i) (hspec : m ⊑[cm'] spec) : Sound spec cm rtl i := by
  refine ⟨h.toUsable, fun env hv => ?_⟩
  obtain ⟨Inv, h⟩ := h.cycles env hv
  obtain ⟨mm, φ, href, hinit⟩ := hspec
  refine ⟨fun t s' => ∃ s, Inv t s ∧ φ s s', ?_, h.ordered, ?_⟩
  · obtain ⟨s, hs, hi⟩ := h.start
    obtain ⟨s', hs', hφ⟩ := hinit s hs
    exact ⟨s', hs', s, hi, hφ⟩
  · rintro t s' tr ⟨s, hi, hφ⟩ hp ha
    obtain ⟨s₁, hd, hi₁⟩ := h.cycle t s tr hi hp ha
    obtain ⟨s₁', hd', hφ'⟩ := href.star hd rfl s' hφ
    exact ⟨s₁', hd', s₁, hi₁, hφ'⟩

end

/-! ## The netlist as a module of whole signals -/

section

variable {V : Type}

abbrev Chan.sig? (cs : List (Chan V)) (p : InternalPort String) : Option (Chan V) :=
  cs.find? (·.name = p)

def validOf (cs : List (Chan V)) (p : InternalPort String) (v : V) : BitVec 1 :=
  (Chan.sig? cs p).elim 0#1 (·.valid v)

def readyOf (cs : List (Chan V)) (p : InternalPort String) (v : V) : BitVec 1 :=
  (Chan.sig? cs p).elim 0#1 (·.ready v)

def dataOf (cs : List (Chan V)) (p : InternalPort String) : Σ T : Type, V → T :=
  (Chan.sig? cs p).elim ⟨PUnit, fun _ => ⟨⟩⟩ fun c => ⟨c.T, c.data⟩

/-- The names and types of the channels. -/
def portsOf (cs : List (Chan V)) : PortMap String (RelIO Unit) :=
  (cs.map fun c => (c.name, (⟨c.T, fun _ _ _ => False⟩ : RelIO Unit))).toAssocList

/-- A port that shows the signal `f`. -/
abbrev shows {T : Type} (f : NetEnv → Signal T) : RelIO NetEnv :=
  ⟨Signal T, fun env tok env' => env' = env ∧ tok = f env⟩

/-- The netlist, seen through its pinout, as a module like `downliftRV m`. -/
def circuit (rtl : YosysModule) (i : Pinout V) : StringModule NetEnv where
  inputs :=
    mapPortEntries rvValidPort (fun p => shows fun env t => validOf i.ins p (i.view rtl env t))
      (portsOf i.ins) ++
    mapPortEntries rvDataPort (fun p => shows fun env t => (dataOf i.ins p).2 (i.view rtl env t))
      (portsOf i.ins) ++
    mapPortEntries rvReadyPort (fun p => shows fun env t => readyOf i.outs p (i.view rtl env t))
      (portsOf i.outs)
  outputs :=
    mapPortEntries rvReadyPort (fun p => shows fun env t => readyOf i.ins p (i.view rtl env t))
      (portsOf i.ins) ++
    mapPortEntries rvValidPort (fun p => shows fun env t => validOf i.outs p (i.view rtl env t))
      (portsOf i.outs) ++
    mapPortEntries rvDataPort (fun p => shows fun env t => (dataOf i.outs p).2 (i.view rtl env t))
      (portsOf i.outs)
  init_state := fun env => rtl.valid env

end

/-! ## From the contract to a refinement -/

section

variable {V S : Type} {m : StringModule S} {rtl : YosysModule} {i : Pinout V}

private theorem getIO_of_find? {pm : PortMap String (RelIO S)} {p} :
    pm.getIO p = (pm.find? p).getD ⟨PUnit, fun _ _ _ => False⟩ := by
  rw [PortMap.getIO]

theorem mapPortEntries_congr {A B C : Type} {f g} {l : PortMap String (RelIO A)}
    {l' : PortMap String (RelIO B)}
    (h : l.mapVal (fun _ => Sigma.fst) = l'.mapVal (fun _ => Sigma.fst)) :
    (mapPortEntries f g l : PortMap String (RelIO C)) = mapPortEntries f g l' := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all [mapPortEntries, AssocList.mapVal]
  | cons k v l ih =>
    cases l' with
    | nil => simp_all [AssocList.mapVal]
    | cons k' v' l' =>
      simp only [AssocList.mapVal, AssocList.cons.injEq] at h
      simp [mapPortEntries, h.1, ih h.2.2]

theorem portsOf_types {cs : List (Chan V)} :
    (portsOf cs).mapVal (fun _ => Sigma.fst) = (cs.map fun c => (c.name, c.T)).toAssocList := by
  unfold portsOf
  induction cs <;> simp_all [List.toAssocList, AssocList.mapVal]

section Types

variable {pm : PortMap String (RelIO S)} {cs : List (Chan V)}
  (h : pm.mapVal (fun _ => Sigma.fst) = (cs.map fun c => (c.name, c.T)).toAssocList)
include h

theorem types_find (p) : (pm.find? p).map Sigma.fst = (Chan.sig? cs p).map Chan.T := by
  induction pm generalizing cs with
  | nil => cases cs <;> simp_all [List.toAssocList, AssocList.mapVal]
  | cons k v pm ih =>
    cases cs with
    | nil => simp_all [List.toAssocList, AssocList.mapVal]
    | cons c cs =>
      simp only [List.map_cons, List.toAssocList, AssocList.mapVal, AssocList.cons.injEq] at h
      obtain ⟨rfl, hT, h⟩ := h
      by_cases hp : c.name = p
      · simp [AssocList.find?, hp, hT, -AssocList.find?_eq]
      · simpa [AssocList.find?, hp, beq_false_of_ne hp, -AssocList.find?_eq] using ih h

theorem dataOf_type (p) : (dataOf cs p).1 = (pm.getIO p).1 := by
  have := types_find h p
  rw [getIO_of_find?]
  unfold dataOf
  generalize pm.find? p = o at this ⊢
  generalize Chan.sig? cs p = o' at this ⊢
  cases o <;> cases o' <;> simp_all

theorem contains_iff (p) : pm.contains p = (Chan.sig? cs p).isSome := by
  have := types_find h p
  rw [Bool.eq_iff_iff, ← AssocList.contains_find?_isSome_iff]
  generalize pm.find? p = o at this ⊢
  generalize Chan.sig? cs p = o' at this ⊢
  cases o <;> cases o' <;> simp_all

end Types

/-! ### Port maps with the same names, and values related one by one -/

section Same

variable {A B C : Type} {R : RelIO A → RelIO B → Prop}

abbrev Same (R : RelIO A → RelIO B → Prop) (pm : PortMap String (RelIO A))
    (pm' : PortMap String (RelIO B)) : Prop :=
  ∀ q, Option.Rel R (pm.find? q) (pm'.find? q)

theorem Same.mapPortEntries {f g g'} {l : PortMap String (RelIO C)} (h : ∀ p, R (g p) (g' p)) :
    Same R (mapPortEntries f g l) (mapPortEntries f g' l) := by
  intro q
  induction l with
  | nil => exact .none
  | cons k v l ih =>
    simp only [DownliftRV.mapPortEntries, AssocList.find?]
    split
    · exact .some (h k)
    · exact ih

theorem Same.append {a b : PortMap String (RelIO A)} {a' b' : PortMap String (RelIO B)}
    (h : Same R a a') (h' : Same R b b') : Same R (a ++ b) (a' ++ b') := by
  intro q
  have hq := h q
  cases e : a.find? q <;> cases e' : a'.find? q <;> rw [e, e'] at hq <;> cases hq
  · rw [AssocList.append_find_right _ _ e, AssocList.append_find_right _ _ e']
    exact h' q
  · rw [AssocList.append_find_left e, AssocList.append_find_left e']
    exact .some ‹_›

end Same

/-- What is seen on port `r` in state `s` is seen on `r'` in state `s'`. -/
def Seen (s : NetEnv) {S' : Type} (s' : S') (r : RelIO NetEnv) (r' : RelIO S') : Prop :=
  ∀ v : Σ T : Type, T, (∃ h : r.1 = v.1, r.2 s (h.mpr v.2) s) → ∃ h : r'.1 = v.1, r'.2 s' (h.mpr v.2) s'

theorem Seen.shows {S' T T' : Type} {s : NetEnv} {s' : S'} {f : NetEnv → Signal T}
    {g : S' → Signal T'} (hT : T = T') (h : g s' = cast (congrArg Signal hT) (f s)) :
    Seen s s' (shows f) ⟨Signal T', fun st tok st' => st' = st ∧ tok = g st⟩ := by
  subst hT
  rintro v ⟨hv, -, hf⟩
  exact ⟨hv, rfl, by simpa [h] using hf⟩

theorem Same.types {A B : Type} {pm : PortMap String (RelIO A)} {pm' : PortMap String (RelIO B)}
    (h : Same (fun r r' => r.1 = r'.1) pm pm') (q) :
    (pm.mapVal fun _ => Sigma.fst).find? q = (pm'.mapVal fun _ => Sigma.fst).find? q := by
  rw [AssocList.find?_mapVal, AssocList.find?_mapVal]
  have := h q
  generalize pm.find? q = o at this ⊢
  generalize pm'.find? q = o' at this ⊢
  cases this <;> simp_all

theorem Same.seen {S' : Type} {s : NetEnv} {s' : S'} {pm pm'} (h : Same (Seen s s') pm pm') (p) (v : Σ T : Type, T) :
    (∃ h : (pm.getIO p).1 = v.1, (pm.getIO p).2 s (h.mpr v.2) s) →
      ∃ h : (pm'.getIO p).1 = v.1, (pm'.getIO p).2 s' (h.mpr v.2) s' := by
  have := h p
  rw [getIO_of_find?, getIO_of_find?]
  generalize pm.find? p = o at this ⊢
  generalize pm'.find? p = o' at this ⊢
  cases this with
  | none => rintro ⟨_, ⟨⟩⟩
  | some h => exact h v

/-- A netlist can take the place of another one if each of its executions looks like one of the other. -/
theorem circuit_refines {rtl' : YosysModule} {ok ok' : NetEnv → Prop}
    (h : ∀ env, ok env → ∃ env', ok' env' ∧ i.view rtl env = i.view rtl' env') :
    { circuit rtl i with init_state := ok } ⊑_sync { circuit rtl' i with init_state := ok' } := by
  refine ⟨?_, fun env hv => ?_⟩
  · apply MatchInterface_simpler <;> apply Same.types <;>
      exact .append (.append (.mapPortEntries fun _ => rfl) (.mapPortEntries fun _ => rfl)) (.mapPortEntries fun _ => rfl)
  · obtain ⟨env', hv', e⟩ := h env (by simpa [syncValid, circuit] using hv)
    refine ⟨env', by simpa [syncValid, circuit] using hv', ?_, ?_⟩ <;> refine Same.seen ?_ <;>
      refine .append (.append (.mapPortEntries ?_) (.mapPortEntries ?_)) (.mapPortEntries ?_) <;>
      exact fun p => Seen.shows rfl (by rw [e]; rfl)

/-! ### Counting the handshakes of a cycle -/

theorem sig?_of_mem {cs : List (Chan V)} (h : (cs.map Chan.name).Nodup) {c} (hc : c ∈ cs) :
    Chan.sig? cs c.name = some c := by
  induction cs with
  | nil => simp at hc
  | cons a cs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · simp [Chan.sig?]
    · rw [Chan.sig?, List.find?_cons_of_neg (by simpa using fun e => h.1 c hc e.symm)]
      exact ih h.2 hc

theorem count_fires {cs : List (Chan V)} (h : (cs.map Chan.name).Nodup) (p v) :
    (cs.filter (·.fires v)).countP (·.name == p) =
      if (Chan.sig? cs p).isSome ∧ validOf cs p v = 1#1 ∧ readyOf cs p v = 1#1 then 1 else 0 := by
  unfold validOf readyOf
  induction cs with
  | nil => simp
  | cons a cs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    have ih := ih h.2
    by_cases hp : a.name = p
    · have none : Chan.sig? cs p = none := by simpa [Chan.sig?] using fun c hc => hp ▸ h.1 c hc
      rw [none] at ih
      by_cases hf : a.fires v
      · rw [List.filter_cons_of_pos (by simpa using hf), List.countP_cons_of_pos (by simpa using hp), ih]
        simp [Chan.sig?, hp, hf]
      · rw [List.filter_cons_of_neg (by simpa using hf), ih]
        simpa [Chan.sig?, hp] using hf
    · have e : Chan.sig? (a :: cs) p = Chan.sig? cs p := List.find?_cons_of_neg (by simpa using hp)
      rw [e, ← ih, List.filter_cons]
      split <;> simp [hp]

theorem cast_signal_apply {T T' : Type} (h : T = T') (f : Signal T) (t : Nat) :
    cast (congrArg Signal h) f t = cast h (f t) := by
  subst h; rfl

theorem handshakes_match (fit : i.Fits m) {v : V} {tr : List (Ev String)}
    (h : tr.Perm (i.handshakes v)) :
    MatchesCycleStep m (validOf i.ins · v) (readyOf i.ins · v)
      (fun p => cast (dataOf_type fit.ins p) ((dataOf i.ins p).2 v))
      (validOf i.outs · v) (readyOf i.outs · v)
      (fun p => cast (dataOf_type fit.outs p) ((dataOf i.outs p).2 v)) (tr.map Ev.toIO) := by
  replace h := h.map Ev.toIO
  rw [show (i.handshakes v).map Ev.toIO =
      (i.outs.filter (·.fires v)).map (fun c => .output c.name ⟨c.T, c.data v⟩) ++
        (i.ins.filter (·.fires v)).map (fun c => .input c.name ⟨c.T, c.data v⟩) by
    simp [Pinout.handshakes, Function.comp_def, Ev.toIO]] at h
  have val : ∀ {T T' : Type} (e : T = T') (x : T), (⟨T, x⟩ : Σ T : Type, T) = ⟨T', cast e x⟩ := by
    rintro _ _ rfl _; rfl
  have data : ∀ {cs : List (Chan V)}, (cs.map Chan.name).Nodup → ∀ {c}, c ∈ cs →
      dataOf cs c.name = ⟨c.T, c.data⟩ := by
    intro cs hn c hc
    rw [dataOf, sig?_of_mem hn hc]
    rfl
  refine ⟨fun p => ?_, fun p => ?_, fun p w hw => ?_, fun p w hw => ?_⟩
  · rw [h.countP_eq, contains_iff fit.ins, ← count_fires fit.ins_nodup]
    simp [List.countP_map, Function.comp_def]
  · rw [h.countP_eq, contains_iff fit.outs, ← count_fires fit.outs_nodup]
    simp [List.countP_map, Function.comp_def]
  · rw [h.mem_iff] at hw
    simp only [List.mem_append, List.mem_map, List.mem_filter, reduceCtorEq,
      and_false, exists_false, false_or, IOEvent.input.injEq] at hw
    obtain ⟨c, ⟨hc, -⟩, rfl, rfl⟩ := hw
    rw [← val, data fit.ins_nodup hc]
  · rw [h.mem_iff] at hw
    simp only [List.mem_append, List.mem_map, List.mem_filter, reduceCtorEq,
      and_false, exists_false, or_false, IOEvent.output.injEq] at hw
    obtain ⟨c, ⟨hc, -⟩, rfl, rfl⟩ := hw
    rw [← val, data fit.outs_nodup hc]

/-! ### The theorem -/

/-- The executions that satisfy `ok`, seen through the pinout, follow `m`. -/
theorem refines_downlift_of_runs {ok : NetEnv → Prop} (fit : i.Fits m)
    (h : ∀ env, ok env → ∃ s : Nat → S, m.init_state (s 0) ∧ ∀ t, ∃ tr : List (Ev String),
      tr.Perm (i.handshakes (i.view rtl env t)) ∧ Does m (s t) (tr.map Ev.toIO) (s (t + 1))) :
    { circuit rtl i with init_state := ok } ⊑_sync downliftRV m := by
  have hi : (portsOf i.ins).mapVal (fun _ => Sigma.fst) = m.inputs.mapVal (fun _ => Sigma.fst) :=
    portsOf_types.trans fit.ins.symm
  have ho : (portsOf i.outs).mapVal (fun _ => Sigma.fst) = m.outputs.mapVal (fun _ => Sigma.fst) :=
    portsOf_types.trans fit.outs.symm
  have tin := dataOf_type fit.ins
  have tout := dataOf_type fit.outs
  refine ⟨?_, fun env hv => ?_⟩
  · apply MatchInterface_simpler <;> apply Same.types <;>
      simp only [circuit, downliftRV, mapPortEntries_congr hi, mapPortEntries_congr ho] <;>
      refine .append (.append (.mapPortEntries ?_) (.mapPortEntries ?_)) (.mapPortEntries ?_) <;>
      intro p <;> simp [tin, tout]
  · obtain ⟨s, start, cycle⟩ := h env (by simpa [syncValid, circuit] using hv)
    let st : RVStreamState m :=
      { stateSeq := s
        inValid := fun p t => validOf i.ins p (i.view rtl env t)
        inReady := fun p t => readyOf i.ins p (i.view rtl env t)
        inData := fun p =>
          cast (congrArg Signal (tin p)) fun t => (dataOf i.ins p).2 (i.view rtl env t)
        outValid := fun p t => validOf i.outs p (i.view rtl env t)
        outReady := fun p t => readyOf i.outs p (i.view rtl env t)
        outData := fun p =>
          cast (congrArg Signal (tout p)) fun t => (dataOf i.outs p).2 (i.view rtl env t) }
    refine ⟨st, ⟨⟨start, fun t => ?_⟩, by simp [downliftRV]⟩, ?_, ?_⟩
    · obtain ⟨tr, hp, hr⟩ := cycle t
      refine ⟨_, ?_, hr⟩
      convert handshakes_match fit hp using 2 <;> apply cast_signal_apply
    all_goals
      refine Same.seen ?_
      simp only [circuit, downliftRV, mapPortEntries_congr hi, mapPortEntries_congr ho]
      refine .append (.append (.mapPortEntries ?_) (.mapPortEntries ?_)) (.mapPortEntries ?_) <;>
        intro p <;> first
          | exact Seen.shows rfl rfl
          | exact Seen.shows (tin p) rfl
          | exact Seen.shows (tout p) rfl

/-- A lowered module is refined by its netlist, as whole signals. -/
theorem Sound.refines_downlift {cm} (h : Sound m cm rtl i) (fit : i.Fits m) :
    circuit rtl i ⊑_sync downliftRV m :=
  refines_downlift_of_runs fit fun env hv => (h.cycles env hv).elim fun _ hs => hs.run

/-- The same for every module that `m` refines, such as its spec. -/
theorem Sound.refines {S' : Type} {spec : StringModule S'} {cm} (h : Sound m cm rtl i)
    (fit : i.Fits m) (hspec : m ⊑ spec) : circuit rtl i ⊑_sync downliftRV spec :=
  syncRefines_trans (h.refines_downlift fit) (downliftRV_monotone hspec)

theorem Lowers.refines {S' : Type} {spec : StringModule S'} {cm} (h : Lowers m cm rtl i)
    (fit : i.Fits m) (hspec : m ⊑ spec) : circuit rtl i ⊑_sync downliftRV spec :=
  h.sound.refines fit hspec

end

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.Sound.spec
#print axioms Graphiti.AtomicActions.Lowering.Sound.refines
#print axioms Graphiti.AtomicActions.Lowering.Lowers.refines
