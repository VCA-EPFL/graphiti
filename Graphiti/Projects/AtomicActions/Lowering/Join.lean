/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Compose
import Graphiti.Projects.AtomicActions.Lowering.Subst

/-!
# Joining two netlists

A `Joint` says how two circuits are put together: which channels are linked, which
wires that makes equal, and what the other wires are called in the result.

- `Joint.rtl` computes the netlist: the cells of both, each linked wire one net;
- `Joint.pins` is its pinout: the channels of both that are not linked;
- `Sound.join`: if both netlists are sound for their modules, the result is sound for
  the joined module.  No proof about cells is needed again.

Besides `CM.OneOrder` on the matrices, everything asked for is about names and nets,
and computes.  A loop of gates through both circuits is found by
`YosysModule.wellFormed` of the result: it is a question about the circuits, not about
the order of actions.

Progress is not part of this: two circuits that make progress may wait for each
other.
-/

namespace Graphiti.AtomicActions.Lowering

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

/-! ## The events on links -/

/-- Both ends of every link show the same events. -/
def Wired (links : List (Connection String)) (H : List (Ev String)) : Prop :=
  ∀ c ∈ links, ∀ v, .out c.output v ∈ H ↔ .inp c.input v ∈ H

/-- No port is an end of two links. -/
def Single (links : List (Connection String)) : Prop :=
  (links.flatMap fun c => [PortRef.out c.output, .inp c.input]).Nodup

instance {links} : Decidable (Single links) := inferInstanceAs (Decidable (List.Nodup _))

theorem linked_iff {links : List (Connection String)} {r} :
    linked links r ↔ r ∈ links.flatMap fun c => [.out c.output, .inp c.input] := by
  simp [linked]

theorem linked_single {c : Connection String} {r} :
    linked [c] r ↔ r = .out c.output ∨ r = .inp c.input := by
  simp [linked]

theorem Wired.links {links H} (hn : (H.map Ev.ref).Nodup) (hs : Single links)
    (h : Wired links H) : Links links H (H.filter (!linked links ·.ref)) := by
  induction links with
  | nil => exact ⟨[], by simp, by simp, by simp [linked]⟩
  | cons c links ih =>
    simp only [Single, List.flatMap_cons, List.nodup_append, ← linked_iff] at hs
    obtain ⟨F, hF, hnF, hp⟩ := ih hs.2.1 fun c hc => h c (List.mem_cons_of_mem _ hc)
    have free : linked links (.out c.output) = false ∧ linked links (.inp c.input) = false := by
      constructor <;> by_contra hl <;> simp only [Bool.not_eq_false] at hl
      · exact hs.2.2 _ (by simp) _ hl rfl
      · exact hs.2.2 _ (by simp) _ hl rfl
    have uniq : ∀ e ∈ H, ∀ e' ∈ H, e.ref = e'.ref → e = e' := List.inj_on_of_nodup_map hn
    generalize hg : H.filter (!linked links ·.ref) = G at *
    have mem : ∀ e, e ∈ G ↔ e ∈ H ∧ linked links e.ref = false := by simp [← hg]
    have hd := (List.filter_append_perm (linked [c] ·.ref) G).symm
    rw [show H.filter (!linked (c :: links) ·.ref) = G.filter (!linked [c] ·.ref) by
      rw [← hg, List.filter_filter]
      congr 1
      funext e
      simp [linked]]
    by_cases hc : ∃ v, .out c.output v ∈ H
    · obtain ⟨v, ho⟩ := hc
      have hi := (h c (by simp) v).mp ho
      have pair : (G.filter (linked [c] ·.ref)).Perm [.out c.output v, .inp c.input v] := by
        refine (List.perm_ext_iff_of_nodup (.filter _ (hg ▸ (hn.of_map _).filter _))
          (by simp)).mpr fun e => ?_
        simp only [List.mem_filter, mem, linked_single, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨⟨he, -⟩, hl | hl⟩
          · exact .inl (uniq e he _ ho hl)
          · exact .inr (uniq e he _ hi hl)
        · rintro (rfl | rfl)
          · exact ⟨⟨ho, free.1⟩, .inl rfl⟩
          · exact ⟨⟨hi, free.2⟩, .inr rfl⟩
      refine ⟨(c, v) :: F, ?_, List.nodup_cons.mpr ⟨fun hc => ?_, hnF⟩, ?_⟩
      · simpa using fun c v h => .inr (hF _ h)
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
        simpa [free.1] using linked_iff.mpr (List.mem_flatMap.mpr ⟨_, hF f hf, List.mem_cons_self⟩)
      · refine hp.trans ((List.Perm.append_left _ (hd.trans (pair.append_right _))).trans ?_)
        simpa [Happening.events] using List.perm_append_comm_assoc _ [_, _] _
    · refine ⟨F, fun f hf => .tail _ (hF f hf), hnF, hp.trans (.append_left _ (hd.trans ?_))⟩
      rw [List.filter_eq_nil_iff.mpr fun e he hl => ?_, List.nil_append]
      have he := ((mem e).mp he).1
      have hw := h c (by simp)
      match e, linked_single.mp hl with
      | .out _ v, .inl hl => cases hl; exact hc ⟨v, he⟩
      | .inp _ v, .inr hl => cases hl; exact hc ⟨v, (hw v).mpr he⟩

/-! ## Two pinouts as one -/

/-- A channel of one part of a bigger circuit. -/
def Chan.comap {V W : Type} (c : Chan V) (f : W → V) : Chan W :=
  { c with valid := c.valid ∘ f, ready := c.ready ∘ f, data := c.data ∘ f }

/-- How two circuits are put together. -/
structure Joint (V₁ V₂ : Type) where
  fst : Pinout V₁
  snd : Pinout V₂
  /-- An output channel and an input channel, on different sides. -/
  links : List (Connection String)
  /-- A wire of `fst` and a wire of `snd` that become one, also the clocks. -/
  wires : List (String × String)
  /-- The wires of `fst` that stay, and their names in the result; also the clock. -/
  names₁ : List (String × String)
  names₂ : List (String × String)

namespace Joint

variable {V₁ V₂ : Type} (j : Joint V₁ V₂)

/-- Read the wires that stay. -/
def pick (names : List (String × String)) (r : String → (w : Nat) → BitVec w) (n : String)
    (w : Nat) : BitVec w :=
  match names.lookup n with
  | some n' => r n' w
  | none => 0

/-- The pinout of the result. -/
def pins : Pinout (V₁ × V₂) where
  ports := (j.fst.ports.filterMap fun p => (j.names₁.lookup p.1).map (·, p.2)) ++
    j.snd.ports.filterMap fun p => (j.names₂.lookup p.1).map (·, p.2)
  clock := (j.names₁.lookup j.fst.clock).getD ""
  read r := (j.fst.read (pick j.names₁ r), j.snd.read (pick j.names₂ r))
  ins := (j.fst.ins.map (Chan.comap · Prod.fst) ++ j.snd.ins.map (Chan.comap · Prod.snd)).filter
    fun c => !linked j.links (.inp c.name)
  outs := (j.fst.outs.map (Chan.comap · Prod.fst) ++ j.snd.outs.map (Chan.comap · Prod.snd)).filter
    fun c => !linked j.links (.out c.name)

theorem handshakes_pins (v : V₁ × V₂) : (j.pins.handshakes v).Perm
    ((j.fst.handshakes v.1 ++ j.snd.handshakes v.2).filter (!linked j.links ·.ref)) := by
  simp only [Pinout.handshakes, pins, List.filter_append, List.filter_map, List.map_append,
    List.map_map, List.filter_filter, List.append_assoc, Function.comp_def, Chan.comap, Ev.ref,
    Bool.and_comm]
  exact .append_left _ (List.perm_append_comm_assoc _ _ _)

/-- Wires that have the same name on both sides of `names` have the same values. -/
def Agree (names : List (String × String)) (r₁ r₂ : String → (w : Nat) → BitVec w) : Prop :=
  ∀ p ∈ names, r₁ p.1 = r₂ p.2

/-- What a channel shows. -/
def _root_.Graphiti.AtomicActions.Lowering.Chan.look {V : Type} (c : Chan V) (v : V) :
    BitVec 1 × BitVec 1 × c.T := (c.valid v, c.ready v, c.data v)

/-- The channels of `i` that are not linked only use wires that stay. -/
def Stay {V : Type} (links : List (Connection String)) (i : Pinout V)
    (names : List (String × String)) : Prop :=
  ∀ r r', Agree names r r' →
    (∀ c ∈ i.outs, linked links (.out c.name) = false →
      c.look (i.read r) = c.look (i.read (pick names r'))) ∧
    ∀ c ∈ i.ins, linked links (.inp c.name) = false →
      c.look (i.read r) = c.look (i.read (pick names r'))

theorem Stay.handshakes {V : Type} {links} {i : Pinout V} {names} (h : Stay links i names) {r r'}
    (hr : Agree names r r') :
    (i.handshakes (i.read r)).filter (!linked links ·.ref) =
      (i.handshakes (i.read (pick names r'))).filter (!linked links ·.ref) := by
  have key : ∀ (cs : List (Chan V)) (ref : InternalPort String → PortRef String)
      (mk : InternalPort String → (Σ T : Type, T) → Ev String), (∀ p v, (mk p v).ref = ref p) →
      ∀ v v', (∀ c ∈ cs, linked links (ref c.name) = false → c.look v = c.look v') →
      ((cs.filter (·.fires v)).map fun c => mk c.name ⟨c.T, c.data v⟩).filter (!linked links ·.ref) =
        ((cs.filter (·.fires v')).map fun c => mk c.name ⟨c.T, c.data v'⟩).filter
          (!linked links ·.ref) := by
    intro cs ref mk hmk v v' hc
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have hc₁ := hc c (by simp)
      have ih := ih fun c h => hc c (.tail _ h)
      simp only [Chan.look, Prod.mk.injEq] at hc₁
      by_cases hl : linked links (ref c.name) = false
      · obtain ⟨h₁, h₂, h₃⟩ := hc₁ hl
        simp only [List.filter_cons, Chan.fires, h₁, h₂]
        split <;> simp_all
      · simp only [List.filter_cons]
        split <;> split <;> simp_all
  simp only [Pinout.handshakes, List.filter_append]
  rw [key _ .out .out (fun _ _ => rfl) _ _ (h r r' hr).1, key _ .inp .inp (fun _ _ => rfl) _ _ (h r r' hr).2]

/-- The wires are what the links say.  These are facts about the pinouts only. -/
structure Fits : Prop where
  /-- Two linked channels are one channel, once their wires are. -/
  wired : ∀ r₁ r₂, Agree j.wires r₁ r₂ →
    Wired j.links (j.fst.handshakes (j.fst.read r₁) ++ j.snd.handshakes (j.snd.read r₂))
  /-- The other channels use wires that stay. -/
  stay₁ : Stay j.links j.fst j.names₁
  stay₂ : Stay j.links j.snd j.names₂
  single : Single j.links
  /-- No port name is used on both sides. -/
  apart : ∀ r ∈ j.snd.refs, r ∉ j.fst.refs
  across : ∀ c ∈ j.links, (.out c.output ∈ j.fst.refs ∧ .inp c.input ∈ j.snd.refs) ∨
    (.out c.output ∈ j.snd.refs ∧ .inp c.input ∈ j.fst.refs)

/-! ## Two netlists as one -/

/-- The nets of an input wire, and what drives them on the other side. -/
def driven (names : List (String × String)) (a b : YosysModule) : List (Nat × Bit) :=
  names.flatMap fun p => (a.inputPorts.filter (·.name == p.1)).flatMap fun q =>
    (q.bits.zip (b.portBits p.2)).filterMap fun x => match x.1 with
      | .net n => some (n, x.2)
      | _ => none

/-- The bit of the result for a bit of `fst` (or of `snd`): follow the links, then
use a fresh net.  Even nets for `fst`, odd ones for `snd`. -/
def resolve (d₁ d₂ : List (Nat × Bit)) : Nat → Bool → Bit → Bit
  | k + 1, side, .net n =>
    match (if side then d₂ else d₁).lookup n with
    | some b => resolve d₁ d₂ k (!side) b
    | none => .net (if n < 2 then n else if side then 2 * n + 1 else 2 * n)
  | _, _, b => b

variable (a b : YosysModule)

/-- What the nets of `fst` become. -/
def net₁ (n : Nat) : Bit :=
  resolve (driven (j.wires.filter fun p => (b.outputPorts.any (·.name == p.2))) a b)
    (driven (j.wires.map Prod.swap) b a) (j.wires.length + 1) false (.net n)

/-- What the nets of `snd` become. -/
def net₂ (n : Nat) : Bit :=
  resolve (driven (j.wires.filter fun p => (b.outputPorts.any (·.name == p.2))) a b)
    (driven (j.wires.map Prod.swap) b a) (j.wires.length + 1) true (.net n)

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

/-- **The joined netlist.** -/
def rtl (name : String) : YosysModule where
  name := name
  ports :=
    (a.ports.filterMap fun p => (j.names₁.lookup p.name).map fun n =>
      { p with name := n, bits := substBits (j.net₁ a b) p.bits }) ++
    b.ports.filterMap fun p => (j.names₂.lookup p.name).map fun n =>
      { p with name := n, bits := substBits (j.net₂ a b) p.bits }
  cells :=
    let l := a.cells.map (fun c => ⟨"fst." ++ c.name, c.spec.subst (j.net₁ a b)⟩) ++
      b.cells.map (fun c => ⟨"snd." ++ c.name, c.spec.subst (j.net₂ a b)⟩)
    settle l.length l
  inits :=
    let f (σ : Nat → Bit) (p : Nat × Bool) := match σ p.1 with
      | .net n => some (n, p.2)
      | _ => none
    a.inits.filterMap (f (j.net₁ a b)) ++ b.inits.filterMap (f (j.net₂ a b))
  netnames :=
    a.netnames.map (fun p => ("fst." ++ p.1, substBits (j.net₁ a b) p.2)) ++
      b.netnames.map (fun p => ("snd." ++ p.1, substBits (j.net₂ a b) p.2))

/-- `m` is a part of `rtl`, on the nets `σ`. -/
def partOf (m rtl : YosysModule) (σ : Nat → Bit) (names : List (String × String)) : Bool :=
  m.cells.all (fun c => rtl.cells.any fun d => decide (d.spec = c.spec.subst σ)) &&
  m.inits.all (fun p => match σ p.1 with
    | .net n => rtl.inits.contains (n, p.2)
    | _ => false) &&
  names.all fun p => decide (rtl.portBits p.2 = substBits σ (m.portBits p.1))

/-- `rtl` has both netlists as parts, with the linked wires in common.  This is checked,
so nothing has to be proved about `Joint.rtl`. -/
def holds (rtl : YosysModule) : Bool :=
  partOf a rtl (j.net₁ a b) j.names₁ && partOf b rtl (j.net₂ a b) j.names₂ &&
  j.wires.all fun p =>
    decide (substBits (j.net₁ a b) (a.portBits p.1) = substBits (j.net₂ a b) (b.portBits p.2))

end Joint

section

variable {m rtl : YosysModule} {σ : Nat → Bit} {names : List (String × String)} {env : NetEnv}

theorem Joint.partOf_valid (h : Joint.partOf m rtl σ names) (hv : rtl.valid env) :
    m.valid (env.via σ) := by
  simp only [Joint.partOf, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  refine ⟨fun p hp => ?_, fun c hc => ?_⟩
  · have := h.1.2 p hp
    unfold NetEnv.via
    split at this
    · rename_i n hn
      simpa [hn] using hv.1 (n, p.2) (by simpa using this)
    · simp at this
  · obtain ⟨⟨n, c'⟩, hc', rfl⟩ := h.1.1 c hc
    exact cellValid_subst.mp (hv.2 _ hc')

theorem Joint.partOf_agree (h : Joint.partOf m rtl σ names) (t : Nat) :
    Joint.Agree names (fun n w => m.portSig (env.via σ) n w t) (fun n w => rtl.portSig env n w t) := by
  simp only [Joint.partOf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro p hp
  funext w
  simp only [YosysModule.portSig, h.2 p hp, evalBitsW_subst]

end

/-! ## The theorem -/

section

variable {V S V₁ V₂ S₁ S₂ : Type}

/-- The ports of `m` are the channels of the pinout. -/
theorem Pinout.Fits.owns {i : Pinout V} {m : StringModule S} (h : i.Fits m) (r : PortRef String) :
    m.owns r = decide (r ∈ i.refs) := by
  have key : ∀ {pm : PortMap String (RelIO S)} {cs : List (Chan V)},
      pm.mapVal (fun _ => Sigma.fst) = (cs.map fun c => (c.name, c.T)).toAssocList →
      ∀ p, (pm.find? p).isSome = decide (∃ c ∈ cs, c.name = p) := by
    intro pm cs h p
    have := congrArg Option.isSome (types_find h p)
    rw [Option.isSome_map, Option.isSome_map] at this
    rw [this, Bool.eq_iff_iff]
    simp [Chan.sig?]
  cases r with
  | inp p => simpa [refs, Module.owns, -Batteries.AssocList.find?_eq] using key h.ins p
  | out p => simpa [refs, Module.owns, -Batteries.AssocList.find?_eq] using key h.outs p

theorem Pinout.Fits.nodup {i : Pinout V} {m : StringModule S} (h : i.Fits m) : i.refs.Nodup := by
  have hi := h.ins_nodup.map (f := PortRef.inp) (fun _ _ => by simp)
  have ho := h.outs_nodup.map (f := PortRef.out) (fun _ _ => by simp)
  rw [List.map_map] at hi ho
  exact List.nodup_append.mpr ⟨ho, hi, by simp⟩

variable {j : Joint V₁ V₂} {m₁ : StringModule S₁} {m₂ : StringModule S₂} {cm₁ cm₂ : CM String}
  [DecidableRel cm₁] [DecidableRel cm₂] {a b rtl : YosysModule}

/-- **Two sound netlists, joined.** -/
theorem Sound.join (h₁ : Sound m₁ cm₁ a j.fst) (h₂ : Sound m₂ cm₂ b j.snd)
    (fit₁ : j.fst.Fits m₁) (fit₂ : j.snd.Fits m₂) (fit : j.Fits)
    (order : (CM.sum m₁.owns cm₁ cm₂).OneOrder (j.pins.refs.map .inl ++ j.links.map .inr))
    (parts : j.holds a b rtl = true)
    (ports : rtl.ports.map (fun p => (p.name, p.direction, p.bits.length)) = j.pins.ports)
    (clock : ClockedBy rtl j.pins.clock = true) (wf : rtl.wellFormed = true) :
    Sound (joined m₁ m₂ (.sum m₁.owns cm₁ cm₂) j.links)
      (CM.joined (.sum m₁.owns cm₁ cm₂) (j.pins.refs.map .inl ++ j.links.map .inr)) rtl j.pins := by
  refine ⟨⟨ports, clock, receptive_of_wellFormed wf⟩, fun env hv => ?_⟩
  simp only [Joint.holds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at parts
  obtain ⟨⟨p₁, p₂⟩, hw⟩ := parts
  obtain ⟨Inv₁, t₁⟩ := h₁.cycles _ (Joint.partOf_valid p₁ hv)
  obtain ⟨Inv₂, t₂⟩ := h₂.cycles _ (Joint.partOf_valid p₂ hv)
  have own₁ : ∀ v, ∀ e ∈ j.fst.handshakes v, e.ref ∈ j.fst.refs := fun v e he => Pinout.mem_refs he
  have own₂ : ∀ v, ∀ e ∈ j.snd.handshakes v, e.ref ∈ j.snd.refs := fun v e he => Pinout.mem_refs he
  have nodup : ∀ v₁ v₂, ((j.fst.handshakes v₁ ++ j.snd.handshakes v₂).map Ev.ref).Nodup := by
    intro v₁ v₂
    rw [List.map_append]
    refine ((Pinout.handshakes_refs v₁).nodup fit₁.nodup).append
      ((Pinout.handshakes_refs v₂).nodup fit₂.nodup) fun r hr hr' => ?_
    exact fit.apart r ((Pinout.handshakes_refs v₂).subset hr') ((Pinout.handshakes_refs v₁).subset hr)
  have split : ∀ t, (j.pins.handshakes (j.pins.view rtl env t)).Perm
      ((j.fst.handshakes (j.fst.view a (env.via (j.net₁ a b)) t) ++
        j.snd.handshakes (j.snd.view b (env.via (j.net₂ a b)) t)).filter
          (!linked j.links ·.ref)) := by
    intro t
    refine (j.handshakes_pins _).trans (.of_eq ?_)
    rw [List.filter_append, List.filter_append]
    congr 1
    · exact (fit.stay₁.handshakes (Joint.partOf_agree p₁ t)).symm
    · exact (fit.stay₂.handshakes (Joint.partOf_agree p₂ t)).symm
  have agree : ∀ t, Joint.Agree j.wires (fun n w => a.portSig (env.via (j.net₁ a b)) n w t)
      fun n w => b.portSig (env.via (j.net₂ a b)) n w t := by
    intro t p hp
    funext w
    simp only [YosysModule.portSig, ← evalBitsW_subst, hw p hp]
  refine ⟨_, Tracks.join t₁ t₂ ?_ ?_ ?_ (fun t => ?_) (fun t e he => Pinout.mem_refs he) ?_
    (fun t => ?_) order⟩
  · simpa [fit₁.owns] using fun t => own₁ _
  · simpa [fit₁.owns] using fun t e he => fit.apart _ (own₂ _ e he)
  · intro c hc
    have := fit.across c hc
    grind [fit₁.owns, fit.apart]
  · obtain ⟨F, hF, hn, hp⟩ := (fit.wired _ _ (agree t)).links (nodup _ _) fit.single
    exact ⟨F, hF, hn, hp.trans (.append_left _ (split t).symm)⟩
  · intro r hr
    simp only [Pinout.refs, Joint.pins, List.mem_append, List.mem_map, List.mem_filter] at hr
    rcases hr with ⟨c, ⟨-, hc⟩, rfl⟩ | ⟨c, ⟨-, hc⟩, rfl⟩ <;> simpa using hc
  · exact ((split t).map _).nodup_iff.mpr ((nodup _ _).sublist (List.filter_sublist.map _))

end

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.Sound.join
