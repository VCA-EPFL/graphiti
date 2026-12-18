/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Utils.Combinational
public import Graphiti.Core.Trace
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.List.Defs

open Batteries (AssocList)

@[expose] public section

namespace Graphiti.Sequentialization

/- Layout:
   PART ONE — sequential streams (`Cycles`, clock-edge windows).
   PART TWO — `AssocList` / `PortMap` utilities, for later proofs
   PART THREE — cycle ports, the `Interface` record, `construct_module`,
                `atomicMergeProduct`.
   PART FOUR — validation vocabulary: scaffolding for a future conditional
               sequentialization; not used by the main theorem.
   PART FIVE — the two constructions and their port rules (`find?`/`getIO`).
   PART SIX — the equivalence: instances, φ₁, both directions. -/

/-== PART ONE: sequential streams ==-/
structure Cycles (α : Type) where
  values : List α
  deriving Repr, DecidableEq

def risingEdges (clock : List Bool) : List Nat :=
  ((clock.zip (clock.tail)).zipIdx).filterMap fun ((previous, current), t) =>
    if !previous && current then some (t + 1) else none

def edgePairs (clock : List Bool) : List (Nat × Option Nat) :=
  let rises := risingEdges clock
  rises.zip (rises.tail.map some ++ [none])


/- A clock gains its behaviour at the end, so lemmas about `risingEdges`, `edgePairs`
and (further below) `canonical`/`observe` are easiest by adding one tick to the right;
`List.snocInduction` turns that direction into an induction principle. -/

/-- Induction on lists from the right: prove `P []`, and that `P l` implies `P (l ++ [a])`. -/
private def List.snocInduction {α : Type _} {P : List α → Prop}
    (nil : P []) (snoc : ∀ (l : List α) (a : α), P l → P (l ++ [a])) :
    ∀ l : List α, P l := by
  have strong : ∀ l₂ l₁ : List α, P l₁ → P (l₁ ++ l₂) := by
    intro l₂
    induction l₂ with
    | nil => intro l₁ h; simpa using h
    | cons b l₂ ih =>
      intro l₁ h
      have hsplit : l₁ ++ b :: l₂ = (l₁ ++ [b]) ++ l₂ := by simp
      rw [hsplit]
      exact ih (l₁ ++ [b]) (snoc l₁ b h)
  intro l
  have h0 : ([] : List α) ++ l = l := rfl
  rw [← h0]
  exact strong l [] nil

private theorem zip_tail {α} (l : List α) (a : α) (hne : l ≠ []) :
  (l ++ [a]).zip ((l ++ [a]).tail) = (l.zip (l.tail)) ++ [(l.getLast hne, a)]
  := by
  induction l generalizing a with
  | nil => grind only
  | cons hd tl iH =>
    cases tl with
    | nil => grind
    | cons hd2 tl =>
      simp at *
      rw [←iH]

/-- Adding one tick to the end of a clock: either nothing happens, or exactly one new
rising edge appears at position `clock.length`, on top of the previous last tick. -/
private theorem risingEdges_snoc (clock : List Bool) (b : Bool) (hne : clock ≠ []) :
  risingEdges (clock ++ [b]) =
    risingEdges clock ++
      (if !clock.getLast hne && b then [clock.length] else [])
  := by
  induction clock using List.snocInduction generalizing b with
  | nil => exfalso; grind only [= List.getLast?_nil]
  | snoc hs tl iH =>
    rw [List.getLast_append_singleton]
    conv => lhs; dsimp [risingEdges]
    rw [zip_tail _ _ hne, List.getLast_append_singleton]
    rw [List.zipIdx_append, List.filterMap_append, ←risingEdges]
    cases tl <;> cases b <;> simp

private theorem risingEdges_lt_length (clock : List Bool) :
    ∀ e ∈ risingEdges clock, e < clock.length := by
  induction clock using List.snocInduction with
  | nil => simp [risingEdges]
  | snoc hs tl ih =>
    by_cases h : hs = []
    · subst h; simp [risingEdges]
    · rw [risingEdges_snoc hs tl h]
      grind

private theorem risingEdges_sorted (clock : List Bool) :
    (risingEdges clock).Pairwise (· < ·) := by
  induction clock using List.snocInduction with
  | nil => simp [risingEdges]
  | snoc hs tl ih =>
    by_cases h : hs = []
    · subst h; simp [risingEdges]
    · rw [risingEdges_snoc hs tl h]
      by_cases hr : !hs.getLast h && tl
      · simp only [hr, ↓reduceIte, List.pairwise_append]
        refine ⟨ih, by simp, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb
        subst hb
        exact risingEdges_lt_length hs a ha
      · simp [hr, ih]

private theorem edgePairs_length (clock : List Bool) :
    (edgePairs clock).length = (risingEdges clock).length := by
  dsimp [edgePairs]
  cases h : risingEdges clock <;> simp

private theorem edgePairs_getElem? (clock : List Bool) (i : Nat) (hi : i < (risingEdges clock).length) :
    (edgePairs clock)[i]? = some ((risingEdges clock)[i], (risingEdges clock)[i + 1]?) := by
  have haux : ∀ (l : List Nat) (i : Nat) (hi : i < l.length),
      (l.zip (l.tail.map some ++ [none]))[i]? = some (l[i], l[i + 1]?) := by
    intro l
    cases l with
    | nil => intro i hi; simp at hi
    | cons r rs =>
      intro i hi
      simp only [List.length_cons] at hi
      simp only [List.tail_cons]
      have hlen : i < ((r :: rs).zip (rs.map some ++ [none])).length := by simp; omega
      rw [List.getElem?_eq_getElem hlen]
      simp only [List.tail_cons, List.getElem_zip, Option.some.injEq, Prod.mk.injEq, true_and,
        List.getElem?_cons_succ]
      by_cases hlt : i < rs.length
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem?_eq_getElem hlt]
      · have heq : i = rs.length := by omega
        subst heq
        rw [List.getElem_append_right (by simp)]
        simp
  exact haux (risingEdges clock) i hi

inductive WindowEnd where
  /-- Static: holds until `nextRise + contam`. -/
  | nextEdge (contam : Nat := 0)
  /-- Pulse: holds for `ticks` ticks (`launch + after + ticks`). -/
  | duration (ticks : PNat)
  /-- Dynamic: holds until whichever comes first. -/
  | both (contam : Nat) (ticks : PNat)
  deriving Repr, DecidableEq

@[inline, reducible]
def Option.leftD {α β} (x : Option α) (d : β) : α ⊕ β := x.elim (.inr d) .inl

def WindowEnd.endTick (wend : WindowEnd) (begin : Nat) (nextRise : Nat ⊕ Nat) : Nat :=
  match wend with
  | nextEdge contam => nextRise.elim (· + contam) (·)
  | duration dur => begin + (dur : Nat)
  | both contam dur => min (nextRise.elim (· + contam) (·)) (begin + (dur : Nat))

/-- A timing guarantee for an output. It *will* be stable `after` ticks after the previous rise, until `stop`. -/
structure OutputGuarantee where
  after : Nat
  stop : WindowEnd
  deriving Repr, DecidableEq

def OutputGuarantee.sampleTick (guar : OutputGuarantee) (rise : Nat) : Nat :=
  rise + guar.after

def OutputGuarantee.endTick (guar : OutputGuarantee) (rise : Nat) := guar.stop.endTick (rise + guar.after)

def OutputGuarantee.Stable {α : Type} (guar : OutputGuarantee) (clock : List Bool)
  (raw : List α) : Prop :=
    ∀ rn ∈ edgePairs clock,
      ∃ val, ∀ t,
        (guar.sampleTick rn.1) ≤ t →
        t < min (guar.endTick rn.1 (Option.leftD rn.2 clock.length)) raw.length
        → raw[t]? = some val

def OutputGuarantee.Completed (guar : OutputGuarantee) (rise : Nat) (nextRise : Option Nat) (len : Nat)
  : Bool := (guar.endTick rise (Option.leftD nextRise len)) < len

def OutputGuarantee.observe {α : Type} (guar : OutputGuarantee) (clock : List Bool)
    (raw : List α) : Cycles α :=
    ⟨((edgePairs clock).takeWhile (fun (rise, nextRise) =>
      guar.Completed rise nextRise (min clock.length raw.length)
    )).filterMap (fun (rise, _) => raw[guar.sampleTick rise]?)⟩

-- TODO: there's no way to encode a clock requirement for the clock itself,
-- e.g. "clock" doesn't *lower* back too quickly, like a DFF...
/-- A timing requirement for an input. -/
inductive InputRequirement where
  /-- An edge-sampled input (e.g. DFF, pulsed latch): `[rise + offset, rise + offset + duration)`.
    Allows for negative `offset`, for setups.

    Setup/hold `(setup, hold)` is `offset = -setup`, `duration = setup + hold`.
  -/
  | aroundEdge (offset : Int) (duration : PNat)
  /-- A cycle-held input (e.g. Mealy / combinational pass-through).

  Any input that needs to be held for the entire cycle (to fulfill the output requirements), and potentially
  slightly past the rising edge.

  TODO: this doesn't allow for `nextRise - N`, do we want that?
  -/
  | acrossCycle (after : Nat) (stop : WindowEnd)
  deriving Repr, DecidableEq

def InputRequirement.endTick (req : InputRequirement) (rise : Nat) (nextRise : Sum Nat Nat) : Option Nat :=
  match req with
  | aroundEdge off dur => ((rise : Int) + off + (dur : Int)).toNat?
  | acrossCycle after wend => wend.endTick (rise + after) nextRise

def InputRequirement.sampleTick? (req : InputRequirement) (rise : Nat) : Option Nat :=
  match req with
  | .aroundEdge offset _ => ((rise : Int) + offset).toNat?
  | .acrossCycle after _ => rise + after

def InputRequirement.sampleTick (req : InputRequirement) (rise : Nat) : Nat :=
  (req.sampleTick? rise).getD 0

theorem InputRequirement.endTick_isSome_of_sampleTick?_isSome (req : InputRequirement) (rise : Nat) (nextRise : Sum Nat Nat)
  : (req.sampleTick? rise).isSome → (req.endTick rise nextRise).isSome
  := by
  cases req <;> dsimp [InputRequirement.sampleTick?, InputRequirement.endTick]
  · rename_i dur
    rw [Option.isSome_iff_exists, Option.isSome_iff_exists]
    intro ⟨a, H⟩
    exists (a + ↑dur)
    rw [Int.mem_toNat?] at H
    rw [H, Int.mem_toNat?]; omega
  · trivial

def InputRequirement.observe {α : Type} (req : InputRequirement) (clock : List Bool)
  (raw : List α) : Cycles α :=
    ⟨((risingEdges clock)).filterMap (fun rise => raw[req.sampleTick rise]?)⟩

def InputRequirement.Stable {α : Type} (req : InputRequirement) (clock : List Bool)
  (raw : List α) : Prop :=
    ∀ rn ∈ edgePairs clock,
      match req.sampleTick? rn.1 with
      | some b => ∃ wend,
        -- If the end tick is undefined, that means there was an underflow, which can never be stable
        (req.endTick rn.1 (Option.leftD rn.2 clock.length)) = some wend ∧
        ∃ val, ∀ t,
          b ≤ t →
          t < min wend raw.length
          → raw[t]? = some val
      | none => False

/-- Whether it is possible for this clock to be fulfilled.

False if any stability window overlaps with another, or if a stability window goes before time 0.
-/
def InputRequirement.validClock (req : InputRequirement) (clock : List Bool) : Bool
  := (edgePairs clock).all (fun (s, e) =>
    (req.sampleTick? s).isSome &&
    (e.bind (req.sampleTick ·)).all
      (fun e₂ =>
        (req.endTick s (Option.leftD e clock.length)).all (Nat.ble · e₂)
      ))

theorem InputRequirement.defined_end_of_validClock (req : InputRequirement) (clk : List Bool)
  (hv : req.validClock clk)
  : ∀ r e, (r, e) ∈ (edgePairs clk) → (req.endTick r (Option.leftD e clk.length)).isSome
  := by
  intro r e Hin; dsimp [InputRequirement.endTick]
  split
  · rw [InputRequirement.validClock, List.all_eq_true] at hv
    specialize hv (r, e) (by assumption)
    clear * - hv
    dsimp at hv
    rw [InputRequirement.sampleTick?, Bool.and_eq_true] at hv
    obtain ⟨hv, -⟩ := hv
    rw [Option.isSome_iff_exists] at hv
    obtain ⟨a, hv⟩ := hv
    rw [Int.mem_toNat?] at hv
    rw [hv]
    rw [Option.isSome_iff_exists]
    rename_i dur
    exists  a + ↑dur
  · dsimp

/-- An output guarantee *fulfills* an input requirement at clock `clk` if
ever waveform that's stable under the guarantee is stable under the requirement.

This is defined via the guarantee windows being within the requirement windows.
-/
def OutputGuarantee.Fulfills (guar : OutputGuarantee) (req : InputRequirement)
  (clk : List Bool) : Prop :=
  req.validClock clk ∧
  ∀e p, (e, p) ∈ edgePairs clk → guar.sampleTick e ≤ req.sampleTick e ∧ (req.endTick e (Option.leftD p clk.length)).getD 0 ≤ guar.endTick e (Option.leftD p clk.length)


theorem OutputGuarantee.fulfills_stable {guar : OutputGuarantee} {req : InputRequirement} {clk : List Bool}
  {α} (raw : List α) (hf : guar.Fulfills req clk)
  : guar.Stable clk raw → req.Stable clk raw
  := by
  obtain ⟨Hrv, Hwf⟩ := hf
  intro Hgs
  dsimp [InputRequirement.Stable, OutputGuarantee.Stable, InputRequirement.validClock] at *
  intro ⟨r, p⟩ Hep
  specialize Hwf r p Hep
  obtain ⟨H1, H2⟩ := Hwf

  specialize Hgs (r, p) Hep
  cases H  : req.sampleTick? r
  · rw [List.all_eq_true] at Hrv
    specialize Hrv (r, p) Hep
    rw [Bool.and_eq_true, H, Option.isSome_none, Bool.false_eq_true, false_and] at Hrv
    contradiction
  rename_i s
  have H : req.sampleTick r = s := by grind only [InputRequirement.sampleTick, = Option.getD_some]
  subst s
  clear H

  dsimp at *
  obtain ⟨val, Hgs⟩ := Hgs
  have H := req.defined_end_of_validClock clk Hrv r p Hep
  obtain ⟨wend, H⟩ := Option.isSome_iff_exists.mp H
  exists wend
  apply And.intro H _

  exists val
  intro t Hst Hte

  apply Hgs
  · omega
  · rw [Nat.lt_min]
    apply And.intro _ (by omega)
    clear * - Hte H H1 H2
    rw [H, Option.getD_some] at H2
    omega

/--
Convert a sequential signal into the "canonical"/easiest combinational signal fulfilling
the requirements.

Essentially, it changes at the start of the requirement window of each clock rise,
with an initialization period defaulting to a default value (this window is never observed).

Note that it is possible for this signal to not be stable, if the clock has
rising edges that are too close together.
-/
def InputRequirement.cycleIdx (req : InputRequirement) (clock : List Bool) (t : Nat) : Nat :=
  (risingEdges clock).tail.findIdx (fun r => decide (t < req.sampleTick r))

def InputRequirement.setup (req : InputRequirement) : Nat :=
  match req with
  | .aroundEdge offset _ => (-offset).toNat
  | .acrossCycle _ _ => 0

def InputRequirement.canonical (req : InputRequirement) {α} (clock : List Bool)
    (sig : Cycles α) : List α :=
  (List.range (clock.length - req.setup)).filterMap (fun t => sig.values[req.cycleIdx clock t]?)

private theorem sampleTick_strictMono (req : InputRequirement) {a b : Nat} (h : a < b)
    (ha : (req.sampleTick? a).isSome) :
    req.sampleTick a < req.sampleTick b := by
  cases req with
  | aroundEdge off dur =>
    simp only [InputRequirement.sampleTick, InputRequirement.sampleTick?, Int.toNat?] at ha ⊢
    split at ha <;> simp at ha
    split <;> grind
  | acrossCycle after stop =>
    simp only [InputRequirement.sampleTick, InputRequirement.sampleTick?, Option.getD_some]
    omega

private theorem filterMap_getElem?_of_prefix_some {α β : Type} (l : List β) (f : β → Option α)
    (hpre : l.Pairwise (fun a b => (f b).isSome → (f a).isSome)) :
    ∀ i (hi : i < l.length), (l.filterMap f)[i]? = f l[i] := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    have ⟨hx_all, hxs⟩ := List.pairwise_cons.mp hpre
    intro i hi
    cases hfx : f x with
    | some v =>
      simp only [List.filterMap_cons, hfx]
      cases i with
      | zero => simp [hfx]
      | succ j => simpa using ih hxs j (by simpa using hi)
    | none =>
      have hnil : (x :: xs).filterMap f = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · assumption
        · cases hfy : f y <;> simp_all [hx_all y hy]
      rw [hnil, List.getElem?_nil]
      cases i with
      | zero => simp [hfx]
      | succ j =>
        have hmem : xs[j]'(by simpa using hi) ∈ xs := List.getElem_mem _
        cases hfy : f (xs[j]'(by simpa using hi)) <;> simp_all [hx_all _ hmem]

private theorem findIdx_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x, q x → p x) : l.findIdx p ≤ l.findIdx q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.findIdx_cons]
    by_cases hq : q x
    · simp [hq, h x hq]
    · by_cases hp : p x <;> simp [hp, hq] <;> omega

private theorem cycleIdx_mono (req : InputRequirement) (clock : List Bool) {t₁ t₂ : Nat}
    (h : t₁ ≤ t₂) : req.cycleIdx clock t₁ ≤ req.cycleIdx clock t₂ :=
  findIdx_le_of_imp _ _ _ (fun _ hq => by simp_all; omega)

private theorem canonical_getElem? (req : InputRequirement) {α : Type} (clock : List Bool)
    (sig : Cycles α) (t : Nat) :
    (req.canonical clock sig)[t]? =
      if t < clock.length - req.setup then sig.values[req.cycleIdx clock t]? else none := by
  dsimp [InputRequirement.canonical]
  have hpre : (List.range (clock.length - req.setup)).Pairwise
      (fun a b => sig.values[req.cycleIdx clock b]?.isSome → sig.values[req.cycleIdx clock a]?.isSome) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range, Option.isSome_iff_exists]
    intro ⟨v, hv⟩
    have hj_lt : req.cycleIdx clock j < sig.values.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hv
      simp at hv
    have hle := cycleIdx_mono req clock (Nat.le_of_lt hij)
    exact ⟨sig.values[req.cycleIdx clock i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  by_cases ht : t < clock.length - req.setup
  · simp only [ht, ↓reduceIte]
    have := filterMap_getElem?_of_prefix_some (List.range (clock.length - req.setup))
      (fun t => sig.values[req.cycleIdx clock t]?) hpre t (by simpa using ht)
    simpa using this
  · simp only [ht, ↓reduceIte]
    apply List.getElem?_eq_none
    have hlen : ((List.range (clock.length - req.setup)).filterMap
        (fun t => sig.values[req.cycleIdx clock t]?)).length ≤
        (List.range (clock.length - req.setup)).length := List.length_filterMap_le _ _
    simp only [List.length_range] at hlen
    omega

private theorem validClock_sampleTick_isSome {req : InputRequirement} {clock : List Bool}
    (hv : req.validClock clock) {i : Nat} (hi : i < (risingEdges clock).length) :
    (req.sampleTick? (risingEdges clock)[i]).isSome := by
  have hmem := List.mem_of_getElem? (edgePairs_getElem? clock i hi)
  have hall := List.all_eq_true.mp hv _ hmem
  grind

private theorem validClock_sampleTick_strictMono {req : InputRequirement} {clock : List Bool}
    (hv : req.validClock clock) {i j : Nat}
    (hi : i < (risingEdges clock).length) (hj : j < (risingEdges clock).length) (hij : i < j) :
    req.sampleTick (risingEdges clock)[i] < req.sampleTick (risingEdges clock)[j] :=
  sampleTick_strictMono req
    (List.pairwise_iff_getElem.mp (risingEdges_sorted clock) i j hi hj hij)
    (validClock_sampleTick_isSome hv hi)

private theorem cycleIdx_eq (req : InputRequirement) (clock : List Bool)
    (hv : req.validClock clock) {i t : Nat} (hi : i < (risingEdges clock).length)
    (hlo : 0 < i → req.sampleTick (risingEdges clock)[i] ≤ t)
    (hhi : ∀ rnext, (risingEdges clock)[i + 1]? = some rnext → t < req.sampleTick rnext) :
    req.cycleIdx clock t = i := by
  dsimp [InputRequirement.cycleIdx]
  by_cases hi_tail : i < (risingEdges clock).tail.length
  · rw [List.findIdx_eq hi_tail]
    refine ⟨?_, ?_⟩
    · simp only [List.getElem_tail, decide_eq_true_eq]
      have hi1 : i + 1 < (risingEdges clock).length := by simp at hi_tail; omega
      exact hhi _ (List.getElem?_eq_getElem hi1)
    · intro j hj
      simp only [List.getElem_tail, decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not, not_lt]
      have hj1 : j + 1 < (risingEdges clock).length := by omega
      have hle : req.sampleTick (risingEdges clock)[j + 1] ≤ req.sampleTick (risingEdges clock)[i] := by
        by_cases heq : j + 1 = i
        · subst heq; exact le_refl _
        · exact Nat.le_of_lt (validClock_sampleTick_strictMono hv hj1 hi (by omega))
      have := hlo (by omega)
      omega
  · have hi_eq : i = (risingEdges clock).tail.length := by rw [List.length_tail] at hi_tail ⊢; omega
    rw [hi_eq, List.findIdx_eq_length]
    intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    simp only [List.getElem_tail, decide_eq_false_iff_not, not_lt]
    have hj1 : j + 1 < (risingEdges clock).length := by simp at hj; omega
    have hle : req.sampleTick (risingEdges clock)[j + 1] ≤ req.sampleTick (risingEdges clock)[i] := by
      by_cases heq : j + 1 = i
      · subst heq; exact le_refl _
      · exact Nat.le_of_lt (validClock_sampleTick_strictMono hv hj1 hi (by omega))
    have := hlo (by omega)
    omega

private theorem observe_getElem? (req : InputRequirement) {α : Type}
    (clock : List Bool) (raw : List α) (hv : req.validClock clock)
    (i : Nat) (hi : i < (risingEdges clock).length) :
    (req.observe clock raw).values[i]? = raw[req.sampleTick (risingEdges clock)[i]]? := by
  rw [InputRequirement.observe]
  apply filterMap_getElem?_of_prefix_some
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [Option.isSome_iff_exists]
  intro ⟨v, hv'⟩
  have hlt := validClock_sampleTick_strictMono hv ha hb hab
  have hb_lt : req.sampleTick (risingEdges clock)[b] < raw.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hv'
    simp at hv'
  exact ⟨raw[req.sampleTick (risingEdges clock)[a]]'(by omega), List.getElem?_eq_getElem (by omega)⟩

private theorem option_lt_min_some {t n : Nat} {e : Option Nat}
    (h : (some t : Option Nat) < min e (some n)) :
    t < n ∧ (∀ et, e = some et → t < et) := by
  cases e with
  | none =>
    have hmin : min (none : Option Nat) (some n) = none := by simp [min_def]
    rw [hmin] at h
    cases h
  | some et =>
    have hmin : min (some et) (some n) = some (min et n) := by
      simp only [min_def]
      split <;> simp_all [Nat.min_eq_left, Nat.min_eq_right]
      all_goals omega
    rw [hmin] at h
    have hlt : t < min et n := by simpa using h
    exact ⟨by omega, fun _ heq => by cases heq; omega⟩

theorem InputRequirement.observe_canonical (req : InputRequirement) {α : Type} (clock : List Bool)
    (sig : List α) (hv : req.validClock clock) (hlen : sig.length ≤ clock.length) :
    req.observe clock (req.canonical clock (req.observe clock sig)) = req.observe clock sig := by
  rw [Cycles.mk.injEq]
  dsimp [InputRequirement.observe]

  -- TODO: simplify
  have haux : ∀ (l : List Nat) (f g : Nat → Option α),
      (∀ i (hi : i < l.length), f l[i] = g l[i]) → l.filterMap f = l.filterMap g := by
    intro l f g hfg
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx : f x = g x := hfg 0 (by simp)
      have htail := ih (fun i hi => hfg (i + 1) (by simpa using hi))
      simp only [List.filterMap_cons, hx]
      cases g x <;> simp [htail]
  apply haux
  intro i hi
  rw [canonical_getElem?, ← observe_getElem? req clock sig hv i hi]
  have hidx : req.cycleIdx clock (req.sampleTick (risingEdges clock)[i]) = i := by
    apply cycleIdx_eq req clock hv hi (fun _ => le_refl _)
    intro rnext hrnext
    have hi1 : i + 1 < (risingEdges clock).length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hrnext
      simp at hrnext
    rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at hrnext
    subst hrnext
    exact validClock_sampleTick_strictMono hv hi hi1 (by omega)
  rw [hidx]
  by_cases hlt : req.sampleTick (risingEdges clock)[i] < clock.length - req.setup
  · simp [hlt, InputRequirement.observe]
  · simp only [hlt, ↓reduceIte]
    rw [observe_getElem? req clock sig hv i hi]
    symm
    apply List.getElem?_eq_none
    have hr_lt := risingEdges_lt_length clock _ (List.getElem_mem hi)
    have hsome := validClock_sampleTick_isSome hv hi
    cases req with
    | aroundEdge off dur =>
      simp only [InputRequirement.setup, InputRequirement.sampleTick, InputRequirement.sampleTick?,
        Int.toNat?] at hlt hsome ⊢
      split at hsome <;> simp at hsome
      split at hlt <;> grind
    | acrossCycle after stop =>
      simp only [InputRequirement.setup, Nat.sub_zero] at hlt
      omega

theorem InputRequirement.stable_canonical (req : InputRequirement) {α : Type} [Nonempty α]
    (clock : List Bool) (sig : Cycles α) (hv : req.validClock clock) :
    req.Stable clock (req.canonical clock sig) := by
  intro ⟨r, n⟩ hrn
  obtain ⟨i, hi_eq⟩ := List.mem_iff_getElem?.mp hrn
  have hi_lt : i < (risingEdges clock).length := by
    by_contra hge
    rw [List.getElem?_eq_none (by rw [edgePairs_length]; omega)] at hi_eq
    simp at hi_eq
  rw [edgePairs_getElem? clock i hi_lt, Option.some.injEq, Prod.mk.injEq] at hi_eq
  obtain ⟨hi_eq_l, hi_eq_r⟩ := hi_eq
  subst hi_eq_l hi_eq_r

  have hall := List.all_eq_true.mp hv _ hrn
  simp only [Bool.and_eq_true] at hall

  obtain ⟨hsome, hvalid⟩ := hall
  cases hb : req.sampleTick? (risingEdges clock)[i] with
  | none => simp [hb] at hsome
  | some b =>
  dsimp only
  have ⟨wend, Hend⟩ := Option.isSome_iff_exists.mp (req.defined_end_of_validClock clock hv (risingEdges clock)[i] (risingEdges clock)[i+1]?
    (by rw [List.mem_iff_getElem?]; exists i; rw [edgePairs_getElem?]))
  exists wend
  apply And.intro Hend _

  have hwin : ∀ t, b ≤ t →
      t < min wend ((req.canonical clock sig).length) →
      (req.canonical clock sig)[t]? = sig.values[i]? ∧ t < (req.canonical clock sig).length := by
    intro t hbt ht
    have hb_eq : req.sampleTick (risingEdges clock)[i] = b := by simp [InputRequirement.sampleTick, hb]
    rw [canonical_getElem?, if_pos ?_, cycleIdx_eq req clock hv hi_lt (by omega)]
    apply And.intro rfl (by omega)
    · intro rnext hrnext
      simp only [hrnext, Option.bind_some, Option.all_some, Option.leftD, Option.elim_some] at hvalid
      rw [hrnext, Option.leftD, Option.elim] at Hend
      rw [Hend, Option.all_some, Nat.ble_eq] at hvalid
      omega
    · have hle : (req.canonical clock sig).length ≤ clock.length - req.setup := by
        simpa [InputRequirement.canonical] using List.length_filterMap_le _ (List.range (clock.length - req.setup))
      omega

  cases hval : sig.values[i]? with
  | some v =>
    refine ⟨v, fun t hbt ht => ?_⟩
    rw [(hwin t hbt ht).1, hval]
  | none =>
    obtain ⟨v⟩ := ‹Nonempty α›
    refine ⟨v, fun t hbt ht => ?_⟩
    have ⟨hcan_eq, ht_can⟩ := hwin t hbt ht
    rw [List.getElem?_eq_getElem ht_can, hval] at hcan_eq
    cases hcan_eq

private theorem risingEdges_append_prefix (clock foo : List Bool) :
    ∃ extra, risingEdges (clock ++ foo) = risingEdges clock ++ extra ∧
      ∀ r ∈ extra, clock.length ≤ r := by
  induction foo using List.snocInduction with
  | nil => exact ⟨[], by simp, by simp⟩
  | snoc xs b ih =>
    obtain ⟨extra, heq, hge⟩ := ih
    rw [← List.append_assoc]
    by_cases hne : clock ++ xs = []
    · have hclk : clock = [] := by simp_all
      subst hclk
      have hxs : xs = [] := by simp_all
      subst hxs
      exact ⟨[], by simp [risingEdges], by simp⟩
    · rw [risingEdges_snoc (clock ++ xs) b hne, heq]
      by_cases hr : !(clock ++ xs).getLast hne && b
      · refine ⟨extra ++ [(clock ++ xs).length], by simp [hr, List.append_assoc], ?_⟩
        intro r hr'
        rcases List.mem_append.mp hr' with hr' | hr'
        · exact hge r hr'
        · simp only [List.mem_singleton, List.length_append] at hr'
          omega
      · exact ⟨extra, by simp [hr], hge⟩

private theorem lt_sampleTick_of_lt_sub_setup (req : InputRequirement) {t n r : Nat}
    (ht : t < n - req.setup) (hr : n ≤ r) : t < req.sampleTick r := by
  cases req with
  | aroundEdge off dur =>
    simp only [InputRequirement.setup, InputRequirement.sampleTick, InputRequirement.sampleTick?,
      Int.toNat?] at ht ⊢
    split <;> grind
  | acrossCycle after stop =>
    simp only [InputRequirement.setup, Nat.sub_zero, InputRequirement.sampleTick,
      InputRequirement.sampleTick?, Option.getD_some] at ht ⊢
    omega

theorem InputRequirement.canonical_prefix (req : InputRequirement) {α : Type}
    (clock new : List Bool) (sig : Cycles α) :
    req.canonical clock sig <+: req.canonical (clock ++ new) sig := by
  obtain ⟨extra, hrises, hextra⟩ := risingEdges_append_prefix clock new
  have hcycle : ∀ t < clock.length - req.setup,
      req.cycleIdx (clock ++ new) t = req.cycleIdx clock t := by
    intro t ht
    dsimp [InputRequirement.cycleIdx]
    rw [hrises]
    have hex : ∀ r ∈ extra, decide (t < req.sampleTick r) = true :=
      fun r hr => decide_eq_true (lt_sampleTick_of_lt_sub_setup req ht (hextra r hr))
    cases hrc : risingEdges clock with
    | nil =>
      simp only [List.nil_append, List.tail_nil, List.findIdx_nil]
      cases extra with
      | nil => simp
      | cons r rs =>
        cases rs with
        | nil => simp
        | cons r' rs' =>
          simp [List.findIdx_cons, hex r' (by simp)]
    | cons r rs =>
      rw [List.cons_append, List.tail_cons, List.tail_cons]
      have haux : ∀ (l : List Nat),
          (l ++ extra).findIdx (fun r => decide (t < req.sampleTick r)) =
            l.findIdx (fun r => decide (t < req.sampleTick r)) := by
        intro l
        induction l with
        | nil =>
          cases extra with
          | nil => simp
          | cons e es => simp [List.findIdx_cons, hex e (by simp)]
        | cons x xs ih =>
          simp only [List.cons_append, List.findIdx_cons]
          by_cases hx : decide (t < req.sampleTick x) <;> simp [hx, ih]
      exact haux rs
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem?
  intro t
  by_cases ht : t < (req.canonical clock sig).length
  · rw [List.getElem?_take_of_lt ht, canonical_getElem?, canonical_getElem?]
    have ht_clk : t < clock.length - req.setup := by
      have hle : (req.canonical clock sig).length ≤ clock.length - req.setup := by
        simpa [InputRequirement.canonical] using
          List.length_filterMap_le (fun t => sig.values[req.cycleIdx clock t]?)
            (List.range (clock.length - req.setup))
      omega
    have ht_clk2 : t < (clock ++ new).length - req.setup := by simp; omega
    rw [if_pos ht_clk, if_pos ht_clk2, hcycle t ht_clk]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_take, if_neg (by omega)]


/-== PART TWO: AssocList / PortMap utilities ==-/
variable {Ident S : Type _} [DecidableEq Ident] [Inhabited Ident]

private theorem AssocList.append_eq_hAppend {α β : Type*} (a b : AssocList α β) :
    a.append b = a ++ b := rfl

private def disjoint_keys' {α β γ} [DecidableEq α] (a : AssocList α β) (b : AssocList α γ) : Prop :=
  ∀x, a.contains x → ∀ y, b.contains y → x ≠ y

private theorem disjoint_alt_iff {α β γ} [DecidableEq α] {a : AssocList α β} {b : AssocList α γ}
  : a.disjoint_keys b ↔ disjoint_keys' a b
  := ⟨fun H => by
    intro x Hx y Hy Heq
    subst Heq
    rw [←AssocList.contains_find?_isSome_iff] at Hx Hy
    have ⟨x', Hx'⟩ := Option.isSome_iff_exists.mp Hx
    have ⟨y', Hy'⟩ := Option.isSome_iff_exists.mp Hy
    have H' := AssocList.disjoint_keys_find_some H Hx'
    grind only
  , fun H => by
    simp only [disjoint_keys', AssocList.disjoint_keys, List.inter, decide_eq_true_eq,
      List.filter_eq_nil_iff, List.elem_eq_mem, AssocList.keysList_contains_iff] at H ⊢
    grind
  ⟩

omit [Inhabited Ident] in
private theorem find?_foldl_replace_notMem {α β γ : Type*} [DecidableEq α]
    (selected : List γ) (ports : AssocList α β) (key : γ → α) (rule : γ → β)
    {p : α} (hp : ∀k ∈ selected, (key k) ≠ p)
  : (selected.foldl (fun acc q => acc.replace (key q) (rule q)) ports).find?
      p = ports.find? p
  := by
  induction selected generalizing ports with
  | nil => dsimp
  | cons hd tl iH =>
    rw [List.foldl_cons]
    rw [iH _ (by grind only [= List.mem_cons])]
    rw [AssocList.find?_replace_neq]
    symm; apply hp; apply List.mem_cons_self

private theorem find?_foldl_replace_selected {α β γ : Type*} [DecidableEq α]
    (selected : List γ) (ports : AssocList α β) (key : γ → α) (rule : {x: γ // x ∈ selected} → β)
    {p : γ} (hp : p ∈ selected) (unique : (selected.map key).Nodup)
    (present : ports.contains (key p)) :
    (selected.attach.foldl (fun acc q => acc.replace (key q) (rule q)) ports).find?
        (key p) = some (rule ⟨p, hp⟩) := by
  have untouched (qs : List γ) (acc : AssocList α β)
      (hne : ∀ q ∈ qs, key p ≠ key q) (hin : qs ⊆ selected) :
      (qs.attach.foldl (fun acc q => acc.replace (key q) (rule ⟨q, hin q.prop⟩)) acc).find? (key p) =
        acc.find? (key p) := by
    induction qs generalizing acc with
    | nil => rfl
    | cons q qs ih =>
      have hhead := hne q (by simp)
      have htail : ∀ r ∈ qs, key p ≠ key r := by
        grind only [= List.mem_cons]
      rw [List.attach_cons, List.foldl_cons, List.foldl_map, ih _ htail (List.subset_of_cons_subset hin), AssocList.find?_replace_neq hhead]
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hp
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at unique
  have hb : ∀ q ∈ before, key p ≠ key q := by
    intro q hq
    simpa only [ne_comm] using
      unique.2.2 (key q) (List.mem_map.mpr ⟨q, hq, rfl⟩) (key p) (by simp)
  have ha : ∀ q ∈ after, key p ≠ key q := by
    grind only [= List.mem_map]
  obtain ⟨_, hfind⟩ := AssocList.contains_find?_iff.mpr present
  simp only [List.attach_append, List.attach_cons, List.foldl_append, List.foldl_cons, List.foldl_map,
    AssocList.find?_replace_eq, hfind, Option.map_some,
    untouched after _ ha (by grind only [List.Subset.trans, List.subset_cons_self, List.subset_append_right]),
    untouched before _ hb (by grind only [List.subset_append_left])]

private theorem liftedProduct_find?_type {S₁ S₂ : Type}
    (a : PortMap Ident (RelIO S₁)) (b : PortMap Ident (RelIO S₂)) (key : InternalPort Ident) :
    (((a.mapVal (fun _ => Module.liftL)).append
      (b.mapVal (fun _ => Module.liftR))).find? key).map Sigma.fst =
      ((a.find? key).map Sigma.fst).or ((b.find? key).map Sigma.fst) := by
  simp only [AssocList.append_eq_hAppend, AssocList.find?_append', AssocList.find?_mapVal, Option.map_or, Option.map_map]
  rfl

omit [Inhabited Ident] in
private theorem liftedProduct_find?_left {S₁ S₂ : Type}
    (a : PortMap Ident (RelIO S₁)) (b : PortMap Ident (RelIO S₂)) (key : InternalPort Ident)
    (h : a.contains key)
    : (((a.mapVal (fun _ => Module.liftL)).append
      (b.mapVal (fun _ => Module.liftR))).find? key) =
      (a.find? key).map Module.liftL := by
  grind only [AssocList.append_eq_hAppend, AssocList.contains_find?_iff.mpr h, = Option.map_some, AssocList.find?_append',
    AssocList.find?_mapVal, = Option.some_or]

omit [Inhabited Ident] in
private theorem liftedProduct_find?_right {S₁ S₂ : Type}
    (a : PortMap Ident (RelIO S₁)) (b : PortMap Ident (RelIO S₂)) (key : InternalPort Ident)
    (ha : a.disjoint_keys b) (hb : b.contains key)
    : (((a.mapVal (fun _ => Module.liftL)).append
      (b.mapVal (fun _ => Module.liftR))).find? key) =
      (b.find? key).map Module.liftR := by
  grind only [AssocList.append_eq_hAppend, AssocList.find?_append', AssocList.find?_mapVal,
    Option.map_none, AssocList.contains_find?_none_iff.mpr (Bool.of_not_eq_true (AssocList.disjoint_keys_contains (AssocList.disjoint_keys_symm ha) hb)),
    AssocList.contains_find?_iff.mpr hb]

theorem getIO_elim_type {V : Type}
    {ports : PortMap Ident (RelIO S)} {key : InternalPort Ident}
    (h : (ports.getIO key).1 = V) : (ports.find? key).elim V (·.1) = V := (by
      dsimp [PortMap.getIO] at h
      cases hfind : ports.find? key with
      | none => rfl
      | some r => grind only [= Option.elim_some, Option.getD_some])

theorem option_attach_elim_eq {S : Type*} {T : Type} {o : Option (RelIO S)} {tr : RelIO S} {d : Prop}
  {s s' : S} {v : T} (h : o = some tr) (hTpe : T = tr.1)
  : o.attach.elim d (fun r => r.val.2 s (cast (by grind only) v) s') = tr.2 s (cast hTpe v) s'
  := by subst h; dsimp

/-== PART THREE: interfaces and module construction ==-/

/-- A selected signal port, with evidence about the original rule being wrapped. -/
structure CyclePort (Timing : Type) where
  port : Ident
  element : Type
  timing : Timing

@[inline, reducible]
def CyclePort.Valid {Timing : Type} (p : @CyclePort Ident Timing) (ports : PortMap Ident (RelIO S)) :=
  ports.contains ⟨.top, p.port⟩ ∧ (ports.getIO p.port).1 = List p.element

/-- A cycle port is valid on any map that finds its key with the native cycle type. -/
private theorem valid_of_find? {T : Type} {p : @CyclePort Ident T} {r : RelIO S}
    {ports : PortMap Ident (RelIO S)}
    (hfind : ports.find? ⟨.top, p.port⟩ = some r) (ht : r.1 = List p.element) :
    p.Valid ports := by
  refine ⟨?_, ?_⟩
  · exact AssocList.contains_find?_iff.mp ⟨r, hfind⟩
  · simp only [PortMap.getIO, hfind, Option.getD_some, ht]

structure Interface (Ident S : Type _) [DecidableEq Ident] where
  m : Module Ident S
  clock : Ident
  selectedInputs : List (CyclePort InputRequirement)
  selectedOutputs : List (CyclePort OutputGuarantee)
  inputs_unique : (selectedInputs.map (·.port)).Nodup
  outputs_unique : (selectedOutputs.map (·.port)).Nodup
  inputs_valid : ∀p ∈ selectedInputs, p.Valid m.inputs
  outputs_valid : ∀p ∈ selectedOutputs, p.Valid m.outputs
  clock_valid : clock ∉ selectedInputs.map (·.port)
  clock_type : (m.inputs.getIO ⟨.top, clock⟩).1 = List Bool

@[inline, reducible]
def Interface.mInputs (x : Interface Ident S) := x.m.inputs

@[inline, reducible]
def Interface.mOutputs (x : Interface Ident S) := x.m.outputs

@[inline, reducible]
def Interface.mInternals (x : Interface Ident S) := x.m.internals

def Interface.rawInputRule (x : Interface Ident S) (p : CyclePort InputRequirement) (Hp : p ∈ x.selectedInputs)
  : S → List p.element → S → Prop
  := fun s raw t => (x.mInputs.getIO p.port).2 s (cast (x.inputs_valid p Hp).2.symm raw) t

def Interface.rawOutputRule (x : Interface Ident S) (p : CyclePort OutputGuarantee) (Hp : p ∈ x.selectedOutputs)
  : S → List p.element → S → Prop
  := fun s raw t => (x.mOutputs.getIO p.port).2 s (cast (x.outputs_valid p Hp).2.symm raw) t

-- `clock_valid`'s type equality forces the clock to be a real input port of `m`:
-- `getIO` on a missing port has type `PUnit`, which cannot equal `List Bool`. Without
-- this, `clockedProduct` could unify the clock name with the other side's clock port and
-- erase it on the merge while the other interface still selects it, silently dropping
-- that port from the merged module.
omit [Inhabited Ident] in
lemma Interface.clock_present (x : Interface Ident S) :
    x.mInputs.contains ⟨.top, x.clock⟩ := by
  by_contra h
  have htype := x.clock_type
  rw [PortMap.getIO_none _ _ (AssocList.contains_none h)] at htype
  have hsub : Subsingleton (List Bool) := htype ▸ (inferInstance : Subsingleton PUnit)
  have heq := hsub.allEq [] [true]
  simp at heq

-- The native clock rule found at `x.clock` consumes `List Bool` values.
omit [Inhabited Ident] in
theorem Interface.clock_rule_type (x : Interface Ident S) {r : RelIO S}
    (hr : (x.mInputs.find? (⟨.top, x.clock⟩ : InternalPort Ident)) = some r) :
    List Bool = r.1 := by
  have h := x.clock_type
  simp only [PortMap.getIO] at h
  rw [hr, Option.getD_some] at h
  exact h.symm

def add_clock_input (x : Interface Ident S) (inputs : PortMap Ident (RelIO (S × List Bool)))
  : PortMap Ident (RelIO (S × List Bool)) :=
  AssocList.cons x.clock ⟨List Bool, fun s d t =>
      (x.mInputs.find? ⟨.top, x.clock⟩).attach.elim (s.1 = t.1) (fun r =>
        r.val.snd s.1 (cast (x.clock_rule_type r.prop) d) t.1
      )
      ∧ s.2 <<: d ∧ t.2 = d
    ⟩
  (inputs.eraseAll x.clock)

/-- Construct a sequential module from an Interface. -/
def Interface.construct_module (x : Interface Ident S) : Module Ident (S × List Bool) where
  inputs := add_clock_input x (x.selectedInputs.attach.foldl (fun ports ⟨p, Hp⟩ =>
    ports.replace p.port ⟨Cycles p.element, fun s d t =>
      -- The raw input rule receives the canonical embedding, which is always stable and always observes to `d`.
      (x.rawInputRule p Hp) s.1 (p.timing.canonical s.2 d) t.1 ∧ s.2 = t.2⟩)
        (x.mInputs.mapVal (fun _ => Module.liftL)))
  outputs := x.selectedOutputs.attach.foldl (fun ports ⟨p, Hp⟩ =>
    ports.replace p.port ⟨Cycles p.element, fun s d t =>
      ∃ raw, (x.rawOutputRule p Hp) s.1 raw t.1 ∧ s.2 = t.2 ∧ p.timing.observe s.2 raw = d⟩) (x.mOutputs.mapVal (fun _ => Module.liftL))
  internals := x.mInternals.map Module.liftL'
  init_state := fun s => x.m.init_state s.1 ∧ s.2 = []

/-- `Nodup` of the port-name map transfers to the `⟨.top, ·⟩`-wrapped port map. -/
private theorem nodup_map_top {T : Type} {l : List (CyclePort T)} (h : (l.map (·.port)).Nodup) :
    (l.map (fun r : CyclePort T => (⟨.top, r.port⟩ : InternalPort Ident))).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at h
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact List.Pairwise.imp (fun hne hcon => by
    simp only [InternalPort.mk.injEq, true_and] at hcon
    exact absurd hcon hne) h

theorem Interface.clock_not_mem_other_inputs {S₁ S₂ : Type}
    (x₁ : Interface Ident S₁) (x₂ : Interface Ident S₂) (h : x₁.mInputs.disjoint_keys x₂.mInputs) :
    x₁.clock ∉ x₂.selectedInputs.map (·.port) := by
  intro hp
  obtain ⟨p, hin, heq⟩ := List.mem_map.mp hp
  have hnot := AssocList.disjoint_keys_contains h x₁.clock_present
  apply hnot
  simpa only [heq] using (x₂.inputs_valid p hin).1

/-- Like `Module.product`, except that two ports of identical types get unified.

Their rules (if they exist) are combined with an ∧, essentially creating an "atomic fanout".
Useful for equivalences.

This is more convenient than `NatModule.merge_inputs` when doing a merge in a product,
because it doesn't create an existential quantifier.
In addition, it supports either side not taking in an input.
-/
def atomicMergeProduct {S₁ S₂ V : Type} (m₁ : Module Ident S₁) (m₂ : Module Ident S₂)
    (left right : InternalPort Ident)
    (hLeft : (m₁.inputs.find? left).elim V (·.1) = V)
    (hRight : (m₂.inputs.find? right).elim V (·.1) = V) : Module Ident (S₁ × S₂) :=
  let body := m₁.product m₂
  let leftSide : S₁ → V → S₁ → Prop := fun s v t => (m₁.inputs.find? left).attach.elim (s = t) (fun r => r.val.2 s (cast (by (
      rw [r.prop, Option.elim_some] at hLeft
      exact hLeft.symm
    )) v) t)
  let rightSide : S₂ → V → S₂ → Prop := fun s v t => (m₂.inputs.find? right).attach.elim (s = t) (fun r => r.val.2 s (cast (by (
      rw [r.prop, Option.elim_some] at hRight
      exact hRight.symm
    )) v) t)

  let rule : RelIO (S₁ × S₂) := ⟨V, fun s v t => leftSide s.1 v t.1 ∧ rightSide s.2 v t.2⟩
  { body with
    inputs := .cons left rule ((body.inputs.eraseAll left).eraseAll right) }

section AtomicMergeLemmas
variable {S₁ S₂ V : Type} {m₁ : Module Ident S₁} {m₂ : Module Ident S₂}
variable {left right k : InternalPort Ident}
variable {hLeft : (m₁.inputs.find? left).elim V (·.1) = V}
variable {hRight : (m₂.inputs.find? right).elim V (·.1) = V}
theorem atomicMergeProduct_inputs_find?_of_ne
    (leftNe : k ≠ left) (rightNe : k ≠ right) :
    (atomicMergeProduct m₁ m₂ left right hLeft hRight).inputs.find? k = (m₁.product m₂).inputs.find? k := by
  simp only [atomicMergeProduct, AssocList.find?_cons_neq leftNe.symm,
    AssocList.find?_eraseAll_neq rightNe, AssocList.find?_eraseAll_neq leftNe]

theorem atomicMergeProduct_outputs_find?_of_ne
  : (atomicMergeProduct m₁ m₂ left right hLeft hRight).outputs.find? k = (m₁.product m₂).outputs.find? k := by
  simp only [atomicMergeProduct, AssocList.find?_eraseAll_neq]

/-- A selected input of the left module stays valid on the merged output map. -/
theorem atomicMergeProduct_input_valid_left {T : Type} {p : @CyclePort Ident T} (hvalid : p.Valid m₁.inputs)
    (hneL : (⟨.top, p.port⟩ : InternalPort Ident) ≠ left)
    (hneR : (⟨.top, p.port⟩ : InternalPort Ident) ≠ right) :
    p.Valid (atomicMergeProduct m₁ m₂ left right hLeft hRight).inputs := by
  obtain ⟨r, hr⟩ := AssocList.contains_find?_iff.mpr hvalid.1
  have ht : r.1 = List p.element := by
    simpa only [PortMap.getIO, hr, Option.getD_some] using hvalid.2
  have hfind : (atomicMergeProduct m₁ m₂ left right hLeft hRight).inputs.find? ⟨.top, p.port⟩
      = some (Module.liftL (S' := S₂) r) := by
    rw [atomicMergeProduct_inputs_find?_of_ne hneL hneR]
    dsimp [Module.product]
    rw [←AssocList.append_eq_hAppend, liftedProduct_find?_left _ _ _ hvalid.1, hr, Option.map_some]
  exact valid_of_find? hfind ht

/-- A selected input of the right module stays valid on the merged input map. -/
theorem atomicMergeProduct_input_valid_right (hd : m₁.inputs.disjoint_keys m₂.inputs)
    {T : Type} {p : @CyclePort Ident T} (hvalid : p.Valid m₂.inputs)
    (hneL : (⟨.top, p.port⟩ : InternalPort Ident) ≠ left)
    (hneR : (⟨.top, p.port⟩ : InternalPort Ident) ≠ right) :
    p.Valid (atomicMergeProduct m₁ m₂ left right hLeft hRight).inputs := by
  obtain ⟨r, hr⟩ := AssocList.contains_find?_iff.mpr hvalid.1
  have ht : r.1 = List p.element := by
    simpa only [PortMap.getIO, hr, Option.getD_some] using hvalid.2
  have hfind : (atomicMergeProduct m₁ m₂ left right hLeft hRight).inputs.find? ⟨.top, p.port⟩
      = some (Module.liftR (S := S₁) r) := by
    rw [atomicMergeProduct_inputs_find?_of_ne hneL hneR]
    dsimp [Module.product]
    rw [←AssocList.append_eq_hAppend, liftedProduct_find?_right _ _ _ hd hvalid.1, hr, Option.map_some]
  exact valid_of_find? hfind ht

/-- A selected output of the left module stays valid on the merged output map. -/
theorem atomicMergeProduct_output_valid_left {T : Type} {p : @CyclePort Ident T} (hvalid : p.Valid m₁.outputs) :
    p.Valid (atomicMergeProduct m₁ m₂ left right hLeft hRight).outputs := by
  obtain ⟨r, hr⟩ := AssocList.contains_find?_iff.mpr hvalid.1
  have ht : r.1 = List p.element := by
    simpa only [PortMap.getIO, hr, Option.getD_some] using hvalid.2
  have hfind : (atomicMergeProduct m₁ m₂ left right hLeft hRight).outputs.find? ⟨.top, p.port⟩
      = some (Module.liftL (S' := S₂) r) := by
    rw [atomicMergeProduct_outputs_find?_of_ne]
    dsimp [Module.product]
    rw [←AssocList.append_eq_hAppend, liftedProduct_find?_left _ _ _ hvalid.1, hr, Option.map_some]
  exact valid_of_find? hfind ht

/-- A selected output of the right module stays valid on the merged output map. -/
theorem atomicMergeProduct_output_valid_right
    (hd : m₁.outputs.disjoint_keys m₂.outputs)
    {T : Type} {p : @CyclePort Ident T} (hvalid : p.Valid m₂.outputs) :
    p.Valid (atomicMergeProduct m₁ m₂ left right hLeft hRight).outputs := by
  obtain ⟨r, hr⟩ := AssocList.contains_find?_iff.mpr hvalid.1
  have ht : r.1 = List p.element := by
    simpa only [PortMap.getIO, hr, Option.getD_some] using hvalid.2
  have hfind : (atomicMergeProduct m₁ m₂ left right hLeft hRight).outputs.find? ⟨.top, p.port⟩
      = some (Module.liftR (S := S₁) r) := by
    rw [atomicMergeProduct_outputs_find?_of_ne]
    dsimp [Module.product]
    rw [←AssocList.append_eq_hAppend, liftedProduct_find?_right _ _ _ hd hvalid.1, hr, Option.map_some]
  exact valid_of_find? hfind ht

theorem atomicMergeProduct_find?_type (key : InternalPort Ident) :
    ((atomicMergeProduct m₁ m₂ left right hLeft hRight).inputs.find? key).map Sigma.fst =
      if key = left then some V else if key = right then none else
        (((m₁.product m₂).inputs.find? key).map Sigma.fst) := by
  by_cases hl : key = left
  · subst key
    simp only [atomicMergeProduct, AssocList.find?_cons_eq, Option.map_some, ite_true]
  · by_cases hr : key = right
    · subst key
      simp only [atomicMergeProduct, AssocList.find?_cons_neq (Ne.symm hl),
        AssocList.find?_eraseAll_eq, Option.map_none, hl, ite_false, ite_true]
    · simp only [hl, hr, ite_false, atomicMergeProduct_inputs_find?_of_ne hl hr]

end AtomicMergeLemmas

/-== PART FOUR: validation vocabulary ==-/
/-
We need some properties to be able to state that an interface can be sequentialized
Waveform independence is that property on an intuitive level:
if an input is accepted and respects the requirements,
then any input that represents the same valid sequential signal must have the same output and be accepted
and said output must respect the guarantees.

We split it into strong validity (if an input respects the requirements, it respects the guarantees)
and unstable-data independence (if an input is accepted and respects the requirements, we can swap out the unstable data with no problem).
-/

def TraceBetween (x : Interface Ident S) (s : S) (tr : Trace Ident) (t : S) : Prop :=
  @star _ _ x.m.state_transition ⟨s, x.m⟩ tr ⟨t, x.m⟩
notation:45 s " -[" t:45 "," m:45 "]*> " s':44 => TraceBetween m s t s'

def SingleEventBetween (x : Interface Ident S) (s : S) (e : IOEvent Ident) (t : S) : Prop :=
  x.m.state_transition.step ⟨s, x.m⟩ [e] ⟨t, x.m⟩
notation:45 s " -[" e:45 "," m:45 "]-> " s':44 => SingleEventBetween m s e s'

/-- Earlier writes and events at other ports do not affect the last write. -/
def lastInput? (tr : Trace Ident) (port : InternalPort Ident) :=
  tr.findSomeRev? fun
    | .input p value => if p = port then some value else none
    | .output .. => none

namespace Interface

def ValidInputs (x : Interface Ident S) (clk : List Bool) (tr : Trace Ident) : Prop :=
  ∀ p ∈ x.selectedInputs, lastInput? tr p.port = none ∨ ∃ raw : List p.element,
    lastInput? tr p.port = some ⟨List p.element, raw⟩ ∧ p.timing.Stable clk raw

def SameLatestInputs (x : Interface Ident S) (clk : List Bool) (tr tr' : Trace Ident) : Prop :=
  ∀ p ∈ x.selectedInputs,
    (lastInput? tr p.port = none ∧ lastInput? tr' p.port = none) ∨ ∃ a b : List p.element,
    lastInput? tr p.port = some ⟨List p.element, a⟩ ∧
    lastInput? tr' p.port = some ⟨List p.element, b⟩ ∧
    p.timing.observe clk a = p.timing.observe clk b

theorem SameLatestInputs_Valid_refl (x : Interface Ident S) (clk : List Bool) (tr : Trace Ident) (Hv : x.ValidInputs clk tr)
  : x.SameLatestInputs clk tr tr
  := by
  unfold SameLatestInputs
  unfold ValidInputs at Hv
  grind only

structure InputSet (x : Interface Ident S) where
  inputs : AssocList Ident (Σ (T : Type*), T)
  noneExtra : ∀ k ∈ inputs.keysList, x.selectedInputs.any (·.port == k)

  -- We don't validate that the type of `inputs` is correct because that's very annoying, we do it later.
def InputSet.ValidateTrace {x : Interface Ident S} (w : x.InputSet) (clk : List Bool) (t : Trace Ident)
  : Prop :=
  ∀ p ∈ x.selectedInputs,
    (lastInput? t p.port = none ∧ w.inputs.find? p.port = none) ∨ ∃ w₁ w₂,
      (lastInput? t p.port) = some ⟨List p.element, w₁⟩ ∧
      (w.inputs.find? p.port) = some ⟨List p.element, w₂⟩ ∧
      p.timing.Stable clk w₁ ∧ p.timing.Stable clk w₂ ∧
      p.timing.observe clk w₁ = p.timing.observe clk w₂

def InputSet.ValidateTraceExact {x : Interface Ident S} (i : x.InputSet) (clk : List Bool) (t : Trace Ident)
  : Prop :=
  x.ValidInputs clk t ∧ ∀ p ∈ x.selectedInputs, lastInput? t p.port = i.inputs.find? p.port

/-- The clock prefix a trace operates at: the last value written to the clock port, or the
empty prefix when no clock value has been written yet (matching the recorded clock that
`construct_module` starts with). This replaces the old `clockState` projection: a raw
module's state does not record the clock, its trace does. -/
def ClockIs (x : Interface Ident S) (tr : Trace Ident) (clk : List Bool) : Prop :=
  lastInput? tr ⟨.top, x.clock⟩ = some ⟨List Bool, clk⟩ ∨
    lastInput? tr ⟨.top, x.clock⟩ = none ∧ clk = []

/--
  For a set of inputs, we can provide them to the module.
  From that state, any trace producing outputs can only produce valid outputs.
-/
def WeakValidity (x : Interface Ident S) (clk : List Bool)
  : Prop :=
  ∀ iS, x.m.init_state iS → ∀ tr s, iS -[tr, x]*> s → x.ValidInputs clk tr → x.ClockIs tr clk →
    ∃ s', iS -[tr, x]*> s'
    ∧ ∀ p so, ∀ w : List p.element, p ∈ x.selectedOutputs →
      s' -[IOEvent.output p.port ⟨List p.element, w⟩, x]-> so →
      p.timing.Stable clk w

/-- With the same latest cycle inputs at `clk`, two histories from a common initial state
  have matching outputs, observed at `clk`. -/
def StrongValidity (x : Interface Ident S) (clk : List Bool) : Prop :=
  ∀ start, x.m.init_state start →
    ∀ tr₁ tr₂ s₁ s₂,
      start -[tr₁, x]*> s₁ → x.ValidInputs clk tr₁ → x.ClockIs tr₁ clk →
      start -[tr₂, x]*> s₂ → x.ValidInputs clk tr₂ → x.ClockIs tr₂ clk →
    x.SameLatestInputs clk tr₁ tr₂ →
    ∃ s₁' s₂',
      start -[tr₁, x]*> s₁' ∧
      start -[tr₂, x]*> s₂' ∧
    ∀ p, p ∈ x.selectedOutputs →
      ∀ w₁ w₂ : List p.element, ∀ so₁ so₂,
      s₁' -[IOEvent.output p.port ⟨List p.element, w₁⟩, x]-> so₁ →
        p.timing.Stable clk w₁ ∧
        (s₂' -[IOEvent.output p.port ⟨List p.element, w₂⟩, x]-> so₂ →
          p.timing.Stable clk w₂ ∧ p.timing.observe clk w₁ = p.timing.observe clk w₂)

theorem StrongValidity_imp_WeakValidity (x : Interface Ident S) (clk : List Bool)
  : x.StrongValidity clk → x.WeakValidity clk := by
  unfold WeakValidity StrongValidity
  intro Hsv iS HiS tr s Hreach Hcs Hvi
  specialize Hsv iS HiS tr tr s s
    Hreach Hcs Hvi Hreach Hcs Hvi
  obtain ⟨fs, _, Hfr, _, Hout⟩ := Hsv (by grind only [SameLatestInputs_Valid_refl])
  exists fs
  refine ⟨Hfr, ?_⟩
  intro p so w Hp Hso
  specialize Hout p Hp w w so so Hso
  grind only

/-- A valid write can be replaced by any valid waveform with the same cycle values. -/
def UnstableDataIndependent (x : Interface Ident S) (clk : List Bool) : Prop :=
  ∀ start, x.m.init_state start → ∀ tr s, start -[tr, x]*> s → x.ClockIs tr clk →
    ∀ p ∈ x.selectedInputs, ∀ a b : List p.element,
    lastInput? tr p.port = some ⟨List p.element, a⟩ →
    p.timing.Stable clk a → p.timing.Stable clk b →
    p.timing.observe clk a = p.timing.observe clk b →
    ∃ tr' s', start -[tr', x]*> s' ∧ x.ClockIs tr' clk ∧
      lastInput? tr' p.port = some ⟨List p.element, b⟩ ∧
      ∀ q ∈ x.selectedInputs, q ≠ p → lastInput? tr q.port = lastInput? tr' q.port

/-- A valid write can be replaced by any valid waveform with the same cycle values, and keep the same output.
Implied by `StrongValidity ∧ UnstableDataIndependent`. -/
def WaveformIndependent (x : Interface Ident S) (clk : List Bool) : Prop :=
  ∀ start, x.m.init_state start →
    ∀ tr₁ s₁, start -[tr₁, x]*> s₁ → x.ClockIs tr₁ clk →
      ∀ w : x.InputSet, w.ValidateTrace clk tr₁ →
      ∃ s₁' tr₂ s₂,
        start -[tr₁, x]*> s₁' ∧
        start -[tr₂, x]*> s₂ ∧ x.ClockIs tr₂ clk ∧ w.ValidateTraceExact clk tr₂ ∧
        ∀ p, p ∈ x.selectedOutputs →
        ∀ w₁ w₂ : List p.element, ∀ so₁ so₂,
          s₁' -[IOEvent.output p.port ⟨List p.element, w₁⟩, x]-> so₁ →
          p.timing.Stable clk w₁ ∧
          (s₂ -[IOEvent.output p.port ⟨List p.element, w₂⟩, x]-> so₂ →
            p.timing.Stable clk w₂ ∧ p.timing.observe clk w₁ = p.timing.observe clk w₂)

omit [Inhabited Ident] in
theorem SV_UDI_imp_WI (x : Interface Ident S) (clk : List Bool)
  : x.StrongValidity clk → x.UnstableDataIndependent clk → x.WaveformIndependent clk
  := by
  intro Hsv Hudi start Hinit tr₁ s₁ Hreach₁ Hclk₁ w Hw
  -- Keep the target fixed: each intermediate trace still validates against it.
  -- The induction additionally matches the target's raw data on the processed ports.
  have replaceInputs (ports : List (CyclePort InputRequirement))
      (Hports : ∀ p ∈ ports, p ∈ x.selectedInputs) :
      ∃ tr s, start -[tr, x]*> s ∧ x.ClockIs tr clk ∧ w.ValidateTrace clk tr ∧
        ∀ p ∈ ports, lastInput? tr ⟨.top, p.port⟩ = w.inputs.find? p.port := by
    induction ports with
    | nil =>
      exists tr₁, s₁
      simp [Hreach₁, Hclk₁, Hw]
    | cons p ports ih =>
      have Hp : p ∈ x.selectedInputs := Hports p (by simp)
      obtain ⟨tr, s, Hreach, Hclk, Hv, Hmatched⟩ := ih (by grind only [= List.mem_cons])
      rcases Hv p Hp with ⟨Ha, Hb⟩ | ⟨a, b, Ha, Hb, HstableA, HstableB, Hobs⟩
      · refine ⟨tr, s, Hreach, Hclk, Hv, ?_⟩
        grind only [= List.mem_cons]
      · obtain ⟨tr', s', Hreach', Hclk', Hlast, Hother⟩ :=
          Hudi start Hinit tr s Hreach Hclk p Hp a b Ha HstableA HstableB Hobs
        refine ⟨tr', s', Hreach', Hclk', ?_, ?_⟩
        · intro q Hq
          by_cases h : q = p
          · subst q
            grind only
          · rw [← Hother q Hq h]
            apply Hv q Hq
        · intro q Hq
          by_cases h : q = p
          · subst q
            rw [Hlast, Hb]
          · have Hselected := Hports q Hq
            rw [← Hother q Hselected h]
            apply Hmatched q (by simpa [h] using Hq)
  obtain ⟨tr₂, s₂, Hreach₂, Hclk₂, _, Hmatched⟩ :=
    replaceInputs x.selectedInputs (by simp)
  have Hinputs : x.ValidInputs clk tr₁ ∧ x.ValidInputs clk tr₂ ∧
      x.SameLatestInputs clk tr₁ tr₂ := by
    unfold ValidInputs SameLatestInputs
    refine ⟨?_, ?_, ?_⟩ <;> intro p Hp <;>
      have Hlast := Hmatched p Hp <;>
      rcases Hw p Hp with ⟨Ha, Hb⟩ | ⟨a, b, Ha, Hb, Hsa, Hsb, Hobs⟩ <;>
      grind only
  obtain ⟨Hv₁, Hv₂, Hsame⟩ := Hinputs
  have Hexact : w.ValidateTraceExact clk tr₂ := ⟨Hv₂, Hmatched⟩
  obtain ⟨s₁', s₂', Hreach₁', Hreach₂', Houtputs⟩ :=
    Hsv start Hinit tr₁ tr₂ s₁ s₂ Hreach₁ Hv₁ Hclk₁ Hreach₂ Hv₂ Hclk₂ Hsame
  exact ⟨s₁', tr₂, s₂', Hreach₁', Hreach₂', Hclk₂, Hexact, Houtputs⟩

end Interface

/-== PART FIVE: the two constructions and their port rules ==-/
/- The two constructions -/

/-- Combine two interfaces with atomic clock delivery. The shared input reuses the left
clock's name and both sides advance their clocks at once
(and are incapable of advancing if either disagrees) -/
def Interface.clockedProduct {S₁ S₂ : Type _}
    (x₁ : Interface Ident S₁) (x₂ : Interface Ident S₂) (h : Disjoint x₁.m x₂.m) :
    Interface Ident (S₁ × S₂) := by
  -- The actual module

  refine { m := atomicMergeProduct x₁.m x₂.m x₁.clock x₂.clock (getIO_elim_type x₁.clock_type) (getIO_elim_type x₂.clock_type)
           clock := x₁.clock
           selectedInputs := x₁.selectedInputs ++ x₂.selectedInputs
           selectedOutputs := x₁.selectedOutputs ++ x₂.selectedOutputs
           inputs_unique := ?_
           inputs_valid := ?_
           outputs_unique := ?_
           outputs_valid := ?_
           clock_valid := ?_
           clock_type := ?_}
  · rw [List.map_append, List.nodup_append]
    split_ands
    apply x₁.inputs_unique
    apply x₂.inputs_unique

    intro a Ha b Hb He
    have ⟨p, Hp, Hap⟩ := List.mem_map.mp Ha
    apply (AssocList.disjoint_keys_contains h.inputs_disjoint (key := p.port))
            (x₁.inputs_valid p Hp).1
    have ⟨q, Hq, Haq⟩ := List.mem_map.mp Hb
    rw [Hap, He, ←Haq, (x₂.inputs_valid q Hq).1]
  · rw [List.map_append, List.nodup_append]
    split_ands
    apply x₁.outputs_unique
    apply x₂.outputs_unique

    intro a Ha b Hb He
    have ⟨p, Hp, Hap⟩ := List.mem_map.mp Ha
    apply (AssocList.disjoint_keys_contains h.outputs_disjoint (key := p.port))
            (x₁.outputs_valid p Hp).1
    have ⟨q, Hq, Haq⟩ := List.mem_map.mp Hb
    rw [Hap, He, ←Haq, (x₂.outputs_valid q Hq).1]
  · intro p Hp
    have H1 := x₁.inputs_valid
    have H2 := x₂.inputs_valid
    have H3 := x₁.clock_valid
    have H4 := x₂.clock_valid
    have H5 := x₁.clock_present
    have H6 := x₂.clock_present
    have H7 := x₂.clock_not_mem_other_inputs x₁ (AssocList.disjoint_keys_symm h.inputs_disjoint)
    have H8 := x₁.clock_not_mem_other_inputs x₂ h.inputs_disjoint
    rw [List.mem_append] at Hp
    cases Hp
    · apply atomicMergeProduct_input_valid_left
    <;> grind only [= List.mem_map]
    · apply atomicMergeProduct_input_valid_right h.inputs_disjoint
    <;> grind only [= List.mem_map]
  · intro p Hp
    have H1 := x₁.outputs_valid
    have H2 := x₂.outputs_valid
    rw [List.mem_append] at Hp
    cases Hp
    · apply atomicMergeProduct_output_valid_left
    <;> grind only [= List.mem_map]
    · apply atomicMergeProduct_output_valid_right h.outputs_disjoint
    <;> grind only [= List.mem_map]
  · have H1 := x₁.clock_valid
    have H2 := x₁.clock_not_mem_other_inputs x₂ h.inputs_disjoint
    grind only [= List.map_append, = List.mem_append]
  · grind only [atomicMergeProduct, PortMap.getIO, !AssocList.find?_cons_eq, Option.getD_some]

/-- Shorthand definition of the double-wrapped, joined product. -/
abbrev product_constructed {S₁ S₂ : Type}
    (x₁ : Interface Ident S₁) (x₂ : Interface Ident S₂) : Module Ident ((S₁ × List Bool) × (S₂ × List Bool)) :=
  atomicMergeProduct (V := List Bool) (x₁.construct_module) (x₂.construct_module) x₁.clock x₂.clock
    (by simp only [Interface.construct_module, add_clock_input, AssocList.find?_cons_eq, Option.elim_some])
    (by simp only [Interface.construct_module, add_clock_input, AssocList.find?_cons_eq, Option.elim_some])

/-- The right clock port is erased on the merge and never re-added: it is no
input of the joined product. -/
private theorem product_constructed_input_find?_clock₂_none {S₁ S₂ : Type}
    (x₁ : Interface Ident S₁) (x₂ : Interface Ident S₂) (hDisjoint : Disjoint x₁.m x₂.m) :
    (product_constructed x₁ x₂).inputs.find? (⟨.top, x₂.clock⟩ : InternalPort Ident) = none := by
  have hne : (⟨.top, x₁.clock⟩ : InternalPort Ident) ≠ (⟨.top, x₂.clock⟩ : InternalPort Ident) :=
    disjoint_alt_iff.mp hDisjoint.inputs_disjoint _ x₁.clock_present _ x₂.clock_present
  dsimp only [product_constructed, atomicMergeProduct]
  rw [AssocList.find?_cons_neq hne, AssocList.find?_eraseAll_eq]

/-- Likewise for the clocked product: the shared clock lives at `x₁.clock`, the
right clock was erased. -/
private theorem construct_clockedProduct_input_find?_clock₂_none {S₁ S₂ : Type}
    (x₁ : Interface Ident S₁) (x₂ : Interface Ident S₂) (hDisjoint : Disjoint x₁.m x₂.m) :
    ((x₁.clockedProduct x₂ hDisjoint).construct_module.inputs).find?
        (⟨.top, x₂.clock⟩ : InternalPort Ident) = none := by
  have hne : (⟨.top, x₁.clock⟩ : InternalPort Ident) ≠ (⟨.top, x₂.clock⟩ : InternalPort Ident) :=
    disjoint_alt_iff.mp hDisjoint.inputs_disjoint _ x₁.clock_present _ x₂.clock_present
  have hsel : ∀ r ∈ (x₁.selectedInputs ++ x₂.selectedInputs).attach,
      (⟨.top, r.val.port⟩ : InternalPort Ident) ≠ (⟨.top, x₂.clock⟩ : InternalPort Ident) := by
    intro r _ hcon
    simp only [InternalPort.mk.injEq, true_and] at hcon
    rcases List.mem_append.mp r.property with hq | hq
    · exact (Interface.clock_not_mem_other_inputs x₂ x₁
        (AssocList.disjoint_keys_symm hDisjoint.inputs_disjoint)) (List.mem_map.mpr ⟨r.val, hq, hcon⟩)
    · exact x₂.clock_valid (List.mem_map.mpr ⟨r.val, hq, hcon⟩)
  dsimp only [Interface.construct_module, add_clock_input, Interface.clockedProduct,
    atomicMergeProduct, Interface.mInputs]
  rw [AssocList.find?_cons_neq hne, AssocList.find?_eraseAll_neq (Ne.symm hne),
    find?_foldl_replace_notMem _ _ _ _ hsel, AssocList.find?_mapVal,
    AssocList.find?_cons_neq hne, AssocList.find?_eraseAll_eq]
  simp only [Option.map_none]

section PortRules
variable {S₁ S₂ : Type} (x₁ : Interface Ident S₁) (x₂ : Interface Ident S₂)

variable (hDisjoint : Disjoint x₁.m x₂.m)

/- Port rules, `find?` form -/

/-- Input rule of `construct_module` at a selected input port. -/
private theorem construct_module_input_find?_selected (x : Interface Ident S)
    (p : CyclePort InputRequirement) (hp : p ∈ x.selectedInputs) :
    (x.construct_module).inputs.find? (⟨.top, p.port⟩ : InternalPort Ident)
      = some ⟨Cycles p.element, fun s d t =>
        (x.rawInputRule p hp) s.1 (p.timing.canonical s.2 d) t.1 ∧ s.2 = t.2⟩ := by
  have hc : (⟨.top, p.port⟩ : InternalPort Ident) ≠ (⟨.top, x.clock⟩ : InternalPort Ident) := by
    intro hcon
    simp only [InternalPort.mk.injEq, true_and] at hcon
    exact x.clock_valid (List.mem_map.mpr ⟨p, hp, hcon⟩)
  dsimp [Interface.construct_module, add_clock_input]
  rw [AssocList.find?_cons_neq (Ne.symm hc), AssocList.find?_eraseAll_neq hc]
  rw [find?_foldl_replace_selected x.selectedInputs _
    (fun r => (⟨.top, r.port⟩ : InternalPort Ident)) _ hp (nodup_map_top x.inputs_unique)
    (by rw [AssocList.contains_mapval]; exact (x.inputs_valid p hp).1)]

/-- Input rule of `construct_module` away from the clock and the selected inputs. -/
private theorem construct_module_input_find?_raw (x : Interface Ident S) (key : InternalPort Ident)
    (hc : key ≠ (⟨.top, x.clock⟩ : InternalPort Ident))
    (hsel : key ∉ x.selectedInputs.map (·.port)) :
    (x.construct_module).inputs.find? key
      = (x.mInputs.find? key).map (Module.liftL (S' := List Bool)) := by
  dsimp [Interface.construct_module, add_clock_input]
  rw [AssocList.find?_cons_neq (Ne.symm hc), AssocList.find?_eraseAll_neq hc,
    find?_foldl_replace_notMem x.selectedInputs.attach _ _ _ (by
      intro q hq hcon
      exact hsel (List.mem_map.mpr ⟨q.val, q.property, hcon⟩))]
  simp only [AssocList.find?_mapVal]

/-- Output rule of `construct_module` at a selected output port. -/
private theorem construct_module_output_find?_selected (x : Interface Ident S)
    (p : CyclePort OutputGuarantee) (hp : p ∈ x.selectedOutputs) :
    (x.construct_module).outputs.find? (⟨.top, p.port⟩ : InternalPort Ident)
      = some ⟨Cycles p.element, fun s d t =>
        ∃ raw, (x.rawOutputRule p hp) s.1 raw t.1 ∧ s.2 = t.2 ∧ p.timing.observe s.2 raw = d⟩ := by
  dsimp [Interface.construct_module]
  rw [find?_foldl_replace_selected x.selectedOutputs _
    (fun r => (⟨.top, r.port⟩ : InternalPort Ident)) _ hp (nodup_map_top x.outputs_unique)
    (by rw [AssocList.contains_mapval]; exact (x.outputs_valid p hp).1)]

/-- Output rule of `construct_module` away from the selected outputs. -/
private theorem construct_module_output_find?_raw (x : Interface Ident S) (key : InternalPort Ident)
    (hsel : key ∉ x.selectedOutputs.map (·.port)) :
    (x.construct_module).outputs.find? key
      = (x.mOutputs.find? key).map (Module.liftL (S' := List Bool)) := by
  dsimp [Interface.construct_module]
  rw [find?_foldl_replace_notMem x.selectedOutputs.attach _ _ _ (by
    intro q hq hcon
    exact hsel (List.mem_map.mpr ⟨q.val, q.property, hcon⟩))]
  simp only [AssocList.find?_mapVal]

private theorem product_constructed_input_find?_sel_left
    (hDisjoint : Disjoint x₁.m x₂.m) (p : CyclePort InputRequirement) (hp : p ∈ x₁.selectedInputs) :
    (product_constructed x₁ x₂).inputs.find? (⟨.top, p.port⟩ : InternalPort Ident)
      = some (Module.liftL ⟨Cycles p.element, fun s d t => (x₁.rawInputRule p hp) s.1
          (p.timing.canonical s.2 d) t.1 ∧
        s.2 = t.2⟩) := by
  have hcL : (⟨.top, p.port⟩ : InternalPort Ident) ≠ (⟨.top, x₁.clock⟩ : InternalPort Ident) := by
    intro hcon
    simp only [InternalPort.mk.injEq, true_and] at hcon
    exact x₁.clock_valid (List.mem_map.mpr ⟨p, hp, hcon⟩)
  have hcR : (⟨.top, p.port⟩ : InternalPort Ident) ≠ (⟨.top, x₂.clock⟩ : InternalPort Ident) := by
    intro hcon
    simp only [InternalPort.mk.injEq, true_and] at hcon
    exact AssocList.disjoint_keys_contains hDisjoint.inputs_disjoint (hcon ▸ (x₁.inputs_valid p hp).1)
      x₂.clock_present
  obtain ⟨r, hr⟩ := AssocList.contains_find?_iff.mpr (x₁.inputs_valid p hp).1
  dsimp [product_constructed, atomicMergeProduct]
  rw [AssocList.find?_cons_neq (Ne.symm hcL), AssocList.find?_eraseAll_neq hcR,
    AssocList.find?_eraseAll_neq hcL]
  simp only [Module.product, AssocList.find?_append', AssocList.append_eq_hAppend, AssocList.find?_mapVal]
  rw [construct_module_input_find?_selected x₁ p hp,
    construct_module_input_find?_raw x₂ _ hcR (by
      intro hcon
      obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hcon
      simp only [InternalPort.mk.injEq, true_and] at hqeq
      exact AssocList.disjoint_keys_contains (AssocList.disjoint_keys_symm hDisjoint.inputs_disjoint)
        (hqeq ▸ (x₂.inputs_valid q hq).1) ((x₁.inputs_valid p hp).1))]
  have h₂none : (x₂.mInputs.find? (⟨.top, p.port⟩ : InternalPort Ident)) = none :=
    AssocList.disjoint_keys_find_some hDisjoint.inputs_disjoint hr
  rw [h₂none]
  simp only [Option.map_none, Option.some_or, Option.map_some]

private theorem product_constructed_input_find?_sel_right
    (hDisjoint : Disjoint x₁.m x₂.m) (p : CyclePort InputRequirement) (hp : p ∈ x₂.selectedInputs) :
    (product_constructed x₁ x₂).inputs.find? (⟨.top, p.port⟩ : InternalPort Ident)
      = some (Module.liftR ⟨Cycles p.element, fun s d t => (x₂.rawInputRule p hp) s.1
          (p.timing.canonical s.2 d) t.1 ∧ s.2 = t.2⟩) := by
  have hcL : (⟨.top, p.port⟩ : InternalPort Ident) ≠ (⟨.top, x₁.clock⟩ : InternalPort Ident) := by
    intro hcon
    simp only [InternalPort.mk.injEq, true_and] at hcon
    exact AssocList.disjoint_keys_contains (AssocList.disjoint_keys_symm hDisjoint.inputs_disjoint)
      (hcon ▸ (x₂.inputs_valid p hp).1) x₁.clock_present
  have hcR : (⟨.top, p.port⟩ : InternalPort Ident) ≠ (⟨.top, x₂.clock⟩ : InternalPort Ident) := by
    intro hcon
    simp only [InternalPort.mk.injEq, true_and] at hcon
    exact x₂.clock_valid (List.mem_map.mpr ⟨p, hp, hcon⟩)
  obtain ⟨r, hr⟩ := AssocList.contains_find?_iff.mpr (x₂.inputs_valid p hp).1
  dsimp [product_constructed, atomicMergeProduct]
  rw [AssocList.find?_cons_neq (Ne.symm hcL), AssocList.find?_eraseAll_neq hcR,
    AssocList.find?_eraseAll_neq hcL]
  simp only [Module.product, AssocList.find?_append', AssocList.append_eq_hAppend, AssocList.find?_mapVal]
  rw [construct_module_input_find?_raw x₁ _ hcL (by
      intro hcon
      obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hcon
      simp only [InternalPort.mk.injEq, true_and] at hqeq
      exact AssocList.disjoint_keys_contains hDisjoint.inputs_disjoint
        (hqeq ▸ (x₁.inputs_valid q hq).1) ((x₂.inputs_valid p hp).1)),
    construct_module_input_find?_selected x₂ p hp]
  have h₁none : (x₁.mInputs.find? (⟨.top, p.port⟩ : InternalPort Ident)) = none :=
    AssocList.disjoint_keys_find_some (AssocList.disjoint_keys_symm hDisjoint.inputs_disjoint) hr
  rw [h₁none]
  simp only [Option.map_none, Option.none_or, Option.map_some]

private theorem construct_clockedProduct_input_find?_selected
    (p : CyclePort InputRequirement)
    (hp : p ∈ (x₁.clockedProduct x₂ hDisjoint).selectedInputs) :
    ((x₁.clockedProduct x₂ hDisjoint).construct_module).inputs.find?
        (⟨.top, p.port⟩ : InternalPort Ident)
      = some ⟨Cycles p.element, fun s d t =>
        (x₁.clockedProduct x₂ hDisjoint).rawInputRule p hp s.1 (p.timing.canonical s.2 d) t.1 ∧
          s.2 = t.2⟩ := by
  have hpsplit : p ∈ x₁.selectedInputs ∨ p ∈ x₂.selectedInputs := List.mem_append.mp hp
  have hc : (⟨.top, p.port⟩ : InternalPort Ident) ≠ (⟨.top, x₁.clock⟩ : InternalPort Ident) := by
    rcases hpsplit with h | h
    · intro hcon
      simp only [InternalPort.mk.injEq, true_and] at hcon
      exact x₁.clock_valid (List.mem_map.mpr ⟨p, h, hcon⟩)
    · intro hcon
      simp only [InternalPort.mk.injEq, true_and] at hcon
      exact x₁.clock_not_mem_other_inputs x₂ hDisjoint.inputs_disjoint
        (List.mem_map.mpr ⟨p, h, hcon⟩)
  have hneR : (⟨.top, p.port⟩ : InternalPort Ident) ≠ (⟨.top, x₂.clock⟩ : InternalPort Ident) := by
    rcases hpsplit with h | h
    · intro hcon
      simp only [InternalPort.mk.injEq, true_and] at hcon
      exact AssocList.disjoint_keys_contains hDisjoint.inputs_disjoint (hcon ▸ (x₁.inputs_valid p h).1)
        x₂.clock_present
    · intro hcon
      simp only [InternalPort.mk.injEq, true_and] at hcon
      exact x₂.clock_valid (List.mem_map.mpr ⟨p, h, hcon⟩)
  dsimp [Interface.clockedProduct, Interface.mInputs, Interface.construct_module, add_clock_input]
  rw [AssocList.find?_cons_neq (Ne.symm hc), AssocList.find?_eraseAll_neq hc]
  rw [find?_foldl_replace_selected (x₁.selectedInputs ++ x₂.selectedInputs) _
    (fun r => (⟨.top, r.port⟩ : InternalPort Ident)) _ hp
    (nodup_map_top (x₁.clockedProduct x₂ hDisjoint).inputs_unique)
    (by
      rw [AssocList.contains_mapval]
      dsimp only [atomicMergeProduct, Module.product]
      rw [←AssocList.contains_find?_isSome_iff, AssocList.find?_cons_neq (Ne.symm hc),
        AssocList.find?_eraseAll_neq hneR, AssocList.find?_eraseAll_neq hc,
        AssocList.contains_find?_isSome_iff, AssocList.append_eq_hAppend,
        AssocList.contains_append, AssocList.contains_mapval, AssocList.contains_mapval]
      rcases hpsplit with h | h
      · rw [(x₁.inputs_valid p h).1, Bool.true_or]
      · rw [(x₂.inputs_valid p h).1, Bool.or_true])]

private theorem construct_clockedProduct_output_find?_selected
    (p : CyclePort OutputGuarantee)
    (hp : p ∈ (x₁.clockedProduct x₂ hDisjoint).selectedOutputs) :
    ((x₁.clockedProduct x₂ hDisjoint).construct_module).outputs.find?
        (⟨.top, p.port⟩ : InternalPort Ident)
      = some ⟨Cycles p.element, fun s d t =>
        ∃ raw, (x₁.clockedProduct x₂ hDisjoint).rawOutputRule p hp s.1 raw t.1 ∧ s.2 = t.2 ∧
          p.timing.observe s.2 raw = d⟩ := by
  have hpsplit : p ∈ x₁.selectedOutputs ∨ p ∈ x₂.selectedOutputs := List.mem_append.mp hp
  dsimp [Interface.clockedProduct, Interface.mOutputs, Interface.construct_module]
  rw [find?_foldl_replace_selected (x₁.selectedOutputs ++ x₂.selectedOutputs) _
    (fun r => (⟨.top, r.port⟩ : InternalPort Ident)) _ hp
    (nodup_map_top (x₁.clockedProduct x₂ hDisjoint).outputs_unique)
    (by
      rw [AssocList.contains_mapval]
      dsimp only [atomicMergeProduct, Module.product]
      rw [AssocList.append_eq_hAppend, AssocList.contains_append,
        AssocList.contains_mapval, AssocList.contains_mapval]
      rcases hpsplit with h | h
      · rw [(x₁.outputs_valid p h).1, Bool.true_or]
      · rw [(x₂.outputs_valid p h).1, Bool.or_true])]

private theorem product_constructed_output_find?_sel_left
    (p : CyclePort OutputGuarantee) (hp : p ∈ x₁.selectedOutputs) :
    (product_constructed x₁ x₂).outputs.find? (⟨.top, p.port⟩ : InternalPort Ident)
      = some (Module.liftL ⟨Cycles p.element, fun s d t => ∃ raw, (x₁.rawOutputRule p hp) s.1 raw t.1 ∧
        s.2 = t.2 ∧ p.timing.observe s.2 raw = d⟩) := by
  dsimp [product_constructed, atomicMergeProduct]
  simp only [Module.product, AssocList.find?_append', AssocList.append_eq_hAppend, AssocList.find?_mapVal]
  rw [construct_module_output_find?_selected x₁ p hp]
  simp only [Option.map_some, Option.some_or]

private theorem product_constructed_output_find?_sel_right
    (hDisjoint : Disjoint x₁.m x₂.m) (p : CyclePort OutputGuarantee) (hp : p ∈ x₂.selectedOutputs) :
    (product_constructed x₁ x₂).outputs.find? (⟨.top, p.port⟩ : InternalPort Ident)
      = some (Module.liftR ⟨Cycles p.element, fun s d t => ∃ raw, (x₂.rawOutputRule p hp) s.1 raw t.1 ∧
        s.2 = t.2 ∧ p.timing.observe s.2 raw = d⟩) := by
  obtain ⟨r, hr⟩ := AssocList.contains_find?_iff.mpr (x₂.outputs_valid p hp).1
  dsimp [product_constructed, atomicMergeProduct]
  simp only [Module.product, AssocList.find?_append', AssocList.append_eq_hAppend, AssocList.find?_mapVal]
  rw [construct_module_output_find?_raw x₁ _ (by
      intro hcon
      obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hcon
      simp only [InternalPort.mk.injEq, true_and] at hqeq
      exact AssocList.disjoint_keys_contains (AssocList.disjoint_keys_symm hDisjoint.outputs_disjoint)
        ((x₂.outputs_valid p hp).1) (hqeq ▸ (x₁.outputs_valid q hq).1)),
    construct_module_output_find?_selected x₂ p hp]
  have h₁none : (x₁.mOutputs.find? (⟨.top, p.port⟩ : InternalPort Ident)) = none :=
    AssocList.disjoint_keys_find_some (AssocList.disjoint_keys_symm hDisjoint.outputs_disjoint) hr
  rw [h₁none]
  simp only [Option.map_none, Option.none_or, Option.map_some]

/- Input side, `getIO` form -/
/- We add a `getIO` version of some of the lemmas above, because that way we don't need to do any `by`s in the full proof. -/

private theorem product_constructed_input_left
    (hDisjoint : Disjoint x₁.m x₂.m) (p : CyclePort InputRequirement) (hp : p ∈ x₁.selectedInputs) :
    (product_constructed x₁ x₂).inputs.getIO p.port =
      Module.liftL ⟨Cycles p.element, fun s d t => (x₁.rawInputRule p hp) s.1
          (p.timing.canonical s.2 d) t.1 ∧ s.2 = t.2⟩ :=
  PortMap.getIO_some _ _ _
    (product_constructed_input_find?_sel_left x₁ x₂ hDisjoint p hp)

private theorem construct_clockedProduct_input_left
    (p : CyclePort InputRequirement) (hp : p ∈ x₁.selectedInputs) :
    ((x₁.clockedProduct x₂ hDisjoint).construct_module).inputs.getIO p.port =
      ⟨Cycles p.element, fun s d t =>
        (x₁.rawInputRule p hp) s.1.1 (p.timing.canonical s.2 d) t.1.1 ∧ s.1.2 = t.1.2 ∧ s.2 = t.2⟩ := by
  have hcp : p ∈ (x₁.clockedProduct x₂ hDisjoint).selectedInputs := by
    dsimp [Interface.clockedProduct]
    exact List.mem_append.mpr (Or.inl hp)
  apply PortMap.getIO_some
  rw [construct_clockedProduct_input_find?_selected x₁ x₂ hDisjoint p hcp]
  simp only [Option.some.injEq, Sigma.mk.injEq]
  refine ⟨by trivial, heq_of_eq ?_⟩
  funext s d t
  -- Both `rawInputRule`s execute their `getIO`; the clockedProduct's `getIO` at a selected
  -- input is the liftL-wrapped native rule, so both sides reduce to the same execution (the
  -- two data casts transport along defeq types, hence agree by proof irrelevance).
  simp only [Interface.rawInputRule]
  have hAB : ((x₁.clockedProduct x₂ hDisjoint).mInputs.getIO (⟨.top, p.port⟩ : InternalPort Ident))
      = Module.liftL (x₁.mInputs.getIO (⟨.top, p.port⟩ : InternalPort Ident)) := by
    obtain ⟨r, Hx⟩ := AssocList.contains_find?_iff.mpr (x₁.inputs_valid p hp).1
    have hcL : (⟨.top, p.port⟩ : InternalPort Ident) ≠ (⟨.top, x₁.clock⟩ : InternalPort Ident) := by
      intro hcon
      simp only [InternalPort.mk.injEq, true_and] at hcon
      exact x₁.clock_valid (List.mem_map.mpr ⟨p, hp, hcon⟩)
    have hcR : (⟨.top, p.port⟩ : InternalPort Ident) ≠ (⟨.top, x₂.clock⟩ : InternalPort Ident) := by
      intro hcon
      simp only [InternalPort.mk.injEq, true_and] at hcon
      exact AssocList.disjoint_keys_contains hDisjoint.inputs_disjoint (hcon ▸ (x₁.inputs_valid p hp).1)
        x₂.clock_present
    dsimp only [Interface.clockedProduct, Interface.mInputs]
    rw [PortMap.getIO, atomicMergeProduct_inputs_find?_of_ne hcL hcR]
    simp only [Module.product]
    rw [liftedProduct_find?_left _ _ _ (x₁.inputs_valid p hp).1, Hx, Option.map_some,
      Option.getD_some, PortMap.getIO_some _ _ _ Hx]
  have hfst : ((x₁.clockedProduct x₂ hDisjoint).mInputs.getIO
        (⟨.top, p.port⟩ : InternalPort Ident)).fst
      = (x₁.mInputs.getIO (⟨.top, p.port⟩ : InternalPort Ident)).fst := PortMap.cast_first hAB
  have hexec : ∀ w : ((x₁.clockedProduct x₂ hDisjoint).mInputs.getIO
        (⟨.top, p.port⟩ : InternalPort Ident)).fst,
      ((x₁.clockedProduct x₂ hDisjoint).mInputs.getIO (⟨.top, p.port⟩ : InternalPort Ident)).2 s.1 w t.1 ↔
        (x₁.mInputs.getIO (⟨.top, p.port⟩ : InternalPort Ident)).2 s.1.1
            (cast hfst w) t.1.1 ∧ s.1.2 = t.1.2 := by
    intro w
    rw [PortMap.rw_rule_execution (s := s.1) (s' := t.1) (v := w) hAB]
    exact Iff.rfl
  simp only [hexec]
  simp only [cast_cast, and_assoc]

private theorem product_constructed_input_right
    (hDisjoint : Disjoint x₁.m x₂.m) (p : CyclePort InputRequirement) (hp : p ∈ x₂.selectedInputs)
  : (product_constructed x₁ x₂).inputs.getIO p.port =
      Module.liftR ⟨Cycles p.element, fun s d t => (x₂.rawInputRule p hp) s.1
          (p.timing.canonical s.2 d) t.1 ∧ s.2 = t.2⟩
  := PortMap.getIO_some _ _ _
    (product_constructed_input_find?_sel_right x₁ x₂ hDisjoint p hp)

private theorem construct_clockedProduct_input_right
    (p : CyclePort InputRequirement) (hp : p ∈ x₂.selectedInputs) :
    ((x₁.clockedProduct x₂ hDisjoint).construct_module).inputs.getIO p.port =
      ⟨Cycles p.element, fun s d t =>
        (x₂.rawInputRule p hp) s.1.2 (p.timing.canonical s.2 d) t.1.2 ∧ s.1.1 = t.1.1 ∧ s.2 = t.2⟩ := by
  have hcp : p ∈ (x₁.clockedProduct x₂ hDisjoint).selectedInputs := by
    dsimp [Interface.clockedProduct]
    exact List.mem_append.mpr (Or.inr hp)
  apply PortMap.getIO_some
  rw [construct_clockedProduct_input_find?_selected x₁ x₂ hDisjoint p hcp]
  simp only [Option.some.injEq, Sigma.mk.injEq]
  refine ⟨by trivial, heq_of_eq ?_⟩
  funext s d t
  -- As above, with the liftR-wrapped native rule of `x₂`.
  simp only [Interface.rawInputRule]
  have hAB : ((x₁.clockedProduct x₂ hDisjoint).mInputs.getIO (⟨.top, p.port⟩ : InternalPort Ident))
      = Module.liftR (x₂.mInputs.getIO (⟨.top, p.port⟩ : InternalPort Ident)) := by
    obtain ⟨r, Hx⟩ := AssocList.contains_find?_iff.mpr (x₂.inputs_valid p hp).1
    have hcL : (⟨.top, p.port⟩ : InternalPort Ident) ≠ (⟨.top, x₁.clock⟩ : InternalPort Ident) := by
      intro hcon
      simp only [InternalPort.mk.injEq, true_and] at hcon
      exact AssocList.disjoint_keys_contains (AssocList.disjoint_keys_symm hDisjoint.inputs_disjoint)
        (hcon ▸ (x₂.inputs_valid p hp).1) x₁.clock_present
    have hcR : (⟨.top, p.port⟩ : InternalPort Ident) ≠ (⟨.top, x₂.clock⟩ : InternalPort Ident) := by
      intro hcon
      simp only [InternalPort.mk.injEq, true_and] at hcon
      exact x₂.clock_valid (List.mem_map.mpr ⟨p, hp, hcon⟩)
    dsimp only [Interface.clockedProduct, Interface.mInputs]
    rw [PortMap.getIO, atomicMergeProduct_inputs_find?_of_ne hcL hcR]
    simp only [Module.product]
    rw [liftedProduct_find?_right _ _ _ hDisjoint.inputs_disjoint (x₂.inputs_valid p hp).1, Hx,
      Option.map_some, Option.getD_some, PortMap.getIO_some _ _ _ Hx]
  have hfst : ((x₁.clockedProduct x₂ hDisjoint).mInputs.getIO
        (⟨.top, p.port⟩ : InternalPort Ident)).fst
      = (x₂.mInputs.getIO (⟨.top, p.port⟩ : InternalPort Ident)).fst := PortMap.cast_first hAB
  have hexec : ∀ w : ((x₁.clockedProduct x₂ hDisjoint).mInputs.getIO
        (⟨.top, p.port⟩ : InternalPort Ident)).fst,
      ((x₁.clockedProduct x₂ hDisjoint).mInputs.getIO (⟨.top, p.port⟩ : InternalPort Ident)).2 s.1 w t.1 ↔
        (x₂.mInputs.getIO (⟨.top, p.port⟩ : InternalPort Ident)).2 s.1.2
            (cast hfst w) t.1.2 ∧ s.1.1 = t.1.1 := by
    intro w
    rw [PortMap.rw_rule_execution (s := s.1) (s' := t.1) (v := w) hAB]
    exact Iff.rfl
  simp only [hexec]
  simp only [cast_cast, and_assoc]

private theorem product_constructed_input_clock
  : (product_constructed x₁ x₂).inputs.getIO x₁.clock = ⟨List Bool, fun s v t =>
    s.1.2 <<: v ∧ t.1.2 = v ∧
    s.2.2 <<: v ∧ t.2.2 = v ∧
    (x₁.mInputs.find? ⟨.top, x₁.clock⟩).attach.elim (s.1.1 = t.1.1) (fun r =>
      r.val.2 s.1.1 (cast (Interface.clock_rule_type x₁ r.prop) v) t.1.1) ∧
    (x₂.mInputs.find? ⟨.top, x₂.clock⟩).attach.elim (s.2.1 = t.2.1) (fun r =>
      r.val.2 s.2.1 (cast (Interface.clock_rule_type x₂ r.prop) v) t.2.1)⟩ := by
  apply PortMap.getIO_some
  dsimp [product_constructed, atomicMergeProduct]
  rw [AssocList.find?_cons_eq]
  congr

  funext s v t
  rw [option_attach_elim_eq (by
    unfold Interface.construct_module add_clock_input
    rw [AssocList.find?_cons_eq]
  ) (by dsimp)]
  dsimp
  rw [option_attach_elim_eq (d := s.snd = t.snd) (by
    unfold Interface.construct_module add_clock_input
    rw [AssocList.find?_cons_eq]
  ) (by dsimp)]
  dsimp
  grind only

private theorem construct_clockedProduct_input_clock
  : ((x₁.clockedProduct x₂ hDisjoint).construct_module).inputs.getIO x₁.clock = ⟨List Bool, fun s v t =>
    s.2 <<: v ∧ t.2 = v ∧
    (x₁.mInputs.find? ⟨.top, x₁.clock⟩).attach.elim (s.1.1 = t.1.1) (fun r =>
      r.val.2 s.1.1 (cast (Interface.clock_rule_type x₁ r.prop) v) t.1.1) ∧
    (x₂.mInputs.find? ⟨.top, x₂.clock⟩).attach.elim (s.1.2 = t.1.2) (fun r =>
      r.val.2 s.1.2 (cast (Interface.clock_rule_type x₂ r.prop) v) t.1.2)⟩ := by
  apply PortMap.getIO_some
  dsimp [Interface.construct_module, add_clock_input, Interface.clockedProduct]
  rw [AssocList.find?_cons_eq]
  congr

  funext s v t
  rw [option_attach_elim_eq (by
    unfold atomicMergeProduct
    rw [AssocList.find?_cons_eq]
  ) (by dsimp)]
  dsimp
  grind only

private theorem product_constructed_input_raw
    (p : InternalPort Ident)
    (hp₁ : ¬p ∈ x₁.selectedInputs.map (·.port)) (hp₂ : ¬p ∈ x₂.selectedInputs.map (·.port))
    (hc₁ : p ≠ x₁.clock) (hc₂ : p ≠ x₂.clock)
  : (product_constructed x₁ x₂).inputs.find? p
      = ((x₁.mInputs.find? p).map (Module.liftL ∘ Module.liftL)).or
        ((x₂.mInputs.find? p).map (Module.liftR ∘ Module.liftL))
  := by
  dsimp [product_constructed, atomicMergeProduct, Module.product, Interface.construct_module]
  rw [AssocList.find?_cons_neq (by grind only)]
  rw [AssocList.find?_eraseAll_neq (by grind only)]
  rw [AssocList.find?_eraseAll_neq (by grind only)]
  rw [AssocList.find?_append']
  rw [AssocList.find?_mapVal, AssocList.find?_mapVal]
  dsimp [add_clock_input]
  rw [AssocList.find?_cons_neq (by grind only)]
  rw [AssocList.find?_cons_neq (by grind only)]
  rw [AssocList.find?_eraseAll_neq (by grind only)]
  rw [AssocList.find?_eraseAll_neq (by grind only)]
  rw [find?_foldl_replace_notMem x₁.selectedInputs.attach _ _ _ (by grind only [= List.mem_map])]
  rw [find?_foldl_replace_notMem x₂.selectedInputs.attach _ _ _ (by grind only [= List.mem_map])]
  simp only [AssocList.find?_mapVal, Option.map_map]

private theorem construct_clockedProduct_input_raw
    (p : InternalPort Ident)
    (hp₁ : ¬p ∈ x₁.selectedInputs.map (·.port)) (hp₂ : ¬p ∈ x₂.selectedInputs.map (·.port))
    (hc₁ : p ≠ x₁.clock) (hc₂ : p ≠ x₂.clock)
  : ((x₁.clockedProduct x₂ hDisjoint).construct_module).inputs.find? p
      = ((x₁.mInputs.find? p).map (Module.liftL ∘ Module.liftL)).or
        ((x₂.mInputs.find? p).map (Module.liftL ∘ Module.liftR))
  := by
  dsimp [Interface.construct_module, add_clock_input, Interface.clockedProduct,
        atomicMergeProduct, Module.product]
  rw [AssocList.find?_cons_neq (by grind only)]
  rw [AssocList.find?_eraseAll_neq (by grind only)]
  rw [find?_foldl_replace_notMem]

  rw [AssocList.find?_cons_neq (by grind only)]
  rw [AssocList.find?_mapVal]
  rw [AssocList.find?_eraseAll_neq (by grind only)]
  rw [AssocList.find?_eraseAll_neq (by grind only)]
  simp only [AssocList.find?_append', AssocList.find?_mapVal, Option.map_or, Option.map_map]
  intro k Hk
  grind only [= List.mem_map, = List.mem_append]

/- Output side, `getIO` form -/

private theorem product_constructed_output_left
    (p : CyclePort OutputGuarantee) (hp : p ∈ x₁.selectedOutputs)
  : (product_constructed x₁ x₂).outputs.getIO p.port =
      Module.liftL ⟨Cycles p.element, fun s d t => ∃ raw, (x₁.rawOutputRule p hp) s.1 raw t.1 ∧ s.2 = t.2 ∧
        p.timing.observe s.2 raw = d⟩
  := PortMap.getIO_some _ _ _ (product_constructed_output_find?_sel_left x₁ x₂ p hp)

private theorem product_constructed_output_right
    (hDisjoint : Disjoint x₁.m x₂.m) (p : CyclePort OutputGuarantee)
    (hp : p ∈ x₂.selectedOutputs)
  : (product_constructed x₁ x₂).outputs.getIO p.port =
      Module.liftR ⟨Cycles p.element, fun s d t => ∃ raw, (x₂.rawOutputRule p hp) s.1 raw t.1 ∧ s.2 = t.2 ∧
        p.timing.observe s.2 raw = d⟩
  := PortMap.getIO_some _ _ _ (product_constructed_output_find?_sel_right x₁ x₂ hDisjoint p hp)

private theorem construct_clockedProduct_output_left
    (p : CyclePort OutputGuarantee) (hp : p ∈ x₁.selectedOutputs) :
    ((x₁.clockedProduct x₂ hDisjoint).construct_module).outputs.getIO p.port =
      ⟨Cycles p.element, fun s d t =>
        ∃ raw, (x₁.rawOutputRule p hp) s.1.1 raw t.1.1 ∧ s.1.2 = t.1.2 ∧ s.2 = t.2 ∧
          p.timing.observe s.2 raw = d⟩ := by
  have hcp : p ∈ (x₁.clockedProduct x₂ hDisjoint).selectedOutputs := by
    dsimp [Interface.clockedProduct]
    exact List.mem_append.mpr (Or.inl hp)
  apply PortMap.getIO_some
  rw [construct_clockedProduct_output_find?_selected x₁ x₂ hDisjoint p hcp]
  simp only [Option.some.injEq, Sigma.mk.injEq]
  refine ⟨by trivial, heq_of_eq ?_⟩
  funext s d t
  -- Both `rawOutputRule`s execute their `getIO`; the clockedProduct's `getIO` at a selected
  -- output is the liftL-wrapped native rule, so both sides reduce to the same execution (the
  -- two data casts transport along defeq types, hence agree by proof irrelevance).
  simp only [Interface.rawOutputRule]
  have hAB : ((x₁.clockedProduct x₂ hDisjoint).mOutputs.getIO (⟨.top, p.port⟩ : InternalPort Ident))
      = Module.liftL (x₁.mOutputs.getIO (⟨.top, p.port⟩ : InternalPort Ident)) := by
    obtain ⟨r, Hx⟩ := AssocList.contains_find?_iff.mpr (x₁.outputs_valid p hp).1
    dsimp only [Interface.clockedProduct, Interface.mOutputs]
    rw [PortMap.getIO, atomicMergeProduct_outputs_find?_of_ne]
    simp only [Module.product]
    rw [liftedProduct_find?_left _ _ _ (x₁.outputs_valid p hp).1, Hx, Option.map_some,
      Option.getD_some, PortMap.getIO_some _ _ _ Hx]
  have hfst : ((x₁.clockedProduct x₂ hDisjoint).mOutputs.getIO
        (⟨.top, p.port⟩ : InternalPort Ident)).fst
      = (x₁.mOutputs.getIO (⟨.top, p.port⟩ : InternalPort Ident)).fst := PortMap.cast_first hAB
  have hexec : ∀ w : ((x₁.clockedProduct x₂ hDisjoint).mOutputs.getIO
        (⟨.top, p.port⟩ : InternalPort Ident)).fst,
      ((x₁.clockedProduct x₂ hDisjoint).mOutputs.getIO (⟨.top, p.port⟩ : InternalPort Ident)).2 s.1 w t.1 ↔
        (x₁.mOutputs.getIO (⟨.top, p.port⟩ : InternalPort Ident)).2 s.1.1
            (cast hfst w) t.1.1 ∧ s.1.2 = t.1.2 := by
    intro w
    rw [PortMap.rw_rule_execution (s := s.1) (s' := t.1) (v := w) hAB]
    exact Iff.rfl
  simp only [hexec]
  simp only [cast_cast, and_assoc]

private theorem construct_clockedProduct_output_right
    (p : CyclePort OutputGuarantee) (hp : p ∈ x₂.selectedOutputs) :
    ((x₁.clockedProduct x₂ hDisjoint).construct_module).outputs.getIO p.port =
      ⟨Cycles p.element, fun s d t =>
        ∃ raw, (x₂.rawOutputRule p hp) s.1.2 raw t.1.2 ∧ s.1.1 = t.1.1 ∧ s.2 = t.2 ∧
          p.timing.observe s.2 raw = d⟩ := by
  have hcp : p ∈ (x₁.clockedProduct x₂ hDisjoint).selectedOutputs := by
    dsimp [Interface.clockedProduct]
    exact List.mem_append.mpr (Or.inr hp)
  apply PortMap.getIO_some
  rw [construct_clockedProduct_output_find?_selected x₁ x₂ hDisjoint p hcp]
  simp only [Option.some.injEq, Sigma.mk.injEq]
  refine ⟨by trivial, heq_of_eq ?_⟩
  funext s d t
  -- As above, with the liftR-wrapped native rule of `x₂`.
  simp only [Interface.rawOutputRule]
  have hAB : ((x₁.clockedProduct x₂ hDisjoint).mOutputs.getIO (⟨.top, p.port⟩ : InternalPort Ident))
      = Module.liftR (x₂.mOutputs.getIO (⟨.top, p.port⟩ : InternalPort Ident)) := by
    obtain ⟨r, Hx⟩ := AssocList.contains_find?_iff.mpr (x₂.outputs_valid p hp).1
    dsimp only [Interface.clockedProduct, Interface.mOutputs]
    rw [PortMap.getIO, atomicMergeProduct_outputs_find?_of_ne]
    simp only [Module.product]
    rw [liftedProduct_find?_right _ _ _ hDisjoint.outputs_disjoint (x₂.outputs_valid p hp).1, Hx,
      Option.map_some, Option.getD_some, PortMap.getIO_some _ _ _ Hx]
  have hfst : ((x₁.clockedProduct x₂ hDisjoint).mOutputs.getIO
        (⟨.top, p.port⟩ : InternalPort Ident)).fst
      = (x₂.mOutputs.getIO (⟨.top, p.port⟩ : InternalPort Ident)).fst := PortMap.cast_first hAB
  have hexec : ∀ w : ((x₁.clockedProduct x₂ hDisjoint).mOutputs.getIO
        (⟨.top, p.port⟩ : InternalPort Ident)).fst,
      ((x₁.clockedProduct x₂ hDisjoint).mOutputs.getIO (⟨.top, p.port⟩ : InternalPort Ident)).2 s.1 w t.1 ↔
        (x₂.mOutputs.getIO (⟨.top, p.port⟩ : InternalPort Ident)).2 s.1.2
            (cast hfst w) t.1.2 ∧ s.1.1 = t.1.1 := by
    intro w
    rw [PortMap.rw_rule_execution (s := s.1) (s' := t.1) (v := w) hAB]
    exact Iff.rfl
  simp only [hexec]
  simp only [cast_cast, and_assoc]

private theorem product_constructed_output_raw
    (p : InternalPort Ident)
    (hp₁ : ¬p ∈ x₁.selectedOutputs.map (·.port)) (hp₂ : ¬p ∈ x₂.selectedOutputs.map (·.port))
  : (product_constructed x₁ x₂).outputs.find? p
      = ((x₁.mOutputs.find? p).map (Module.liftL ∘ Module.liftL)).or
        ((x₂.mOutputs.find? p).map (Module.liftR ∘ Module.liftL)) := by
  dsimp [product_constructed, atomicMergeProduct, Module.product, Interface.construct_module]
  rw [AssocList.find?_append', AssocList.find?_mapVal,
    AssocList.find?_mapVal,
    find?_foldl_replace_notMem x₁.selectedOutputs.attach _ _ _ (by grind only [= List.mem_map]),
    find?_foldl_replace_notMem x₂.selectedOutputs.attach _ _ _ (by grind only [= List.mem_map])]
  simp only [AssocList.find?_mapVal, Option.map_map]

private theorem construct_clockedProduct_output_raw
    (p : InternalPort Ident)
    (hp₁ : ¬p ∈ x₁.selectedOutputs.map (·.port)) (hp₂ : ¬p ∈ x₂.selectedOutputs.map (·.port))
  : ((x₁.clockedProduct x₂ hDisjoint).construct_module).outputs.find? p
      = ((x₁.mOutputs.find? p).map (Module.liftL ∘ Module.liftL)).or
        ((x₂.mOutputs.find? p).map (Module.liftL ∘ Module.liftR)) := by
  dsimp [Interface.construct_module, Interface.clockedProduct, Interface.mOutputs, atomicMergeProduct, Module.product]
  rw [find?_foldl_replace_notMem]
  simp only [AssocList.find?_mapVal, AssocList.find?_append',
    Option.map_or, Option.map_map]
  intro k Hk
  grind only [= List.mem_map, = List.mem_append]

/-- Any output execution of the joined product preserves both recorded clocks. -/
private theorem product_constructed_output_preserves_clocks
    (hDisjoint : Disjoint x₁.m x₂.m)
    {ident : InternalPort Ident}
    {s mS : (S₁ × List Bool) × (S₂ × List Bool)}
    {V : ((product_constructed x₁ x₂).outputs.getIO ident).fst}
    (Hr : ((product_constructed x₁ x₂).outputs.getIO ident).snd s V mS) :
    s.1.2 = mS.1.2 ∧ s.2.2 = mS.2.2 := by
  by_cases Hm₁ : ident ∈ x₁.selectedOutputs.map (·.port)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp Hm₁
    rw [PortMap.rw_rule_execution (product_constructed_output_left _ _ _ hp)] at Hr
    dsimp [Module.liftL] at Hr
    grind only
  by_cases Hm₂ : ident ∈ x₂.selectedOutputs.map (·.port)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp Hm₂
    rw [PortMap.rw_rule_execution (product_constructed_output_right _ _ hDisjoint _ hp)] at Hr
    dsimp [Module.liftR] at Hr
    grind only
  rw [PortMap.rw_rule_execution (by
    rw [PortMap.getIO, product_constructed_output_raw _ _ _ Hm₁ Hm₂]
    <;> grind only
  )] at Hr
  by_cases Hx₁ : x₁.mOutputs.contains ident
  · obtain ⟨x, Hx⟩ := AssocList.contains_find?_iff.mpr Hx₁
    rw [PortMap.rw_rule_execution (by
      rewrite [Hx, Option.map_some, Option.some_or, Option.getD_some, Function.comp_apply]
      dsimp [Module.liftL, Module.liftR]
    )] at Hr
    dsimp at Hr
    grind only
  obtain Hx₁ : x₁.mOutputs.find? ident = none := by grind only [AssocList.contains_find?_none_iff]
  by_cases Hx₂ : x₂.mOutputs.contains ident
  · obtain ⟨x, Hx⟩ := AssocList.contains_find?_iff.mpr Hx₂
    rw [PortMap.rw_rule_execution (by
      rewrite [Hx₁, Option.map_none, Option.none_or, Hx, Option.map_some, Option.getD_some,
        Function.comp_apply]
      dsimp [Module.liftL, Module.liftR]
    )] at Hr
    dsimp at Hr
    grind only
  obtain Hx₂ : x₂.mOutputs.find? ident = none := by grind only [AssocList.contains_find?_none_iff]
  rw [PortMap.rw_rule_execution (by
    rewrite [Hx₁, Hx₂, Option.map_none, Option.map_none, Option.none_or, Option.getD_none]
    dsimp
  )] at Hr
  dsimp at Hr

end PortRules

/-== PART SIX: the equivalence ==-/

private instance {S₁ S₂ : Type}
    (x₁ : Interface Ident S₁) (x₂ : Interface Ident S₂) (hDisjoint : Disjoint x₁.m x₂.m) :
    MatchInterface (product_constructed x₁ x₂) ((x₁.clockedProduct x₂ hDisjoint).construct_module) := by
  refine MatchInterface_simpler ?_ ?_
  · intro key
    simp only [AssocList.find?_mapVal]
    by_cases Hc₁ : key = (⟨.top, x₁.clock⟩ : InternalPort Ident)
    · subst Hc₁
      dsimp [product_constructed, atomicMergeProduct, Interface.clockedProduct, Interface.construct_module, add_clock_input]
      simp only [AssocList.find?_cons_eq, Option.map_some]
    · by_cases Hc₂ : key = (⟨.top, x₂.clock⟩ : InternalPort Ident)
      · subst Hc₂
        -- x₂'s clock is erased on the merge and never re-added by either side
        have hne : x₂.clock ≠ x₁.clock := by
          intro hh
          apply Hc₁
          simp only [InternalPort.mk.injEq, true_and]
          exact hh
        dsimp [product_constructed, atomicMergeProduct]
        rw [AssocList.find?_cons_neq (by grind only), AssocList.find?_eraseAll_eq, Option.map_none]
        have hR : (((x₁.clockedProduct x₂ hDisjoint).construct_module).inputs.find?
              (⟨.top, x₂.clock⟩ : InternalPort Ident)).map Sigma.fst
            = none := by
          have hneL : (⟨.top, x₁.clock⟩ : InternalPort Ident) ≠ (⟨.top, x₂.clock⟩ : InternalPort Ident) := by
            intro hcon
            simp only [InternalPort.mk.injEq, true_and] at hcon
            exact absurd hcon.symm hne
          have hsel : (⟨.top, x₂.clock⟩ : InternalPort Ident)
              ∉ (x₁.clockedProduct x₂ hDisjoint).selectedInputs.map (·.port) := by
            dsimp [Interface.clockedProduct]
            rw [List.map_append, List.mem_append]
            intro hmem
            rcases hmem with hmem | hmem <;> obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hmem
            · simp only [InternalPort.mk.injEq, true_and] at hqeq
              exact AssocList.disjoint_keys_contains hDisjoint.inputs_disjoint
                (hqeq ▸ (x₁.inputs_valid q hq).1) x₂.clock_present
            · simp only [InternalPort.mk.injEq, true_and] at hqeq
              exact x₂.clock_valid (List.mem_map.mpr ⟨q, hq, hqeq⟩)
          dsimp [Interface.clockedProduct, Interface.mInputs, Interface.construct_module, add_clock_input]
          rw [AssocList.find?_cons_neq hneL, AssocList.find?_eraseAll_neq (Ne.symm hneL),
            find?_foldl_replace_notMem _ _ _ _ (by
              intro q hq hcon
              exact hsel (List.mem_map.mpr ⟨q.val, q.property, hcon⟩))]
          simp only [AssocList.find?_mapVal]
          rw [show (atomicMergeProduct x₁.m x₂.m x₁.clock x₂.clock
                (getIO_elim_type x₁.clock_type) (getIO_elim_type x₂.clock_type)).inputs.find?
              (⟨.top, x₂.clock⟩ : InternalPort Ident) = none from by
            simp only [atomicMergeProduct, AssocList.find?_cons_neq hneL, AssocList.find?_eraseAll_eq]]
          rfl
        rw [hR]
      · by_cases Hm₁ : key ∈ x₁.selectedInputs.map (·.port)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp Hm₁
          have hcp : p ∈ (x₁.clockedProduct x₂ hDisjoint).selectedInputs := by
            dsimp [Interface.clockedProduct]
            exact List.mem_append.mpr (Or.inl hp)
          rw [product_constructed_input_find?_sel_left x₁ x₂ hDisjoint p hp,
            construct_clockedProduct_input_find?_selected x₁ x₂ hDisjoint p hcp]
          simp [Module.liftL]
        · by_cases Hm₂ : key ∈ x₂.selectedInputs.map (·.port)
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp Hm₂
            have hcp : p ∈ (x₁.clockedProduct x₂ hDisjoint).selectedInputs := by
              dsimp [Interface.clockedProduct]
              exact List.mem_append.mpr (Or.inr hp)
            rw [product_constructed_input_find?_sel_right x₁ x₂ hDisjoint p hp,
              construct_clockedProduct_input_find?_selected x₁ x₂ hDisjoint p hcp]
            simp [Module.liftL, Module.liftR]
          · -- a raw input: both sides reduce to the same `or` of raw finds
            have hL : ((product_constructed x₁ x₂).inputs.find? key).map Sigma.fst
                = ((x₁.mInputs.find? key).map Sigma.fst).or ((x₂.mInputs.find? key).map Sigma.fst) := by
              dsimp [product_constructed, atomicMergeProduct]
              rw [AssocList.find?_cons_neq (Ne.symm Hc₁), AssocList.find?_eraseAll_neq Hc₂,
                AssocList.find?_eraseAll_neq Hc₁]
              simp only [Module.product, liftedProduct_find?_type]
              rw [construct_module_input_find?_raw x₁ key Hc₁ Hm₁,
                  construct_module_input_find?_raw x₂ key Hc₂ Hm₂,
                  map_liftL_fst, map_liftL_fst]
            have hR : (((x₁.clockedProduct x₂ hDisjoint).construct_module).inputs.find? key).map Sigma.fst
                = ((x₁.mInputs.find? key).map Sigma.fst).or ((x₂.mInputs.find? key).map Sigma.fst) := by
              have hsel : key ∉ (x₁.clockedProduct x₂ hDisjoint).selectedInputs.map (·.port) := by
                intro hcon
                obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hcon
                rcases List.mem_append.mp hq with h | h
                · exact Hm₁ (List.mem_map.mpr ⟨q, h, hqeq⟩)
                · exact Hm₂ (List.mem_map.mpr ⟨q, h, hqeq⟩)
              dsimp [Interface.clockedProduct, Interface.mInputs, Interface.construct_module, add_clock_input]
              rw [AssocList.find?_cons_neq (Ne.symm Hc₁), AssocList.find?_eraseAll_neq Hc₁,
                find?_foldl_replace_notMem _ _ _ _ (by
                  intro q hq hcon
                  exact hsel (List.mem_map.mpr ⟨q.val, q.property, hcon⟩))]
              simp only [AssocList.find?_mapVal]
              have hm : ((AssocList.find? key (atomicMergeProduct x₁.m x₂.m x₁.clock x₂.clock
                    (getIO_elim_type x₁.clock_type) (getIO_elim_type x₂.clock_type)).inputs).map
                  (Module.liftL (S := S₁ × S₂) (S' := List Bool))).map Sigma.fst
                = (AssocList.find? key (atomicMergeProduct x₁.m x₂.m x₁.clock x₂.clock
                    (getIO_elim_type x₁.clock_type) (getIO_elim_type x₂.clock_type)).inputs).map Sigma.fst :=
                map_liftL_fst _
              rw [hm]
              rw [atomicMergeProduct_find?_type, if_neg Hc₁, if_neg Hc₂]
              simp only [Module.product, liftedProduct_find?_type]
            rw [hL, hR]
  · intro key
    simp only [AssocList.find?_mapVal]
    by_cases Hm₁ : key ∈ x₁.selectedOutputs.map (·.port)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp Hm₁
      have hcp : p ∈ (x₁.clockedProduct x₂ hDisjoint).selectedOutputs := by
        dsimp [Interface.clockedProduct]
        exact List.mem_append.mpr (Or.inl hp)
      rw [product_constructed_output_find?_sel_left x₁ x₂ p hp,
        construct_clockedProduct_output_find?_selected x₁ x₂ hDisjoint p hcp]
      simp [Module.liftL]
    · by_cases Hm₂ : key ∈ x₂.selectedOutputs.map (·.port)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp Hm₂
        have hcp : p ∈ (x₁.clockedProduct x₂ hDisjoint).selectedOutputs := by
          dsimp [Interface.clockedProduct]
          exact List.mem_append.mpr (Or.inr hp)
        rw [product_constructed_output_find?_sel_right x₁ x₂ hDisjoint p hp,
          construct_clockedProduct_output_find?_selected x₁ x₂ hDisjoint p hcp]
        simp [Module.liftL, Module.liftR]
      · -- a raw output: both sides reduce to the same `or` of raw finds
        have hL : ((product_constructed x₁ x₂).outputs.find? key).map Sigma.fst
            = ((x₁.mOutputs.find? key).map Sigma.fst).or ((x₂.mOutputs.find? key).map Sigma.fst) := by
          dsimp [product_constructed, atomicMergeProduct]
          simp only [Module.product, liftedProduct_find?_type]
          rw [construct_module_output_find?_raw x₁ key Hm₁,
              construct_module_output_find?_raw x₂ key Hm₂,
              map_liftL_fst, map_liftL_fst]
        have hR : (((x₁.clockedProduct x₂ hDisjoint).construct_module).outputs.find? key).map Sigma.fst
            = ((x₁.mOutputs.find? key).map Sigma.fst).or ((x₂.mOutputs.find? key).map Sigma.fst) := by
          have hsel : key ∉ (x₁.clockedProduct x₂ hDisjoint).selectedOutputs.map (·.port) := by
            intro hcon
            obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hcon
            rcases List.mem_append.mp hq with h | h
            · exact Hm₁ (List.mem_map.mpr ⟨q, h, hqeq⟩)
            · exact Hm₂ (List.mem_map.mpr ⟨q, h, hqeq⟩)
          dsimp [Interface.clockedProduct, Interface.mOutputs, Interface.construct_module]
          rw [find?_foldl_replace_notMem _ _ _ _ (by
            intro q hq hcon
            exact hsel (List.mem_map.mpr ⟨q.val, q.property, hcon⟩))]
          simp only [AssocList.find?_mapVal]
          rw [atomicMergeProduct_outputs_find?_of_ne]
          have hm : ((AssocList.find? key (x₁.m.product x₂.m).outputs).map
                (Module.liftL (S := S₁ × S₂) (S' := List Bool))).map Sigma.fst
              = (AssocList.find? key (x₁.m.product x₂.m).outputs).map Sigma.fst := map_liftL_fst _
          rw [hm]
          simp only [Module.product, liftedProduct_find?_type]
        rw [hL, hR]

def φ₁ {S₁ S₂ : Type} (x₁ : Interface Ident S₁) (x₂ : Interface Ident S₂)
  : (S₁ × List Bool) × (S₂ × List Bool) → (S₁ × S₂) × List Bool → Prop
  := fun lhs rhs => lhs.1.1 = rhs.1.1 ∧ lhs.2.1 = rhs.1.2 ∧ lhs.1.2 = rhs.2 ∧ lhs.2.2 = rhs.2

private theorem sequentialize_product_lhs {S₁ S₂ : Type} (x₁ : Interface Ident S₁) (x₂ : Interface Ident S₂)
  (hDisjoint : Disjoint x₁.m x₂.m)
  : (product_constructed x₁ x₂) ⊑
      (x₁.clockedProduct x₂ hDisjoint).construct_module
  :=⟨inferInstance, φ₁ x₁ x₂,
    by
      intro s s' ⟨Hs₁, Hs₂, Hcs, Hcs'⟩

      apply Module.comp_refines.mk
      · intro ident mS V Hr
        exists ((mS.1.1, mS.2.1), mS.1.2), ((mS.1.1, mS.2.1), mS.1.2)
        have Hc₂ : ¬(ident = x₂.clock) := by
          intro hcon
          subst hcon
          rw [PortMap.rw_rule_execution (by
            rw [PortMap.getIO_none _ _
              (product_constructed_input_find?_clock₂_none x₁ x₂ hDisjoint)])] at Hr
          simp at Hr

        refine ⟨?_, by apply existSR_reflexive, ?_⟩
        · by_cases Hm₁ : ident ∈ x₁.selectedInputs.map (·.port)
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp Hm₁
            rw [PortMap.rw_rule_execution (product_constructed_input_left _ _ hDisjoint _ hp)] at Hr
            rw [PortMap.rw_rule_execution (construct_clockedProduct_input_left _ _ _ _ hp)]
            dsimp [Module.liftL] at Hr ⊢
            grind only
          by_cases Hm₂ : ident ∈ x₂.selectedInputs.map (·.port)
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp Hm₂
            rw [PortMap.rw_rule_execution (product_constructed_input_right _ _ hDisjoint _ hp)] at Hr
            rw [PortMap.rw_rule_execution (construct_clockedProduct_input_right _ _ _ _ hp)]
            dsimp [Module.liftR] at Hr ⊢
            grind only
          by_cases Hc₁ : ident = x₁.clock
          · subst Hc₁
            rw [PortMap.rw_rule_execution (product_constructed_input_clock _ _)] at Hr
            dsimp at Hr
            rw [PortMap.rw_rule_execution (construct_clockedProduct_input_clock _ _ hDisjoint)]
            dsimp
            simp only [cast_cast] at *
            rw [←Hs₁, ←Hs₂]
            grind only
          rw [PortMap.rw_rule_execution (by
            rw [PortMap.getIO, product_constructed_input_raw]
            <;> grind only
          )] at Hr
          rw [PortMap.rw_rule_execution (by
            rw [PortMap.getIO, construct_clockedProduct_input_raw]
            <;> grind only
          )]
          by_cases Hx₁ : x₁.mInputs.contains ident
          · obtain ⟨x, Hx⟩ := AssocList.contains_find?_iff.mpr Hx₁
            rw [PortMap.rw_rule_execution (by
              rewrite [Hx, Option.map_some, Option.some_or, Option.getD_some, Function.comp_apply]
              dsimp [Module.liftL, Module.liftR]
            )]
            rw [PortMap.rw_rule_execution (by
              rewrite [Hx, Option.map_some, Option.some_or, Option.getD_some, Function.comp_apply]
              dsimp [Module.liftL, Module.liftR]
            )] at Hr
            dsimp at Hr ⊢
            grind only

          obtain Hx₁ : AssocList.find? ident x₁.mInputs = none := by grind only [AssocList.contains_find?_none_iff]

          by_cases Hx₂ : x₂.mInputs.contains ident
          · obtain ⟨x, Hx⟩ := AssocList.contains_find?_iff.mpr Hx₂

            rw [PortMap.rw_rule_execution (by
              rewrite [Hx₁, Option.map_none, Option.none_or, Hx, Option.map_some, Option.getD_some, Function.comp_apply]
              dsimp [Module.liftL, Module.liftR]
            )]
            rw [PortMap.rw_rule_execution (by
              rewrite [Hx₁, Option.map_none, Option.none_or, Hx, Option.map_some, Option.getD_some, Function.comp_apply]
              dsimp [Module.liftL, Module.liftR]
            )] at Hr
            dsimp at Hr ⊢
            grind only

          obtain Hx₂ : AssocList.find? ident x₂.mInputs = none := by grind only [AssocList.contains_find?_none_iff]
          rw [PortMap.rw_rule_execution (by
            rw [Hx₁, Hx₂, Option.map_none, Option.map_none, Option.none_or, Option.getD_none]
          )] at Hr
          dsimp at Hr
        · unfold φ₁
          simp only [and_self, true_and]
          by_cases Hc₁ : ident = x₁.clock
          · subst Hc₁
            rw [PortMap.rw_rule_execution (product_constructed_input_clock _ _)] at Hr
            dsimp at Hr
            grind only
          · by_cases Hm₁ : ident ∈ x₁.selectedInputs.map (·.port)
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp Hm₁
              rw [PortMap.rw_rule_execution (product_constructed_input_left _ _ hDisjoint _ hp)] at Hr
              dsimp [Module.liftL] at Hr
              have ⟨⟨_, Heq₁⟩, _⟩ := Hr
              grind only
            by_cases Hm₂ : ident ∈ x₂.selectedInputs.map (·.port)
            · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp Hm₂
              rw [PortMap.rw_rule_execution (product_constructed_input_right _ _ hDisjoint _ hp)] at Hr
              dsimp [Module.liftR] at Hr ⊢
              have ⟨⟨_, Heq₁⟩, _⟩ := Hr
              grind only

            rw [PortMap.rw_rule_execution (by
              rw [PortMap.getIO, product_constructed_input_raw]
              <;> grind only
            )] at Hr

            generalize (cast _ V) = V₂ at Hr
            generalize AssocList.find? ident _ = lrel at V₂
            generalize AssocList.find? ident _ = rrel at V₂
            cases lrel with
            | some lrel =>
              rw [PortMap.rw_rule_execution (by
                rewrite [Option.map_some, Option.some_or, Option.getD_some, Function.comp_apply]
                dsimp [Module.liftL, Module.liftR]
              )] at Hr
              dsimp at Hr
              grind only
            | none => cases rrel with
              | some rrel =>
                rw [PortMap.rw_rule_execution (by
                  rewrite [Option.map_none, Option.none_or, Option.map_some, Option.getD_some, Function.comp_apply]
                  dsimp [Module.liftL, Module.liftR]
                )] at Hr
                dsimp at Hr
                grind only
              | none =>
                rw [PortMap.rw_rule_execution (by
                  rewrite [Option.map_none, Option.map_none, Option.none_or, Option.getD_none]
                  dsimp
                )] at Hr
                dsimp at Hr
      · intro ident mS V Hr
        exists s', ((mS.1.1, mS.2.1), mS.1.2)

        refine ⟨by apply existSR_reflexive, ?_, ?_⟩
        · by_cases Hm₁ : ident ∈ x₁.selectedOutputs.map (·.port)
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp Hm₁
            rw [PortMap.rw_rule_execution (product_constructed_output_left _ _ _ hp)] at Hr
            rw [PortMap.rw_rule_execution (by
              dsimp [Module.liftL]
            )] at Hr
            dsimp at Hr
            rw [PortMap.rw_rule_execution (construct_clockedProduct_output_left _ _ hDisjoint _ hp)]
            dsimp
            grind only
          by_cases Hm₂ : ident ∈ x₂.selectedOutputs.map (·.port)
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp Hm₂
            rw [PortMap.rw_rule_execution (product_constructed_output_right _ _ hDisjoint _ hp)] at Hr
            rw [PortMap.rw_rule_execution (by
              dsimp [Module.liftR]
            )] at Hr
            dsimp at Hr
            rw [PortMap.rw_rule_execution (construct_clockedProduct_output_right _ _ hDisjoint _ hp)]
            dsimp
            grind only
          -- default case, a raw port
          · rw [PortMap.rw_rule_execution (by
              rw [PortMap.getIO, product_constructed_output_raw _ _ _ Hm₁ Hm₂]
              <;> grind only
            )] at Hr
            rw [PortMap.rw_rule_execution (by
              rw [PortMap.getIO, construct_clockedProduct_output_raw _ _ hDisjoint _ Hm₁ Hm₂]
              <;> grind only
            )]
            by_cases Hx₁ : x₁.mOutputs.contains ident
            · obtain ⟨x, Hx⟩ := AssocList.contains_find?_iff.mpr Hx₁
              rw [PortMap.rw_rule_execution (by
                rewrite [Hx, Option.map_some, Option.some_or, Option.getD_some, Function.comp_apply]
                dsimp [Module.liftL, Module.liftR]
              )] at Hr
              rw [PortMap.rw_rule_execution (by
                rewrite [Hx, Option.map_some, Option.some_or, Option.getD_some, Function.comp_apply]
                dsimp [Module.liftL, Module.liftR]
              )]
              dsimp at Hr ⊢
              grind only
            obtain Hx₁ : x₁.mOutputs.find? ident = none := by grind only [AssocList.contains_find?_none_iff]
            by_cases Hx₂ : x₂.mOutputs.contains ident
            · obtain ⟨x, Hx⟩ := AssocList.contains_find?_iff.mpr Hx₂
              rw [PortMap.rw_rule_execution (by
                rewrite [Hx₁, Option.map_none, Option.none_or, Hx, Option.map_some, Option.getD_some,
                  Function.comp_apply]
                dsimp [Module.liftL, Module.liftR]
              )] at Hr
              rw [PortMap.rw_rule_execution (by
                rewrite [Hx₁, Option.map_none, Option.none_or, Hx, Option.map_some, Option.getD_some,
                  Function.comp_apply]
                dsimp [Module.liftL, Module.liftR]
              )]
              dsimp at Hr ⊢
              grind only
            obtain Hx₂ : x₂.mOutputs.find? ident = none := by grind only [AssocList.contains_find?_none_iff]
            rw [PortMap.rw_rule_execution (by
              rewrite [Hx₁, Hx₂, Option.map_none, Option.map_none, Option.none_or, Option.getD_none]
              dsimp
            )] at Hr
            dsimp at Hr
        · obtain ⟨Hclock₁, Hclock₂⟩ :=
            product_constructed_output_preserves_clocks x₁ x₂ hDisjoint Hr
          dsimp only [φ₁]
          grind only
      · intro rule mS Hrule Hexec
        simp only [product_constructed, atomicMergeProduct, Module.product, Interface.construct_module,
          List.mem_append, List.mem_map] at Hrule
        rcases Hrule with ⟨_, ⟨r, hr, rfl⟩, rfl⟩ | ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        · refine ⟨((mS.1.1, mS.2.1), mS.1.2), ?_, ?_⟩
          · refine existSR.step _ _ _ (Module.liftL' (Module.liftL' r))
              (by
                grind only [Interface.construct_module, Interface.clockedProduct, atomicMergeProduct, Module.product,
                  = List.mem_map, = List.mem_append]) ?_ (existSR.done _)
            dsimp only [Module.liftL'] at Hexec ⊢
            grind only
          · dsimp only [Module.liftL', φ₁] at Hexec ⊢
            grind only
        · refine ⟨((mS.1.1, mS.2.1), mS.1.2), ?_, ?_⟩
          · refine existSR.step _ _ _ (Module.liftL' (Module.liftR' r))
              (by
                grind only [Interface.construct_module, Interface.clockedProduct, atomicMergeProduct, Module.product,
                  = List.mem_map, = List.mem_append]) ?_ (existSR.done _)
            dsimp only [Module.liftL', Module.liftR'] at Hexec ⊢
            grind only
          · dsimp only [Module.liftL', Module.liftR', φ₁] at Hexec ⊢
            grind only,
    by
      intro s Hs
      exists ((s.1.1, s.2.1), s.2.2)
      dsimp [φ₁, Interface.construct_module, atomicMergeProduct, Module.product, Interface.clockedProduct, product_constructed] at Hs ⊢
      grind only
    ⟩

private instance {S₁ S₂ : Type}
    (x₁ : Interface Ident S₁) (x₂ : Interface Ident S₂) (hDisjoint : Disjoint x₁.m x₂.m)
  : MatchInterface ((x₁.clockedProduct x₂ hDisjoint).construct_module) (product_constructed x₁ x₂)
  := MatchInterface_symmetric ((x₁.clockedProduct x₂ hDisjoint).construct_module) inferInstance

private theorem sequentialize_product_rhs {S₁ S₂ : Type}
    (x₁ : Interface Ident S₁) (x₂ : Interface Ident S₂) (hDisjoint : Disjoint x₁.m x₂.m)
  : (product_constructed x₁ x₂) ⊒
      (x₁.clockedProduct x₂ hDisjoint).construct_module
  :=⟨inferInstance, Function.swap (φ₁ x₁ x₂),
    by
      intro s s' ⟨Hs₁, Hs₂, Hcs, Hcs'⟩
      apply Module.comp_refines.mk
      -- Inputs: the product consumes the same value at the same port and idles internally.
      -- Both recorded clocks are pinned to the shared one by `Hcs`/`Hcs'`, so the witness
      -- below keeps the states `φ`-related in every case.
      · intro ident mS V Hr
        exists ((mS.1.1, mS.2), (mS.1.2, mS.2)), ((mS.1.1, mS.2), (mS.1.2, mS.2))
        refine ⟨?_, by apply existSR_reflexive, ?_⟩
        by_cases Hm₁ : ident ∈ x₁.selectedInputs.map (·.port)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp Hm₁
          rw [PortMap.rw_rule_execution (construct_clockedProduct_input_left _ _ _ _ hp)] at Hr
          rw [PortMap.rw_rule_execution (product_constructed_input_left _ _ hDisjoint _ hp)]
          dsimp [Module.liftL] at Hr ⊢
          grind only
        by_cases Hm₂ : ident ∈ x₂.selectedInputs.map (·.port)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp Hm₂
          rw [PortMap.rw_rule_execution (construct_clockedProduct_input_right _ _ _ _ hp)] at Hr
          rw [PortMap.rw_rule_execution (product_constructed_input_right _ _ hDisjoint _ hp)]
          dsimp [Module.liftR] at Hr ⊢
          grind only
        by_cases Hc₁ : ident = x₁.clock
        · subst Hc₁
          rw [PortMap.rw_rule_execution (construct_clockedProduct_input_clock _ _ hDisjoint)] at Hr
          rw [PortMap.rw_rule_execution (product_constructed_input_clock _ _)]
          dsimp at Hr ⊢
          grind only
        -- A raw port. The `x₂.clock` input was erased from both modules, so it cannot fire.
        have Hc₂ : ¬(ident = x₂.clock) := by
          intro hcon
          subst hcon
          rw [PortMap.rw_rule_execution (by
            rw [PortMap.getIO_none _ _
              (construct_clockedProduct_input_find?_clock₂_none x₁ x₂ hDisjoint)])] at Hr
          simp at Hr
        rw [PortMap.rw_rule_execution (by
          rw [PortMap.getIO, construct_clockedProduct_input_raw]
          <;> grind only [= List.mem_map]
        )] at Hr
        rw [PortMap.rw_rule_execution (by
          rw [PortMap.getIO, product_constructed_input_raw]
          <;> grind only [= List.mem_map]
        )]
        by_cases Hx₁ : x₁.mInputs.contains ident
        · obtain ⟨x, Hx⟩ := AssocList.contains_find?_iff.mpr Hx₁
          rw [PortMap.rw_rule_execution (by
            rewrite [Hx, Option.map_some, Option.some_or, Option.getD_some, Function.comp_apply]
            dsimp [Module.liftL, Module.liftR]
          )] at Hr
          rw [PortMap.rw_rule_execution (by
            rewrite [Hx, Option.map_some, Option.some_or, Option.getD_some, Function.comp_apply]
            dsimp [Module.liftL, Module.liftR]
          )]
          dsimp at Hr ⊢
          grind only
        obtain Hx₁ : AssocList.find? ident x₁.mInputs = none := by grind only [AssocList.contains_find?_none_iff]
        by_cases Hx₂ : x₂.mInputs.contains ident
        · obtain ⟨x, Hx⟩ := AssocList.contains_find?_iff.mpr Hx₂
          rw [PortMap.rw_rule_execution (by
            rewrite [Hx₁, Option.map_none, Option.none_or, Hx, Option.map_some, Option.getD_some,
              Function.comp_apply]
            dsimp [Module.liftL, Module.liftR]
          )] at Hr
          rw [PortMap.rw_rule_execution (by
            rewrite [Hx₁, Option.map_none, Option.none_or, Hx, Option.map_some, Option.getD_some,
              Function.comp_apply]
            dsimp [Module.liftL, Module.liftR]
          )]
          dsimp at Hr ⊢
          grind only
        obtain Hx₂ : AssocList.find? ident x₂.mInputs = none := by grind only [AssocList.contains_find?_none_iff]
        rw [PortMap.rw_rule_execution (by
          rewrite [Hx₁, Hx₂, Option.map_none, Option.map_none, Option.none_or, Option.getD_none]
          dsimp
        )] at Hr
        simp at Hr
        dsimp only [Function.swap, φ₁]
        grind only
      -- Outputs: the product idles internally, then produces the same value.
      · intro ident mS V Hr
        exists s', ((mS.1.1, mS.2), (mS.1.2, mS.2))
        refine ⟨by apply existSR_reflexive, ?_, ?_⟩
        · by_cases Hm₁ : ident ∈ x₁.selectedOutputs.map (·.port)
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp Hm₁
            rw [PortMap.rw_rule_execution (construct_clockedProduct_output_left _ _ hDisjoint _ hp)] at Hr
            rw [PortMap.rw_rule_execution (product_constructed_output_left _ _ _ hp)]
            dsimp [Module.liftL] at Hr ⊢
            grind only
          by_cases Hm₂ : ident ∈ x₂.selectedOutputs.map (·.port)
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp Hm₂
            rw [PortMap.rw_rule_execution (construct_clockedProduct_output_right _ _ hDisjoint _ hp)] at Hr
            rw [PortMap.rw_rule_execution (product_constructed_output_right _ _ hDisjoint _ hp)]
            dsimp [Module.liftR] at Hr ⊢
            grind only
          rw [PortMap.rw_rule_execution (by
            rw [PortMap.getIO, construct_clockedProduct_output_raw _ _ hDisjoint _ Hm₁ Hm₂]
            <;> grind only [= List.mem_map]
          )] at Hr
          rw [PortMap.rw_rule_execution (by
            rw [PortMap.getIO, product_constructed_output_raw _ _ _ Hm₁ Hm₂]
            <;> grind only [= List.mem_map]
          )]
          by_cases Hx₁ : x₁.mOutputs.contains ident
          · obtain ⟨x, Hx⟩ := AssocList.contains_find?_iff.mpr Hx₁
            rw [PortMap.rw_rule_execution (by
              rewrite [Hx, Option.map_some, Option.some_or, Option.getD_some, Function.comp_apply]
              dsimp [Module.liftL, Module.liftR]
            )] at Hr
            rw [PortMap.rw_rule_execution (by
              rewrite [Hx, Option.map_some, Option.some_or, Option.getD_some, Function.comp_apply]
              dsimp [Module.liftL, Module.liftR]
            )]
            dsimp at Hr ⊢
            grind only
          obtain Hx₁ : x₁.mOutputs.find? ident = none := by grind only [AssocList.contains_find?_none_iff]
          by_cases Hx₂ : x₂.mOutputs.contains ident
          · obtain ⟨x, Hx⟩ := AssocList.contains_find?_iff.mpr Hx₂
            rw [PortMap.rw_rule_execution (by
              rewrite [Hx₁, Option.map_none, Option.none_or, Hx, Option.map_some, Option.getD_some,
                Function.comp_apply]
              dsimp [Module.liftL, Module.liftR]
            )] at Hr
            rw [PortMap.rw_rule_execution (by
              rewrite [Hx₁, Option.map_none, Option.none_or, Hx, Option.map_some, Option.getD_some,
                Function.comp_apply]
              dsimp [Module.liftL, Module.liftR]
            )]
            dsimp at Hr ⊢
            grind only
          obtain Hx₂ : x₂.mOutputs.find? ident = none := by grind only [AssocList.contains_find?_none_iff]
          rw [PortMap.rw_rule_execution (by
            rewrite [Hx₁, Hx₂, Option.map_none, Option.map_none, Option.none_or, Option.getD_none]
            dsimp
          )] at Hr
          simp at Hr
        · dsimp only [Function.swap, φ₁]
          grind only
      -- Internals: each internal rule of one component acts on that component's state part
      -- and leaves the shared clock alone, so the product can replay it in one step.
      · intro rule mS Hrule Hexec
        dsimp only [Interface.construct_module, Interface.clockedProduct, atomicMergeProduct,
          Module.product] at Hrule
        rw [List.mem_map] at Hrule
        obtain ⟨a, hmem, rfl⟩ := Hrule
        rw [List.mem_append] at hmem
        rcases hmem with hmem | hmem
        · rw [List.mem_map] at hmem
          obtain ⟨r, hr, rfl⟩ := hmem
          refine ⟨((mS.1.1, mS.2), (mS.1.2, mS.2)), ?_, ?_⟩
          · refine existSR.step _ _ _ (Module.liftL' (Module.liftL' r))
              (by
                grind only [atomicMergeProduct, Module.product,
                  Interface.construct_module, = List.mem_map, = List.mem_append]) ?_ (existSR.done _)
            dsimp only [Module.liftL'] at Hexec ⊢
            grind only
          · dsimp only [Module.liftL', Function.swap, φ₁] at Hexec ⊢
            grind only
        · rw [List.mem_map] at hmem
          obtain ⟨r, hr, rfl⟩ := hmem
          refine ⟨((mS.1.1, mS.2), (mS.1.2, mS.2)), ?_, ?_⟩
          · refine existSR.step _ _ _ (Module.liftR' (Module.liftL' r))
              (by
                grind only [atomicMergeProduct, Module.product,
                  Interface.construct_module, = List.mem_map, = List.mem_append]) ?_ (existSR.done _)
            dsimp only [Module.liftL', Module.liftR'] at Hexec ⊢
            grind only
          · dsimp only [Module.liftL', Module.liftR', Function.swap, φ₁] at Hexec ⊢
            grind only
    , by
      intro s Hs
      exists ((s.1.1, s.2), (s.1.2, s.2))
      dsimp [Function.swap, φ₁, Interface.construct_module, Interface.clockedProduct,
        atomicMergeProduct, Module.product, product_constructed] at Hs ⊢
      grind only
    ⟩

/-- Sequentializing a disjoint product agrees with the product of the sequentializations -/
theorem sequentialize_product {S₁ S₂ : Type}
    (x₁ : Interface Ident S₁) (x₂ : Interface Ident S₂) (hDisjoint : Disjoint x₁.m x₂.m)
  : (product_constructed x₁ x₂) ≡
    (x₁.clockedProduct x₂ hDisjoint).construct_module
  := ⟨sequentialize_product_lhs _ _ _, sequentialize_product_rhs _ _ _⟩

end Graphiti.Sequentialization
