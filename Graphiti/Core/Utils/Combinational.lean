/-
Copyright (c) 2025 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Emily Kobler
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Convert

/-!
# Finite signals for combinational circuits

Reusable operations on finite signal prefixes: strict information growth,
stability masks, masked agreement, selection, padding, delays, scans, and gates.
This layer depends only on list mathematics, not Graphiti modules or netlists.
-/

@[expose] public section

namespace Graphiti.Combinational
variable {α : Type _} {β : Type _}

theorem zipWith_take_min {γ : Type _} (l₁ : List α) (l₂ : List β) (n₁ n₂ : ℕ) (f : α → β → γ)
  : List.zipWith f (l₁.take n₁) (l₂.take n₂) = List.take (min n₁ n₂) (List.zipWith f l₁ l₂)
  := by
  rw [List.ext_getElem_iff]
  split_ands
  . grind only [= List.length_zipWith, = List.length_take]
  . intro i h₁ h₂
    simp only [List.getElem_zipWith, List.getElem_take]

lemma zip_take_min (l₁ : List α) (l₂ : List β) (n₁ n₂ : ℕ)
  : List.zip (l₁.take n₁) (l₂.take n₂) = List.take (min n₁ n₂) (l₁.zip l₂)
  := by unfold List.zip; apply zipWith_take_min

lemma take_zip (l₁ : List α) (l₂ : List β) (n : ℕ)
  : List.take n (List.zip l₁ l₂) = List.zip (List.take n l₁) (List.take n l₂)
  := by unfold List.zip; apply List.take_zipWith

/-- A mask of stable positions. At index `i`, require `delay ≤ i` and that the
last `delay` samples (ending at `i`) equal the current sample. For delay zero,
the window is empty and every position is marked true. -/
def stabilityMask [BEq α] (delay : Nat) (a : List α) : List Bool :=
  (List.range a.length).map
    (fun i => i >= delay ∧ ((a.take (i + 1)).drop (i + 1 - delay)).all (fun v => some v == a[i]?))

theorem length_stabilityMask [BEq α] (delay : Nat) (a : List α) :
    (stabilityMask delay a).length = a.length := by
      simp [List.length_range, stabilityMask]

theorem stabilityMask_nil [BEq α] (delay : Nat) :
    stabilityMask delay ([] : List α) = [] := by
      rfl

theorem getElem_stabilityMask [BEq α] (delay : Nat) (a : List α) (i : Nat)
    (hi : i < a.length) :
    (stabilityMask delay a)[i]'(by rw [length_stabilityMask]; assumption) =
      Bool.and (i >= delay) (((a.take (i + 1)).drop (i + 1 - delay)).all
        (fun v => some v == a[i]?)) := by
  unfold stabilityMask
  grind

theorem stable_of_stabilityMask_eq_true [BEq α] [LawfulBEq α] (delay : Nat) (a : List α) (i : Nat)
  (hi: i < a.length)
  (h_fw : (stabilityMask delay a)[i]'(by rw [length_stabilityMask]; assumption) = true)
  : delay ≤ i ∧ (∀ k, i - delay < k → k ≤ i → a[k]? = a[i]?)
  := by
  have Hfw_get := getElem_stabilityMask delay a i hi
  rw [Hfw_get] at h_fw
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h_fw
  simp only [getElem?_pos, true_and, h_fw, hi]
  intro k
  intro Hgt Hle
  have Hget := h_fw.right (a[k])
    (by
      rw [List.mem_iff_getElem?]
      use k - (i + 1 - delay)
      rw [List.getElem?_drop, List.getElem?_take]
      simp only [Option.ite_none_right_eq_some]
      split_ands
      . omega
      . rw [List.getElem?_eq_getElem]
        congr
        omega
        omega
    )
  rw [beq_iff_eq] at Hget
  grind only [= getElem?_pos]

theorem getElem_stabilityMask_of_isPrefix [BEq α] (delay : Nat) (s1 s2 : List α)
    (h : s1 <+: s2) (i : Nat) (hi : i < s1.length) :
    (stabilityMask delay s1)[i]'(by rw [length_stabilityMask]; assumption) =
      (stabilityMask delay s2)[i]'(by
        rw [length_stabilityMask]
        have := h.length_le
        omega) := by
      obtain ⟨t, ht⟩ := h;
      conv => enter [2, 1]; rw [← ht]
      rw [ getElem_stabilityMask, getElem_stabilityMask ];
      · rw [ List.take_append_of_le_length ];
        · grind;
        · grind;
      · grind;
      · assumption

theorem stabilityMask_isPrefix [BEq α] :
    ∀ delay : Nat, ∀ s1 s2 : List α,
    s1 <+: s2 →
    (stabilityMask delay s1) <+: (stabilityMask delay s2) := by
      intros delay s1 s2 hs1s2
      have h_filter_eq_take : stabilityMask delay s1 = (stabilityMask delay s2).take s1.length := by
        refine' List.ext_get _ _;
        · rw [ List.length_take, length_stabilityMask, length_stabilityMask ];
          rw [ Nat.min_eq_left ( hs1s2.length_le ) ];
        · intro n hn hn';
          simp only [length_stabilityMask] at hn
          convert getElem_stabilityMask_of_isPrefix delay s1 s2 hs1s2 n (by assumption);
          simp_all [length_stabilityMask]
      rw [h_filter_eq_take]
      apply List.take_prefix

theorem stabilityMask_take [BEq α] (l : List α) (delay i : ℕ)
  : (stabilityMask delay (List.take i l)) = List.take i (stabilityMask delay l)
  := by
  rw [List.ext_getElem_iff]
  split_ands
  . simp only [List.length_take, length_stabilityMask]
  . intro i' h₁ h₂
    rw [List.getElem_take]
    apply getElem_stabilityMask_of_isPrefix
    . apply List.take_prefix
    . rw [List.length_take, length_stabilityMask] at h₂
      rw [List.length_take]
      assumption

/-- Strict information growth: the old signal is a shorter prefix of the new one. -/
def IsStrictPrefix (s1 s2 : List α) : Prop :=
  s1.length < s2.length ∧ s1 = s2.take s1.length

infix:50 " <<: " => IsStrictPrefix

theorem IsStrictPrefix.isPrefix (s1 s2 : List α)
  : s1 <<: s2 → s1 <+: s2
  := by
  intro h
  rw [h.2]
  apply List.take_prefix

theorem isStrictPrefix_iff_isPrefix_and_ne (s1 s2 : List α)
  : s1 <<: s2 ↔ (s1 <+: s2 ∧ ¬s1 = s2)
  := by
  rw [List.prefix_iff_eq_take]
  unfold IsStrictPrefix
  constructor
  · grind
  · rintro ⟨h, hne⟩
    have hlen := congrArg List.length h
    simp only [List.length_take] at hlen
    have hlt : s1.length < s2.length := by
      by_contra hnot
      have heqlen : s1.length = s2.length := by omega
      simp_all [heqlen]
    grind

lemma isStrictPrefix_iff_isPrefix_and_length_lt (s1 s2 : List α)
  : s1 <<: s2 ↔ (s1 <+: s2 ∧ s1.length < s2.length)
  := by
  rw [List.prefix_iff_eq_take]
  simp only [IsStrictPrefix, and_comm]

/-- Pointwise conjunction of three stability masks, truncated to the shortest input. -/
def stabilityMask3 [BEq α] (delay: Nat) (a b c : List α) : List Bool :=
  List.zipWith Bool.and (stabilityMask delay a)
    (List.zipWith Bool.and (stabilityMask delay b) (stabilityMask delay c))

theorem length_stabilityMask3 [BEq α] :
  ∀ d, ∀ a b c : List α,
    List.length (stabilityMask3 d a b c) = min a.length (min b.length c.length)
  := by
    intros
    unfold stabilityMask3
    grind only [List.length_zipWith, length_stabilityMask]

lemma zipWith_isPrefix.{u, v, w} {α : Type u} {β : Type v} {γ : Type w} :
  ∀f: α → β → γ, ∀ a a': List α, ∀ b b' : List β,
  a <+: a' → b <+: b' → List.zipWith f a b <+: List.zipWith f a' b'
  := by
  intros f a a' b b' Ha Hb
  revert a' b b'
  induction a with
  | nil => simp
  | cons hd tl iH =>
    intro a' b b' Ha Hb
    rw [List.cons_prefix_iff] at Ha
    obtain ⟨tl', Ha', Ha⟩ := Ha
    subst_vars
    unfold List.zipWith
    cases b
    . simp
    . rename_i bHd bTl
      rw [List.cons_prefix_iff] at Hb
      obtain ⟨btl', Hb', Hb⟩ := Hb
      simp only
      grind only [= List.cons_prefix_cons]

lemma zipWith_isStrictPrefix_left.{u, v, w} {α : Type u} {β : Type v} {γ : Type w} :
  ∀f: α → β → γ, ∀ a a': List α, ∀ b : List β,
  a <<: a' → a.length < b.length → List.zipWith f a b <<: List.zipWith f a' b
  := by
  intros f a a' b H Hlen
  apply (isStrictPrefix_iff_isPrefix_and_ne (List.zipWith f a b) (List.zipWith f a' b)).mpr
  apply And.intro
  . apply zipWith_isPrefix
    apply IsStrictPrefix.isPrefix
    assumption
    apply List.prefix_rfl
  . intro Hzip
    obtain ⟨H, Hneq⟩ := (isStrictPrefix_iff_isPrefix_and_length_lt a a').mp H
    have H : (List.zipWith f a b).length = (List.zipWith f a' b).length := by rw [Hzip]
    rw [List.length_zipWith, List.length_zipWith] at H
    grind

theorem stabilityMask3_isPrefix_left [BEq α] :
  ∀ delay: Nat, ∀a a' b c : List α,
  stabilityMask delay a <+: stabilityMask delay a' →
  stabilityMask3 delay a b c <+: stabilityMask3 delay a' b c
  := by
  intros delay a a' b c H
  unfold stabilityMask3
  generalize (List.zipWith Bool.and (stabilityMask delay b) (stabilityMask delay c)) = v
  apply zipWith_isPrefix
  assumption
  apply List.prefix_rfl

/-- Prefix-length growth with agreement only at mask-true positions.
The mask must cover the entire longer signal. -/
def IsMaskedPrefix (filter : List Bool) (s1 s2 : List α) : Prop :=
  s1.length <= s2.length ∧ s2.length <= filter.length ∧
  (∀ i : Nat, i < s1.length → filter[i]? = some true → s1[i]? = s2[i]?)

notation s1 " <+:{" filter "}" s2:max => IsMaskedPrefix filter s1 s2

/-- Strict prefix-length growth with agreement only at mask-true positions. -/
def IsMaskedStrictPrefix (filter : List Bool) (s1 s2 : List α) : Prop :=
  s1.length < s2.length ∧ s2.length <= filter.length ∧
  (∀ i : Nat, i < s1.length → filter[i]? = some true → s1[i]? = s2[i]?)

notation s1 " <<:{" filter "}" s2:max => IsMaskedStrictPrefix filter s1 s2

theorem IsMaskedPrefix.mono_mask :
  ∀ f1 f2, ∀ s1 s2 : List α,
  IsMaskedPrefix f1 s1 s2 →
  f1 <+: f2 →
  IsMaskedPrefix f2 s1 s2
  := by
  intro f1 f2 s1 s2
  unfold IsMaskedPrefix
  intros H Hprefix
  obtain ⟨Hslen, Hfslen, Hfsubs⟩ := H
  and_intros
  . assumption
  . grind
  . intro i Hi Hf
    apply Hfsubs
    . assumption
    . rw [List.getElem?_eq_getElem] at Hf
      rotate_left
      next => grind

      rw [List.getElem?_eq_getElem]
      rotate_left
      next => grind

      simp at Hf
      simp
      rw [← Hf, List.IsPrefix.getElem]
      assumption

theorem IsMaskedStrictPrefix.mono_mask :
  ∀ f1 f2, ∀ s1 s2 : List α,
    s1 <<:{f1} s2 →
    f1 <+: f2 →
    s1 <<:{f2} s2
  := by
  intro f1 f2 s1 s2 h hmask
  have hprefix : IsMaskedPrefix f1 s1 s2 := by
    unfold IsMaskedStrictPrefix at h
    grind [IsMaskedPrefix]
  have := IsMaskedPrefix.mono_mask f1 f2 s1 s2 hprefix hmask
  unfold IsMaskedStrictPrefix IsMaskedPrefix at *
  grind

/-- Equal-length signals agreeing at mask-true positions; the mask has the same length. -/
def MaskedEq (filter : List Bool) (s1 s2 : List α) : Prop :=
  s1.length = s2.length ∧ filter.length = s1.length ∧
      (∀ i : Nat, filter[i]? = some true → s1[i]? = s2[i]?)

/-- Select from the first signal at mask-true positions and the second otherwise.
The result is truncated to the shortest of the three lists. -/
def select (lt lf : List α) (filter : List Bool) : List α :=
  List.zipWith (fun v p => if v then p.1 else p.2) filter (List.zip lt lf)

/-- Extend `l` toward `target` using samples from `pad` at matching indices.
Never truncate `l`; a short `pad` may leave the result shorter than `target`. -/
def padFrom (target : Nat) (pad l : List α) : List α :=
  l ++ ((pad.drop l.length).take (target - l.length))

theorem length_padFrom :
    ∀ t, ∀ p l : List α, p.length >= t → (padFrom t p l).length = max t l.length
  := by
    intros t p l h
    simp only [padFrom, List.length_append, List.length_take, List.length_drop]
    omega

theorem maskedEq_select :
  ∀ f, ∀ lt lf : List α, f.length = lt.length → lf.length >= lt.length →
    MaskedEq f lt (select lt lf f)
    := by
      intros f lt lf Hfl Hll
      unfold select
      split_ands
      . rw [List.length_zipWith, List.length_zip]
        omega
      . assumption
      . intros i Hf
        rw [List.getElem?_eq_some_iff] at Hf
        obtain ⟨Hi, Hf⟩ := Hf
        rw [(getElem?_pos _ _ (by omega))]
        rw [(getElem?_pos _ _ (by rw [List.length_zipWith, List.length_zip]; omega))]
        grind only [= List.getElem_zipWith, = List.getElem_zip]


lemma padFrom_eq_of_isPrefix (pad l : List α) (h : l <+: pad) :
    padFrom pad.length pad l = pad := by
      obtain ⟨ k, hk ⟩ := h;
      simp +decide [ hk.symm, padFrom ]

/-- Selection is a prefix of the fallback signal when both choices agree at
all mask-true positions present in all three lists. -/
lemma select_isPrefix_of_agree
    (carry pad : List α) (filter : List Bool)
    (h : ∀ (i : Nat) (hi_f : i < filter.length) (hi_c : i < carry.length)
           (hi_p : i < pad.length),
           filter[i] = true → carry[i] = pad[i]) :
    select carry pad filter <+: pad := by
      unfold select
      revert carry pad
      induction filter with
      | nil => simp
      | cons f fs ih =>
        intros carry pad h
        rcases carry with _ | ⟨c, carry⟩ <;>
          rcases pad with _ | ⟨p, pad⟩ <;> simp_all +decide
        constructor
        · intro hf
          apply h 0 <;> grind
        · apply ih
          intro i hi_f hi_c hi_p hi
          apply h (i + 1) <;> grind

/-- Delay by one sample, using `d` as the initial value. -/
def delay (d : α) (s : List α) : List α := d :: s
/-- Delay by `n` samples, initialized to `d`. -/
def delayN (n : Nat) (d : α) (s : List α) : List α := List.replicate n d ++ s

/-- Stateful scan: like scanl but drops the initial element, so the output
    has the same length as the input. Each output element depends on the
    previous state and the current input. -/
def scanlOutputs (f : β → α → β) (init : β) (l : List α) : List β :=
  (l.scanl f init).drop 1

theorem length_scanlOutputs (f : β → α → β) (init : β) (l : List α) :
    (scanlOutputs f init l).length = l.length := by
  unfold scanlOutputs; simp [List.length_drop, List.length_scanl]

theorem scanlOutputs_isPrefix (f : β → α → β) (init : β) (l l' : List α) :
    l <+: l' → scanlOutputs f init l <+: scanlOutputs f init l' := by
  intro h
  unfold scanlOutputs
  obtain ⟨t, ht⟩ := h; subst ht
  rw [List.scanl_append]
  simp only [List.drop_one, ne_eq, List.scanl_ne_nil, not_false_eq_true, List.tail_append_of_ne_nil,
    List.prefix_append]

theorem scanlOutputs_nil (f : β → α → β) (init : β) :
    scanlOutputs f init [] = [] := by
  unfold scanlOutputs; simp

theorem scanlOutputs_cons (f : β → α → β) (init : β) (a : α) (l : List α) :
    scanlOutputs f init (a :: l) = f init a :: scanlOutputs f (f init a) l := by
  unfold scanlOutputs
  simp [List.scanl_cons, List.drop_cons]
  rw [←@List.cons_head_tail _ (List.scanl f (f init a) l)  (by apply List.scanl_ne_nil)]
  rw [List.head_scanl, List.tail_cons]

theorem getElem_scanlOutputs (f : β → α → β) (init : β) (l : List α)
    (i : Nat) (hi : i < (scanlOutputs f init l).length) :
    (scanlOutputs f init l)[i] = (List.take (i + 1) l).foldl f init := by
  simp only [scanlOutputs]
  simp only [List.getElem_drop, List.length_scanl] at *
  conv => enter [1, 2]; rw [Nat.add_comm]
  rw [List.getElem_scanl]

lemma getElem_succ_scanlOutputs (f : β → α → β) (init : β) (l : List α)
    (i : Nat) (hi : i + 1 < (scanlOutputs f init l).length)
  : (scanlOutputs f init l)[i + 1] =
      f ((scanlOutputs f init l)[i]) (l[i + 1]'(by grind only [length_scanlOutputs]))
  := by
  simp only [scanlOutputs]
  rw [List.getElem_drop, List.getElem_drop]
  conv => lhs; lhs; rw [Nat.add_comm]
  conv => rhs; lhs; lhs; rw [Nat.add_comm]
  rw [List.getElem_succ_scanl]

-- TODO: dunno if these should really be here...
def not (s : List Bool) : List Bool := s.map Bool.not
def and (s1 s2 : List Bool) : List Bool := List.zipWith Bool.and s1 s2
def or (s1 s2 : List Bool) : List Bool := List.zipWith Bool.or s1 s2
def xor (s1 s2 : List Bool) : List Bool := List.zipWith Bool.xor s1 s2
def nand (s1 s2 : List Bool) : List Bool := not <| and s1 s2

theorem not_isPrefix (l₁ l₁': List Bool) (h : l₁ <+: l₁')
  : not l₁ <+: not l₁' := List.IsPrefix.map _ h

theorem nand_isPrefix (l₁ l₁' l₂ l₂' : List Bool)
  : l₁ <+: l₁' → l₂ <+: l₂' → (nand l₁ l₂) <+: (nand l₁' l₂')
  := by
  intro h1 h2
  unfold nand
  apply not_isPrefix
  apply zipWith_isPrefix
  <;> assumption

theorem zip_isPrefix {γ : Type _} (l₁ l₁' : List α) (l₂ l₂' : List γ) :
    l₁ <+: l₁' → l₂ <+: l₂' → List.zip l₁ l₂ <+: List.zip l₁' l₂' := by
  unfold List.zip
  apply zipWith_isPrefix

theorem dropLast_isPrefix (l l' : List α) :
    l <+: l' → l.dropLast <+: l'.dropLast := by
  intro h
  obtain ⟨t, ht⟩ := h; subst ht
  simp only [List.dropLast_append, List.isEmpty_iff]
  cases t <;> dsimp
  . simp
  . apply List.IsPrefix.trans
    . apply List.dropLast_prefix
    . apply List.prefix_append

end Graphiti.Combinational
