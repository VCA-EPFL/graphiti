import Graphiti.Projects.CombinationalStream
import Graphiti.Projects.LICircuits_scratch

namespace Graphiti.LICircuits.Wire

open Graphiti.LICircuits.Scratch
open Graphiti.CombModule
open Graphiti.CombModule.List
open Batteries (AssocList)
open List

-- ===========================================================================
-- Baseline pieces copied verbatim from LICircuits.lean (lines 58-235), which
-- do NOT depend on the broken `refines'` proof later in that file. We can't
-- `import` LICircuits.lean directly since it currently fails to build (real,
-- pre-existing errors around its own `refines'` proof for the wire/h2t_t2h
-- refinement, unrelated to anything here).
-- ===========================================================================

abbrev N := List Nat
theorem to_tokens_length (d : DV) (v r : D) (v0 r0 : Bool) :
    (to_tokens d v r v0 r0).length = min d.length (min v.length r.length) := by
  induction d generalizing v r v0 r0 with
  | nil => simp [to_tokens]
  | cons dh dt ih =>
    cases v with
    | nil => simp [to_tokens]
    | cons vh vt =>
      cases r with
      | nil => simp [to_tokens]
      | cons rh rt =>
        simp [to_tokens, ih]

-- taking a common prefix-length from a list and from something it's a prefix of agree
theorem take_eq_of_prefix_of_le {α : Type _} (l1 l2 : List α) (h : l1 <+: l2) (n : Nat)
    (hn : n ≤ l1.length) : l1.take n = l2.take n := by
  obtain ⟨t, ht⟩ := h
  rw [← ht, List.take_append_of_le_length hn]

-- to_tokens monotonicity (ported, LICircuits.lean:182-210)
theorem to_tokens_mono_aux :
    ∀ (d1 d2 : DV) (v1 v2 r1 r2 : D) (v0 r0 : Bool),
      d1 <+: d2 → v1 <+: v2 → r1 <+: r2 →
      to_tokens d1 v1 r1 v0 r0 <+: to_tokens d2 v2 r2 v0 r0 := by
  intro d1
  induction d1 with
  | nil => intro d2 v1 v2 r1 r2 v0 r0 hd hv hr; simp [to_tokens]
  | cons dh1 dt1 ih =>
    intro d2 v1 v2 r1 r2 v0 r0 hd hv hr
    obtain ⟨td, rfl⟩ := hd
    cases v1 with
    | nil => simp [to_tokens]
    | cons vh1 vt1 =>
      obtain ⟨tv, rfl⟩ := hv
      cases r1 with
      | nil => simp [to_tokens]
      | cons rh1 rt1 =>
        obtain ⟨tr, rfl⟩ := hr
        simp only [to_tokens, List.cons_append]
        apply List.cons_prefix_cons.mpr
        refine ⟨rfl, ?_⟩
        exact ih (dt1 ++ td) vt1 (vt1 ++ tv) rt1 (rt1 ++ tr) vh1 rh1
          (List.prefix_append _ _) (List.prefix_append _ _) (List.prefix_append _ _)

theorem to_tokens_mono (d1 d2 : DV) (v1 v2 r1 r2 : D) (hd : d1 <+: d2) (hv : v1 <+: v2)
    (hr : r1 <+: r2) : to_tokens d1 v1 r1 <+: to_tokens d2 v2 r2 :=
  to_tokens_mono_aux d1 d2 v1 v2 r1 r2 false false hd hv hr

-- to_tokens truncation (ported, LICircuits_scratch.lean)
theorem to_tokens_eq_of_minLen_eq (d : DV) (v r_old r_new : D) (hr : r_old <+: r_new)
    (hlen : min d.length (min v.length r_old.length) = min d.length (min v.length r_new.length)) :
    to_tokens d v r_old = to_tokens d v r_new := by
  set n := min d.length (min v.length r_old.length) with hn_def
  have hd : n ≤ d.length := by rw [hn_def]; exact Nat.min_le_left _ _
  have hv : n ≤ v.length := by
    rw [hn_def]; exact le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have hr_old : n ≤ r_old.length := by
    rw [hn_def]; exact le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  have hr_new : n ≤ r_new.length := by
    rw [hlen]; exact le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  have hlen_old : (to_tokens d v r_old).length = n := by
    rw [to_tokens_length]
  have hlen_new : (to_tokens d v r_new).length = n := by
    rw [to_tokens_length, ← hlen]
  have step_old : to_tokens (d.take n) (v.take n) (r_old.take n) false false = to_tokens d v r_old := by
    rw [to_tokens_take n d v r_old false false hd hv hr_old, List.take_of_length_le (le_of_eq hlen_old)]
  have step_new : to_tokens (d.take n) (v.take n) (r_new.take n) false false = to_tokens d v r_new := by
    rw [to_tokens_take n d v r_new false false hd hv hr_new, List.take_of_length_le (le_of_eq hlen_new)]
  calc to_tokens d v r_old
      = to_tokens (d.take n) (v.take n) (r_old.take n) false false := step_old.symm
    _ = to_tokens (d.take n) (v.take n) (r_new.take n) false false := by
        rw [take_eq_of_prefix_of_le r_old r_new hr n hr_old]
    _ = to_tokens d v r_new := step_new

theorem token_to_stalled_token_length_le (data : Tok) (ready : D) (c : Nat) :
    (token_to_stalled_token data ready c).length ≤ ready.length := by
  induction data, ready, c using token_to_stalled_token.induct
  · simp [token_to_stalled_token]
  · simp [token_to_stalled_token]
  · rename_i c x xs r rs hcond ih
    simpa only [token_to_stalled_token, if_pos hcond] using ih
  · rename_i c x xs r rs hcond ih1 ih2
    simp only [token_to_stalled_token, if_neg hcond]
    by_cases hr : r || x.isNone
    · simp only [if_pos hr, List.length_cons]
      omega
    · simp only [if_neg hr, List.length_cons]
      omega

-- credit-conservation: output length >= data length (given enough credit)
theorem token_to_stalled_token_length_ge (data : Tok) (ready : D) (c : Nat) :
    data.length ≤ ready.length + c → (token_to_stalled_token data ready c).length + c ≥ data.length := by
  induction data, ready, c using token_to_stalled_token.induct
  · intro h
    simp [token_to_stalled_token]
  · rename_i data c hne
    intro h
    simp only [token_to_stalled_token, List.length_nil] at h ⊢
    omega
  · rename_i c x xs r rs hcond ih
    intro h
    have hc0 : c ≠ 0 := by
      intro hc0; subst hc0; simp at hcond
    simp only [token_to_stalled_token, if_pos hcond, List.length_cons]
    simp only [List.length_cons] at h
    have h' : xs.length ≤ (r :: rs).length + (c - 1) := by
      simp only [List.length_cons]; omega
    have := ih h'
    omega
  · rename_i c x xs r rs hcond ih1 ih2
    intro h
    simp only [token_to_stalled_token, if_neg hcond]
    simp only [List.length_cons] at h
    by_cases hr : r || x.isNone
    · simp only [if_pos hr, List.length_cons]
      have h' : xs.length ≤ rs.length + c := by omega
      have := ih1 h'
      omega
    · simp only [if_neg hr, List.length_cons]
      have h' : (x :: xs).length ≤ rs.length + (c + 1) := by
        simp only [List.length_cons]; omega
      have := ih2 h'
      simp only [List.length_cons] at this
      omega

-- data-growth monotonicity
theorem token_to_stalled_token_mono_data (data : Tok) (ready : D) (c : Nat) :
    ∀ data2, data <+: data2 →
      token_to_stalled_token data ready c <+: token_to_stalled_token data2 ready c := by
  induction data, ready, c using token_to_stalled_token.induct
  · intro data2 hdata2
    simp [token_to_stalled_token]
  · rename_i data c hne
    intro data2 hdata2
    simp [token_to_stalled_token]
  · rename_i c x xs r rs hcond ih
    intro data2 hdata2
    obtain ⟨t, rfl⟩ := hdata2
    simp only [List.cons_append, token_to_stalled_token, if_pos hcond]
    exact ih (xs ++ t) (List.prefix_append _ _)
  · rename_i c x xs r rs hcond ih1 ih2
    intro data2 hdata2
    obtain ⟨t, rfl⟩ := hdata2
    simp only [List.cons_append, token_to_stalled_token, if_neg hcond]
    by_cases hr : r || x.isNone
    · simp only [if_pos hr]
      exact List.cons_prefix_cons.mpr ⟨rfl, ih1 (xs ++ t) (List.prefix_append _ _)⟩
    · simp only [if_neg hr]
      exact List.cons_prefix_cons.mpr
        ⟨rfl, ih2 (x :: (xs ++ t)) (List.cons_prefix_cons.mpr ⟨rfl, List.prefix_append _ _⟩)⟩

-- ready-capped -> invariant under data growth
theorem token_to_stalled_token_eq_of_capped (data1 data2 : Tok) (ready : D) (c : Nat)
    (hsub : data1 <+: data2)
    (hcap : (token_to_stalled_token data1 ready c).length = ready.length) :
    token_to_stalled_token data1 ready c = token_to_stalled_token data2 ready c := by
  obtain ⟨t, ht⟩ := token_to_stalled_token_mono_data data1 ready c data2 hsub
  have hle2 := token_to_stalled_token_length_le data2 ready c
  have hsum := congrArg List.length ht
  simp only [List.length_append] at hsum
  have hlent : t.length = 0 := by omega
  have ht0 : t = [] := List.length_eq_zero_iff.mp hlent
  rw [ht0, List.append_nil] at ht
  exact ht

-- stalled token unchanged -> to_tokens unchanged (converse direction)
theorem to_tokens_eq_of_stalled_eq (d : DV) (v r_old r_new : D) (hr : r_old <+: r_new)
    (hg : token_to_stalled_token (to_tokens d v r_old) r_old
        = token_to_stalled_token (to_tokens d v r_new) r_new) :
    to_tokens d v r_old = to_tokens d v r_new := by
  by_contra hne
  obtain ⟨t, ht⟩ := hr
  have hrlen : r_old.length ≤ r_new.length := by rw [← ht]; simp
  have hmono : min d.length (min v.length r_old.length)
      ≤ min d.length (min v.length r_new.length) := by omega
  have hlt : min d.length (min v.length r_old.length)
      < min d.length (min v.length r_new.length) := by
    rcases hmono.lt_or_eq with h | h
    · exact h
    · exact absurd (to_tokens_eq_of_minLen_eq d v r_old r_new ⟨t, ht⟩ h) hne
  have hbottleneck : min d.length (min v.length r_old.length) = r_old.length := by omega
  have hg_old_len : (to_tokens d v r_old).length = r_old.length := by
    rw [to_tokens_length, hbottleneck]
  have hle_old := token_to_stalled_token_length_le (to_tokens d v r_old) r_old 0
  have hge_old := token_to_stalled_token_length_ge (to_tokens d v r_old) r_old 0
    (by rw [hg_old_len]; omega)
  have hnew_len_le : (to_tokens d v r_new).length ≤ r_new.length := by
    rw [to_tokens_length]; omega
  have hge_new := token_to_stalled_token_length_ge (to_tokens d v r_new) r_new 0
    (by omega)
  rw [to_tokens_length] at hge_new
  have hglen := congrArg List.length hg
  omega

def token_compact (s : Tok) : DV := s.reduceOption -- removes none from Tok
theorem vr_stable_extend_r (v : D) : ∀ (r r' : D) (vstay rstay : Bool),
    v.length ≤ r.length → r <+: r' → vr_stable v r vstay rstay → vr_stable v r' vstay rstay := by
  induction v with
  | nil => intro r r' vstay rstay _ _ _; trivial
  | cons v0 vs ih =>
    intro r r' vstay rstay hvr hpre hstable
    cases r with
    | nil => simp only [List.length_nil, List.length_cons] at hvr; omega
    | cons r0 rs =>
      obtain ⟨c, hc⟩ := hpre
      have hr'_eq : r' = r0 :: (rs ++ c) := by rw [← hc, List.cons_append]
      rw [hr'_eq]
      simp only [vr_stable] at hstable ⊢
      obtain ⟨hv0, hr0, hrest⟩ := hstable
      refine ⟨hv0, hr0, ?_⟩
      have hvs : vs.length ≤ rs.length := by
        simp only [List.length_cons] at hvr; omega
      have hrspre : rs <+: (rs ++ c) := ⟨c, rfl⟩
      split_ifs at hrest ⊢ with h1 h2
      · exact ih rs (rs ++ c) false false hvs hrspre hrest
      · exact ih rs (rs ++ c) false true hvs hrspre hrest
      · exact ih rs (rs ++ c) true false hvs hrspre hrest


theorem dvr_stable_drop (d : DV) (v r : D) (d0 : BitVec 32) (vstay rstay : Bool) (n : Nat) :
    n ≤ d.length → n ≤ v.length → n ≤ r.length →
    dvr_stable d v r d0 vstay rstay →
    ∃ d0' vstay' rstay', dvr_stable (d.drop n) (v.drop n) (r.drop n) d0' vstay' rstay' := by
  induction n generalizing d v r d0 vstay rstay with
  | zero => intro _ _ _ hstable; exact ⟨d0, vstay, rstay, by simpa using hstable⟩
  | succ n ih =>
    intro hd hv hr hstable
    cases d with
    | nil => simp at hd
    | cons d1 ds =>
    cases v with
    | nil => simp at hv
    | cons v0 vs =>
    cases r with
    | nil => simp at hr
    | cons r0 rs =>
      simp only [dvr_stable] at hstable
      obtain ⟨-, -, -, hrest⟩ := hstable
      simp only [List.drop_succ_cons]
      have hd' : n ≤ ds.length := by simp only [List.length_cons] at hd; omega
      have hv' : n ≤ vs.length := by simp only [List.length_cons] at hv; omega
      have hr' : n ≤ rs.length := by simp only [List.length_cons] at hr; omega
      by_cases h1 : (r0 == v0) = true
      · rw [if_pos h1] at hrest
        exact ih ds vs rs d1 false false hd' hv' hr' hrest
      · by_cases h2 : r0 = true ∧ v0 = false
        · rw [if_neg h1, if_pos h2] at hrest
          exact ih ds vs rs d1 false true hd' hv' hr' hrest
        · rw [if_neg h1, if_neg h2] at hrest
          exact ih ds vs rs d1 true false hd' hv' hr' hrest

-- single step of the recurse branch, independent of the incoming (d0,vstay,rstay)
theorem to_tokens_token_valid_round_trip2 (d : DV) (v r : D)
     (hstable : vr_stable v r) :
    List.take (min v.length (min d.length r.length)) v
      = List.take (min v.length (min d.length r.length))
          (token_valid (token_to_stalled_token (to_tokens d v r) r)) := by
  set n := min (min v.length d.length) r.length with hn_def
  have hn_eq : min v.length (min d.length r.length) = n := by rw [hn_def]; omega
  rw [hn_eq]
  have hv : n ≤ v.length := by
    rw [hn_def]; exact le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  have hd : n ≤ d.length := by
    rw [hn_def]; exact le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  have hr : n ≤ r.length := by
    rw [hn_def]; exact Nat.min_le_right _ _
  have hstable' : vr_stable (v.take n) (r.take n) := vr_stable_take v r n false false hstable
  have hTlen : (to_tokens d v r).length ≤ n := by
    obtain ⟨h1, h2, h3⟩ := to_tokens_length_le d v r false false
    rw [hn_def]
    omega
  have step1 := to_tokens_take n d v r false false hd hv hr
  have step2 : (to_tokens d v r).take n = to_tokens d v r := List.take_of_length_le hTlen
  have htok_eq : to_tokens (d.take n) (v.take n) (r.take n) = to_tokens d v r := by
    rw [step1, step2]
  have hmain := main_dichotomy (v.take n) (r.take n) (d.take n)
    (by rw [List.length_take, List.length_take]; omega)
    (by rw [List.length_take, List.length_take]; omega)
    hstable'
  rw [htok_eq] at hmain
  have hprefix := token_to_stalled_token_take_ready (to_tokens d v r) r 0 n hr
  have hlen' : (token_to_stalled_token (to_tokens d v r) (r.take n) 0).length = n := by
    have h1 : (token_valid (token_to_stalled_token (to_tokens d v r) (r.take n) 0)).length = n := by
      rw [hmain, List.length_take]
      omega
    simpa [token_valid] using h1
  have heq2 : token_to_stalled_token (to_tokens d v r) (r.take n) 0
      = (token_to_stalled_token (to_tokens d v r) r 0).take n := by
    rw [List.prefix_iff_eq_take.mp hprefix, hlen']
  calc v.take n = token_valid (token_to_stalled_token (to_tokens d v r) (r.take n) 0) := hmain.symm
    _ = token_valid ((token_to_stalled_token (to_tokens d v r) r 0).take n) := by rw [heq2]
    _ = (token_valid (token_to_stalled_token (to_tokens d v r) r 0)).take n :=
        token_valid_take _ n

theorem stalled_token_eq_forces_data_hold
    (d : DV) (v v' r : D) (hpre : v <+: v')
    (hv_stable : vr_stable v r) (hv'_stable : vr_stable v' r)
    (hdvr : dvr_stable d v' r)
    (hg_eq : token_to_stalled_token (to_tokens d v r) r
           = token_to_stalled_token (to_tokens d v' r) r) :
    d.take (min d.length (min v'.length r.length))
      = d.take (min d.length (min v.length r.length)) ++
        List.replicate (min d.length (min v'.length r.length) - min d.length (min v.length r.length))
          ((d.take (min d.length (min v.length r.length))).getLastD default) := by
  have hvlen : v.length ≤ v'.length := hpre.length_le
  by_cases hbneck : v.length ≤ min d.length r.length
  · -- hard case: v was the bottleneck, try route 2
    sorry
  · -- v was NOT the bottleneck: growing v doesn't change n
    push Not at hbneck
    have hn_eq : min d.length (min v'.length r.length) = min d.length (min v.length r.length) := by
      omega
    rw [hn_eq]
    simp

----------------------------------------------------------------------------
-- ported `to_tokens_filled`/`token_data` content-correctness chain from LICircuits_scratch.lean
----------------------------------------------------------------------------

def handshake_to_token_m (s : String := "") : StringModule (Named s (DV × D × D)) := -- (d, v, r)
  { inputs := [(↑"di", ⟨ Named s!"{s}.di" DV, λ s tt s' => s.1 <<: tt ∧ s'.1 = tt ∧ s'.2 = s.2 ∧ dvr_stable' tt s.2.1 s.2.2⟩),
               (↑"vi", ⟨ Named s!"{s}.vi" D, λ s tt s' => s.2.1 <<: tt ∧ s'.2.1 = tt ∧ s'.1 = s.1 ∧ s'.2.2 = s.2.2 ∧ dvr_stable' s.1 tt s.2.2⟩)].toAssocList,
    outputs := [(↑"Do", ⟨ Named s!"{s}.Do" Tok, λ s tt s' => s = s' ∧ tt = to_tokens s.1 s.2.1 s.2.2⟩),
                (↑"ri", ⟨ Named s!"{s}.ri" D, λ s tt s' => s = s' ∧ tt = s.2.2 ⟩)].toAssocList
    internals := [λ s s' => s.2.2 <+: s'.2.2 ∧ dvr_stable' s'.1 s'.2.1 s'.2.2 ∧ s'.1 = s.1 ∧ s'.2.1 = s.2.1]
    init_state := λ s => s = default
  }

def token_to_handshake_m (s : String := "") : StringModule (Named s (Tok × D × DV)) := -- (Di , r, d)
  { inputs := [(↑"Di", ⟨ Named s!"{s}.Di" Tok, λ s tt s' => s.1 <<: tt ∧ s'.1 = tt ∧ s'.2.1 = s.2.1 ∧ s'.2.2 = s.2.2⟩),
               (↑"ro", ⟨ Named s!"{s}.ro" D, λ s tt s' => s.2.1 <<: tt ∧ s'.2.1 = tt ∧ s'.1 = s.1 ∧ s'.2.2 = s.2.2 ∧
                          dvr_stable' s.2.2 (token_valid (token_to_stalled_token s.1 tt)) tt ⟩)].toAssocList,
    outputs := [(↑"do", ⟨ Named s!"{s}.do" DV, λ s tt s' => s.1 = s'.1 ∧ s.2.1 = s'.2.1 ∧ s.2.2 <<: tt ∧ token_data (token_to_stalled_token s.1 s.2.1) s'.2.2 ∧  s'.2.2 = tt ⟩),
                (↑"vo", ⟨ Named s!"{s}.vo" D, λ s tt s' => s = s' ∧ tt = token_valid (token_to_stalled_token s.1 s.2.1)⟩)].toAssocList
    init_state := λ s => s = default
  }

-- ===========================================================================
-- wire_m / wire_s / wire_top_m: the abstract spec side (a plain wire that just
-- truncates to whatever length all three of di/vi/ro have reached so far).
-- Copied verbatim from LICircuits.lean (lines 754-814).
-- ===========================================================================

def wire_m (s : String := "") : StringModule (Named s (DV × (D × D))) :=
{ inputs := [(↑"di", ⟨ Named s!"{s}.di" DV, λ s tt s' => s.1 <<: tt ∧ s'.1 = tt ∧ s'.2.1 = s.2.1 ∧ s'.2.2 = s.2.2 ∧ dvr_stable' tt s.2.1 s.2.2⟩),
            (↑"vi", ⟨ Named s!"{s}.vi" D, λ s tt s' => s.2.1 <<: tt ∧ s'.2.1 = tt ∧ s'.1 = s.1 ∧ s'.2.2 = s.2.2 ∧ dvr_stable' s.1 tt s.2.2 ∧ vr_stable tt s.2.2⟩),
            (↑"ro", ⟨ Named s!"{s}.ro" D, λ s tt s' => s.2.2 <<: tt ∧ s'.2.2 = tt ∧ s'.1 = s.1 ∧ s'.2.1 = s.2.1 ∧ dvr_stable' s.1 s.2.1 tt ∧ vr_stable s.2.1 tt⟩)].toAssocList, -- Note : added to match the T2H rule
  outputs := [(↑"dto", ⟨ Named s!"{s}.dto" DV, λ s tt s' => s = s' ∧ tt = s.1.take (min s.1.length (min s.2.1.length s.2.2.length)) ⟩),
              (↑"vo", ⟨ Named s!"{s}.vo" D, λ s tt s' => s = s' ∧ tt = s.2.1.take (min s.1.length (min s.2.1.length s.2.2.length)) ⟩),
              (↑"ri", ⟨ Named s!"{s}.ri" D, λ s tt s' => s = s' ∧ tt = s.2.2 ⟩)].toAssocList
  init_state := λ s => s = default
}

def wire_s := [graphEnv|
    di [type="io"];
    vi [type="io"];
    ro [type="io"];

    dto [type="io"];
    vo [type="io"];
    ri [type="io"];

    wire [type="wire_m", typeImp=$(⟨_, wire_m "wire"⟩)];

    di -> wire [to="di"];
    vi -> wire [to="vi"];
    ro -> wire [to="ro"];

    wire -> dto [from="dto"];
    wire -> vo [from="vo"];
    wire -> ri [from="ri"];
  ]

def wire_s_lowered := wire_s.1.lower_TR |>.get rfl

def env_wire := wire_s.2

@[drenv] theorem find?_wire_m : (Batteries.AssocList.find? "wire_m" env_wire) = .some ⟨_, wire_m "wire"⟩ := rfl

seal env_wire in
def_module wire_top_m_t : Type :=
  [T| wire_s_lowered, env_wire.find? ]
reduction_by
  dsimp [wire_s_lowered]
  dsimp -failIfUnchanged [drunfold_defs, toString, reduceAssocListfind?, reduceListPartition]
  dsimp -failIfUnchanged [reduceExprHighLower, reduceExprHighLowerProdTR, reduceExprHighLowerConnTR]
  dsimp [ ExprHigh.uncurry, ExprLow.build_module_expr, ExprLow.build_module_type, ExprLow.build_module, ExprLow.build_module', toString]
  simp only [drenv]
  dsimp

seal env_wire in
def_module wire_top_m : StringModule wire_top_m_t :=
  [e| wire_s_lowered, env_wire.find? ]
reduction_by
       dsimp [wire_s_lowered]
       (dsimp -failIfUnchanged [drunfold_defs, toString, reduceAssocListfind?, reduceListPartition]
        dsimp -failIfUnchanged [reduceExprHighLower, reduceExprHighLowerProdTR, reduceExprHighLowerConnTR]
        dsimp [ ExprHigh.uncurry, ExprLow.build_module_expr, ExprLow.build_module_type, ExprLow.build_module, ExprLow.build_module', toString]
        rw [rw_opaque (by simp only [drenv]; rfl)]; dsimp
        dsimp [Module.renamePorts, Module.mapPorts2, Module.mapOutputPorts, Module.mapInputPorts, reduceAssocListfind?]
        simp (disch := decide) only [AssocList.bijectivePortRenaming_invert]
        dsimp [Module.product]
        dsimp [wire_m, reduceAssocListfind?, drcompute]
        )

-- ===========================================================================
-- NEW: buffer_D_m / buffer_DV_m -- flexible slack buffers (FIFO-style, same
-- shape as the existing Tok-typed `buffer_spec_m`), retyped to D and DV so we
-- can buffer t2h's `vo` (D) and `do` (DV) outputs individually.
-- ===========================================================================

def buffer_D_m (s : String := "") : StringModule (Named s (D × D)) :=
 {
  inputs := [(↑"in", ⟨ Named s!"{s}.in" D, λ s tt s' => s.1 <<: tt ∧ s'.1 = tt ∧ s'.2 = s.2 ⟩)].toAssocList,
  outputs := [(↑"out", ⟨ Named s!"{s}.out" D, λ s tt s' => s.2 <+: tt ∧ tt <+: s.1 ∧ s'.2 = tt ∧ s'.1 = s.1⟩)].toAssocList,
  init_state := λ s => s = default
 }

def buffer_DV_m (s : String := "") : StringModule (Named s (DV × DV)) :=
 {
  inputs := [(↑"in", ⟨ Named s!"{s}.in" DV, λ s tt s' => s.1 <<: tt ∧ s'.1 = tt ∧ s'.2 = s.2 ⟩)].toAssocList,
  outputs := [(↑"out", ⟨ Named s!"{s}.out" DV, λ s tt s' => s.2 <+: tt ∧ tt <+: s.1 ∧ s'.2 = tt ∧ s'.1 = s.1⟩)].toAssocList,
  init_state := λ s => s = default
 }

-- ===========================================================================
-- NEW: h2t_t2h_buf_s -- same as LICircuits.lean's h2t_t2h_s (lines 816-837),
-- but with buf_d/buf_v inserted on t2h's own do/vo outputs before they reach
-- the graph's external dto/vo ports.
-- ===========================================================================

def h2t_t2h_buf_s := [graphEnv|
    di [type="io"];
    vi [type="io"];
    ro [type="io"];

    dto [type="io"];
    vo [type="io"];
    ri [type="io"];

    h2t [type="handshake_to_token_m", typeImp=$(⟨_, handshake_to_token_m "h2t"⟩)];
    t2h [type="token_to_handshake_m", typeImp=$(⟨_, token_to_handshake_m "t2h"⟩)];
    buf_d [type="buffer_DV_m", typeImp=$(⟨_, buffer_DV_m "buf_d"⟩)];
    buf_v [type="buffer_D_m", typeImp=$(⟨_, buffer_D_m "buf_v"⟩)];

    di -> h2t [to="di"];
    vi -> h2t [to="vi"];
    h2t -> ri [from="ri"];

    h2t -> t2h [from="Do",to="Di"];

    t2h -> buf_d [from="do",to="in"];
    t2h -> buf_v [from="vo",to="in"];

    buf_d -> dto [from="out"];
    buf_v -> vo [from="out"];

    ro -> t2h [to="ro"];
  ]

def h2t_t2h_buf_s_lowered := h2t_t2h_buf_s.1.extract ["t2h", "h2t", "buf_d", "buf_v"] |>.get rfl |>.1.lower_TR |>.get rfl

def env_h2t_t2h_buf := h2t_t2h_buf_s.2

@[drenv] theorem find?_handshake_to_token_m : (Batteries.AssocList.find? "handshake_to_token_m" env_h2t_t2h_buf) = .some ⟨_, handshake_to_token_m "h2t"⟩ := rfl
@[drenv] theorem find?_token_to_handshake_m : (Batteries.AssocList.find? "token_to_handshake_m" env_h2t_t2h_buf) = .some ⟨_, token_to_handshake_m "t2h"⟩ := rfl
@[drenv] theorem find?_buffer_DV_m : (Batteries.AssocList.find? "buffer_DV_m" env_h2t_t2h_buf) = .some ⟨_, buffer_DV_m "buf_d"⟩ := rfl
@[drenv] theorem find?_buffer_D_m : (Batteries.AssocList.find? "buffer_D_m" env_h2t_t2h_buf) = .some ⟨_, buffer_D_m "buf_v"⟩ := rfl

seal env_h2t_t2h_buf in
def_module h2t_t2h_buf_m_t : Type :=
  [T| h2t_t2h_buf_s_lowered, env_h2t_t2h_buf.find? ]
reduction_by
  dsimp [h2t_t2h_buf_s_lowered]
  dsimp -failIfUnchanged [drunfold_defs, toString, reduceAssocListfind?, reduceListPartition]
  dsimp -failIfUnchanged [reduceExprHighLower, reduceExprHighLowerProdTR, reduceExprHighLowerConnTR]
  dsimp [ ExprHigh.uncurry, ExprLow.build_module_expr, ExprLow.build_module_type, ExprLow.build_module, ExprLow.build_module', toString]
  simp only [drenv]
  dsimp

-- state shape: Named "buf_v" (D × D) × Named "buf_d" (DV × DV) × Named "h2t" (DV × D × D) × Named "t2h" (Tok × D × DV)

seal env_h2t_t2h_buf in
def_module h2t_t2h_buf_m : StringModule h2t_t2h_buf_m_t :=
  [e| h2t_t2h_buf_s_lowered, env_h2t_t2h_buf.find? ]
reduction_by
       dsimp [h2t_t2h_buf_s_lowered]
       (dsimp -failIfUnchanged [drunfold_defs, toString, reduceAssocListfind?, reduceListPartition]
        dsimp -failIfUnchanged [reduceExprHighLower, reduceExprHighLowerProdTR, reduceExprHighLowerConnTR]
        dsimp [ ExprHigh.uncurry, ExprLow.build_module_expr, ExprLow.build_module_type, ExprLow.build_module, ExprLow.build_module', toString]
        rw [rw_opaque (by simp only [drenv]; rfl)]; dsimp
        dsimp [Module.renamePorts, Module.mapPorts2, Module.mapOutputPorts, Module.mapInputPorts, reduceAssocListfind?]
        simp (disch := decide) only [AssocList.bijectivePortRenaming_invert]
        dsimp [Module.product]
        dsimp only [reduceModuleconnect'2]
        dsimp only [reduceEraseAll]
        dsimp; dsimp [reduceAssocListfind?]
        unfold Module.connect''
        dsimp [toString]
        )

instance : MatchInterface wire_top_m h2t_t2h_buf_m := by
  dsimp [wire_top_m, h2t_t2h_buf_m]
  solve_match_interface

-- state shapes:
--   wire_top_m_t      = DV × D × D                                          (i_d, i_v, i_r)
--   h2t_t2h_buf_m_t   = (D×D) × (DV×DV) × (DV×D×D) × (Tok×D×DV)
--                       (buf_v_in,buf_v_out) (buf_d_in,buf_d_out) (h_d,h_v,h_r) (t_Di,t_ro,t_do)
def φ (i : wire_top_m_t) (s : h2t_t2h_buf_m_t) : Prop :=
  let ⟨ i_d , i_v , i_r⟩ := i
  let ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩ := s
  let minLen := min i_d.length (min i_v.length i_r.length)

  dvr_stable' i_d i_v i_r ∧
  -- inputs
  s_h_d = i_d ∧
  s_h_v = i_v ∧
  s_h_r = i_r ∧
  -- outputs
  s_bd_out <+: i_d.take minLen ∧
  s_bv_out <+: i_v.take minLen ∧
  s_t_ro = s_h_r ∧

  -- 2 buffers
  s_bd_in = s_t_do ∧
  s_bd_out <+: s_bd_in ∧

  s_bv_in = token_valid (token_to_stalled_token s_t_Di s_t_ro) ∧
  s_bv_out <+: s_bv_in ∧

  -- T2H
  s_t_Di = to_tokens i_d i_v s_h_r ∧
  token_data (token_to_stalled_token s_t_Di s_t_ro) s_t_do ∧
  s_t_do = i_d.take minLen ++ List.replicate (s_t_do.length - minLen) ((i_d.take minLen).getLastD default) ∧
  s_bv_in = i_v.take minLen ++ List.replicate (s_bv_in.length - minLen) (true) --∧

  -- token-level valid/ready hold-state, independent of how short s_t_do currently is
  --vr_stable' (token_valid (token_to_stalled_token s_t_Di s_t_ro)) s_t_ro



#eval token_to_stalled_token [some 1, some 2] [true,true]
theorem refines_init : Module.refines_initial wire_top_m h2t_t2h_buf_m φ := by
  intro i hi
  obtain ⟨ d,v,r⟩ := i
  simp [wire_top_m, wire_m] at hi
  refine ⟨ ⟨⟨[], []⟩, ⟨[], []⟩, ⟨[],[],[]⟩, ⟨[],[],[]⟩⟩ ,?_, ?_⟩
  <;> obtain ⟨ rfl, rfl, rfl⟩ := hi
  · simp [h2t_t2h_buf_m, handshake_to_token_m, token_to_handshake_m, buffer_D_m, buffer_DV_m, default]
  · simp only [φ, show (default : DV) = [] from rfl, show (default : D) = [] from rfl,
      dvr_stable', vr_stable', to_tokens, token_to_stalled_token, token_valid, List.nil_prefix, and_true,
      true_and, List.map_nil, token_data, List.length_nil, Nat.min_self, Nat.sub_self,
      List.replicate_zero, List.append_nil, List.take_nil]

set_option maxHeartbeats 1000000 in
theorem refines' : wire_top_m ⊑_{φ} h2t_t2h_buf_m := by
  unfold Module.refines_φ
  intro init_i init_s Hφ
  apply Module.comp_refines.mk
  · -- Input
    intro ident mid_i v hi
    by_cases HContains : wire_top_m.inputs.contains ident
    · obtain ⟨ i_d , i_v , i_r⟩ := init_i
      obtain ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩ := init_s
      simp [wire_top_m] at HContains
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := Hφ
      obtain ⟨ mi_d , mi_v , mi_r⟩ := mid_i
      rcases HContains with rfl | rfl | rfl
      · -- di input
        rw [PortMap.rw_rule_execution (by dsimp [reducePortMapgetIO])] at hi
        dsimp [reducePortMapgetIO] at v hi
        obtain ⟨ ha, hb, hc, hd, he⟩ := hi
        subst hc; subst hd
        by_cases heq : s_t_Di = to_tokens mi_d mi_v s_h_r
        · -- d grew, but the token stream didn't: no internal step needed
          have hdd : i_d <<: mi_d := by rw [hb]; exact ha
          have hlen_old : s_t_Di.length = min i_d.length (min mi_v.length mi_r.length) := by
            rw [h12, to_tokens_length, h4]
          have hlen_new : s_t_Di.length = min mi_d.length (min mi_v.length mi_r.length) := by
            rw [heq, to_tokens_length, h4]
          have hminEq : min i_d.length (min mi_v.length mi_r.length)
              = min mi_d.length (min mi_v.length mi_r.length) := hlen_old.symm.trans hlen_new
          have hn_le : min mi_d.length (min mi_v.length mi_r.length) ≤ i_d.length := by
            rw [← hminEq]; exact Nat.min_le_left _ _
          have htake : i_d.take (min mi_d.length (min mi_v.length mi_r.length))
              = mi_d.take (min mi_d.length (min mi_v.length mi_r.length)) :=
            take_eq_of_prefix_of_le i_d mi_d (strict_prefix_is_prefix _ _ hdd) _ hn_le
          refine ⟨ ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩,
                   ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩, ?_⟩
          dsimp [reducePortMapgetIO]
          refine ⟨?_, existSR.done _, ?_⟩
          · dsimp [Module.liftL, Module.liftR]
            have ha' : s_h_d <<: v := by rw [h2]; exact ha
            have hdvr : dvr_stable' v s_h_v s_h_r 0#32 := by rw [h3, h4]; exact he
            exact ⟨⟨⟨⟨ha', hb, rfl, hdvr⟩, rfl⟩, rfl⟩, rfl⟩
          · simp only [φ]
            rw [hminEq] at h5 h6 h14 h15
            rw [htake] at h5 h14
            exact ⟨(show dvr_stable' mi_d mi_v mi_r by rw [hb]; exact he),
                   True.intro, h3, h4, h5, h6, h7, h8, h9, h10, h11, heq, h13, h14, h15⟩
        · -- di input, genuinely grows: mirrors "vi" case's split on hg_eq (lines 661-672),
          -- with d/v roles swapped (v/r roles here play the part mi_d/s_h_r played there)
          have hdd : i_d <<: mi_d := by rw [hb]; exact ha
          set Di_new := to_tokens mi_d mi_v s_h_r with hDi_new_def
          set minLen_new := min mi_d.length (min mi_v.length mi_r.length) with hminLen_new_def
          have hminLen_new_le_d : minLen_new ≤ mi_d.length := by rw [hminLen_new_def]; omega
          have hDi_mono : s_t_Di <+: Di_new := by
            rw [h12, hDi_new_def]
            exact to_tokens_mono i_d mi_d mi_v mi_v s_h_r s_h_r
              (strict_prefix_is_prefix _ _ hdd) (List.prefix_refl _) (List.prefix_refl _)
          by_cases hg_eq : token_to_stalled_token s_t_Di s_t_ro
              = token_to_stalled_token Di_new s_t_ro
          · -- 2.1: stalled token unchanged -- mirrors vi's `hd_eq` (lines 673-809)
            let almost_mid : h2t_t2h_buf_m_t := ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩
            let mid1 : h2t_t2h_buf_m_t :=  ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d, s_h_v, s_h_r ⟩, ⟨ to_tokens mi_d s_h_v s_h_r, s_t_ro, s_t_do ⟩⟩
            have hDi_eq2 : to_tokens mi_d s_h_v s_h_r = Di_new := by rw [hDi_new_def, h3]
            have hdd_len_le : i_d.length ≤ mi_d.length :=
              (strict_prefix_is_prefix _ _ hdd).length_le
            have hdd_strict_len : i_d.length < mi_d.length :=
              ((strict_prefix_iff_prefix_length _ _).mp hdd).2
            have hd_eq : s_t_do = mi_d.take minLen_new ++
                List.replicate (s_t_do.length - minLen_new)
                  ((mi_d.take minLen_new).getLastD default) := by
              set minLen_old0 := min i_d.length (min mi_v.length mi_r.length) with hminLen_old0_def
              by_cases hbneck : i_d.length ≤ min mi_v.length mi_r.length
              · -- hard case: d was the old bottleneck (too short). First rule out `i_d = []`
                -- (impossible within case 2.1, since it would force the new stalled token to be
                -- strictly longer than the old one, contradicting `hg_eq`), then establish the
                -- hold-boundary facts at `i_d.length` via `to_tokens_stalled_tail_shape_aux`
                -- (anchored there by truncating `mi_v` down to `i_d.length`), and feed them into
                -- `dvr_stable'_extend_hold_take` (scratch.lean).
                have hstrict_short : i_d.length < min mi_v.length mi_r.length := by
                  by_contra hcon
                  push Not at hcon
                  apply heq
                  rw [h12, hDi_new_def, h4]
                  have htake_eq0 : i_d.take (min mi_v.length mi_r.length)
                      = mi_d.take (min mi_v.length mi_r.length) :=
                    take_eq_of_prefix_of_le i_d mi_d (strict_prefix_is_prefix _ _ hdd) _ hcon
                  have hlen_old0' : (to_tokens i_d mi_v mi_r).length = min mi_v.length mi_r.length := by
                    rw [to_tokens_length]; omega
                  have hlen_new0' : (to_tokens mi_d mi_v mi_r).length = min mi_v.length mi_r.length := by
                    rw [to_tokens_length]; omega
                  have e1 := to_tokens_take (min mi_v.length mi_r.length) i_d mi_v mi_r false false
                    hcon (by omega) (by omega)
                  have e2 := to_tokens_take (min mi_v.length mi_r.length) mi_d mi_v mi_r false false
                    (by omega) (by omega) (by omega)
                  rw [htake_eq0, List.take_of_length_le hlen_old0'.le] at e1
                  rw [List.take_of_length_le hlen_new0'.le] at e2
                  exact e1.symm.trans e2
                have hdne : i_d ≠ [] := by
                  intro hcontra
                  have hB_pos : 0 < min mi_v.length mi_r.length := by
                    rw [hcontra] at hstrict_short; simpa using hstrict_short
                  have hmv_pos : 0 < mi_v.length := by omega
                  have hmr_pos : 0 < mi_r.length := by omega
                  have hmd_len : i_d.length < mi_d.length :=
                    ((strict_prefix_iff_prefix_length _ _).mp hdd).2
                  have hmd_pos : 0 < mi_d.length := by rw [hcontra] at hmd_len; simpa using hmd_len
                  have hs_t_Di_nil : s_t_Di = [] := by rw [h12, hcontra]; rfl
                  have hold_zero : (token_to_stalled_token s_t_Di s_t_ro).length = 0 := by
                    simp [hs_t_Di_nil, token_to_stalled_token_eq_nil_of_data_nil]
                  have hDi_new_pos : 0 < Di_new.length := by
                    rw [hDi_new_def, to_tokens_length, h4]; omega
                  have hs_t_ro_ne : s_t_ro ≠ [] := by
                    intro hcontra2
                    have hzero : s_t_ro.length = 0 := by rw [hcontra2]; rfl
                    rw [h7, h4] at hzero; omega
                  have hnew_pos : 0 < (token_to_stalled_token Di_new s_t_ro).length := by
                    rcases Di_new with _ | ⟨x, xs⟩
                    · simp at hDi_new_pos
                    · rcases s_t_ro with _ | ⟨y, ys⟩
                      · exact absurd rfl hs_t_ro_ne
                      · simp [token_to_stalled_token]
                  rw [hg_eq] at hold_zero
                  omega
                have hdvr' : dvr_stable' mi_d mi_v mi_r := by rw [hb]; exact he
                have hold0_eq : minLen_old0 = i_d.length := by rw [hminLen_old0_def]; omega
                have hnew_mono : i_d.length ≤ minLen_new := by rw [hminLen_new_def]; omega
                have hvtake_len : (mi_v.take i_d.length).length = i_d.length := by
                  rw [List.length_take]; omega
                have hdvr_take : dvr_stable' i_d (mi_v.take i_d.length) mi_r :=
                  dvr_stable'_take_v i_d mi_v mi_r 0 false false i_d.length h1
                obtain ⟨tailLen, heq1, hcond1⟩ :=
                  to_tokens_stalled_tail_shape_aux i_d.length (mi_v.take i_d.length) mi_r i_d
                    hvtake_len (le_of_eq hvtake_len) hdvr_take
                have htok_eq : to_tokens i_d (mi_v.take i_d.length) mi_r = to_tokens i_d mi_v mi_r := by
                  rw [to_tokens_take_min i_d mi_v mi_r false false]
                  congr 2
                  omega
                rw [htok_eq] at heq1
                have hlen1 : (to_tokens_filled i_d (mi_v.take i_d.length) mi_r false false none).length
                    = i_d.length := by rw [to_tokens_filled_length]; omega
                have hOLDlen : (token_to_stalled_token (to_tokens i_d mi_v mi_r) mi_r).length
                    = i_d.length + tailLen := by
                  rw [heq1, List.length_append, List.length_replicate, hlen1]
                have hs_t_Di_eq : to_tokens i_d mi_v mi_r = s_t_Di := by rw [h12, h4]
                have hDi_new_eq2 : to_tokens mi_d (mi_v.take minLen_new) mi_r = Di_new := by
                  rw [hDi_new_def, h4, to_tokens_take_min mi_d mi_v mi_r false false, hminLen_new_def]
                have hs_t_ro_eq : s_t_ro = mi_r := by rw [h7, h4]
                rw [hs_t_Di_eq, ← hs_t_ro_eq] at hOLDlen
                have htdlen13 : (token_to_stalled_token s_t_Di s_t_ro).length = s_t_do.length :=
                  token_data_length _ _ h13
                rw [hold0_eq] at h14
                have hvtake_len2 : (mi_v.take minLen_new).length = minLen_new := by
                  rw [List.length_take]; omega
                obtain ⟨tailLen2, heq2, hcond2⟩ :=
                  to_tokens_stalled_tail_shape_aux minLen_new (mi_v.take minLen_new) mi_r mi_d
                    hvtake_len2 (by omega)
                    (dvr_stable'_take_v mi_d mi_v mi_r 0 false false minLen_new hdvr')
                have hlen2 : (to_tokens_filled mi_d (mi_v.take minLen_new) mi_r false false none).length
                    = minLen_new := by rw [to_tokens_filled_length, List.length_take]; omega
                have hNEWlen : (token_to_stalled_token (to_tokens mi_d (mi_v.take minLen_new) mi_r) mi_r).length
                    = minLen_new + tailLen2 := by
                  rw [heq2, List.length_append, List.length_replicate, hlen2]
                rw [hDi_new_eq2, ← hs_t_ro_eq] at hNEWlen
                have hg_len : (token_to_stalled_token s_t_Di s_t_ro).length
                    = (token_to_stalled_token Di_new s_t_ro).length := congrArg List.length hg_eq
                have hcombine : i_d.length + tailLen = minLen_new + tailLen2 := by
                  rw [← hOLDlen, ← hNEWlen]; exact hg_len
                have htail_pos : tailLen ≠ 0 := by omega
                obtain ⟨hvgl, hrgl, hrtail_raw, -, -⟩ := hcond1 htail_pos
                have hj_le : minLen_new - i_d.length - 1 ≤ tailLen - 1 := by omega
                have hrtail' : (mi_r.drop i_d.length).take (minLen_new - i_d.length - 1)
                    = List.replicate (minLen_new - i_d.length - 1) false :=
                  take_prefix_of_replicate_false (mi_r.drop i_d.length) (tailLen - 1)
                    (minLen_new - i_d.length - 1) hj_le hrtail_raw
                have hrtail_final : (minLen_new - i_d.length) = 0 ∨
                    ((minLen_new - i_d.length) - 1 ≤ (mi_r.drop i_d.length).length ∧
                     (mi_r.drop i_d.length).take ((minLen_new - i_d.length) - 1)
                       = List.replicate ((minLen_new - i_d.length) - 1) false) :=
                  Or.inr ⟨by rw [List.length_drop]; omega, hrtail'⟩
                have hgen : mi_d.take minLen_new = i_d ++
                    List.replicate (minLen_new - i_d.length) (i_d.getLastD default) :=
                  dvr_stable'_extend_hold_take i_d mi_d mi_v mi_r (strict_prefix_is_prefix _ _ hdd)
                    hdne (by omega) (by omega) hvgl hrgl hdvr' minLen_new hnew_mono
                    hminLen_new_le_d (by omega) hrtail_final
                have hlastval_eq : (mi_d.take minLen_new).getLastD default = i_d.getLastD default := by
                  by_cases hgap : minLen_new = i_d.length
                  · rw [hgen, hgap]; simp
                  · have hgt : i_d.length < minLen_new := lt_of_le_of_ne hnew_mono (Ne.symm hgap)
                    rw [hgen, getLastD_append_right_dv _ _ (by
                      intro hcontra2
                      have hlc := congrArg List.length hcontra2
                      simp at hlc
                      omega)]
                    have hsucc : minLen_new - i_d.length = (minLen_new - i_d.length - 1) + 1 := by omega
                    rw [hsucc, getLastD_replicate_succ_dv]
                have hk2eq : (minLen_new - i_d.length) + (s_t_do.length - minLen_new)
                    = s_t_do.length - i_d.length := by omega
                rw [hlastval_eq]
                conv_lhs => rw [h14]
                rw [hgen, List.append_assoc, ← List.replicate_add, hk2eq,
                    List.take_of_length_le (le_refl i_d.length)]
              · -- d was NOT the bottleneck: growing d doesn't change minLen, and the
                -- relevant prefix of data is still shared between `i_d` and `mi_d`
                have hn_eq : minLen_new = minLen_old0 := by
                  rw [hminLen_new_def, hminLen_old0_def]; omega
                have htake_eq4 : i_d.take minLen_old0 = mi_d.take minLen_old0 :=
                  take_eq_of_prefix_of_le i_d mi_d (strict_prefix_is_prefix _ _ hdd) _
                    (by rw [hminLen_old0_def]; omega)
                rw [hn_eq, ← htake_eq4]
                exact h14
            have hv_eq : s_bv_in = mi_v.take minLen_new ++
                List.replicate (s_bv_in.length - minLen_new) true := by
              set minLen_old0v := min i_d.length (min mi_v.length mi_r.length) with hminLen_old0v_def
              have hmono : minLen_old0v ≤ minLen_new := by
                rw [hminLen_old0v_def, hminLen_new_def]; omega
              have hvr : vr_stable mi_v mi_r := dvr_stable'_imp_vr_stable i_d mi_v mi_r 0 false false h1
              have hround := to_tokens_token_valid_round_trip2 mi_d mi_v mi_r hvr
              have hn_eq2 : min mi_v.length (min mi_d.length mi_r.length) = minLen_new := by
                rw [hminLen_new_def]; omega
              rw [hn_eq2, show to_tokens mi_d mi_v mi_r = Di_new from by rw [hDi_new_def, h4],
                  show (mi_r : D) = s_t_ro from by rw [h7, h4], ← hg_eq, ← h10] at hround
              have hlen_ge : minLen_new ≤ s_bv_in.length := by
                have hcl := congrArg List.length hround
                rw [List.length_take, List.length_take] at hcl
                omega
              have hivlen : (mi_v.take minLen_old0v).length = minLen_old0v := by
                rw [List.length_take]; omega
              have hkey1 : ∀ (A B C : Nat), A ≤ B → B ≤ C →
                  min (B - A) (C - A) = B - A := by intro A B C h1' h2'; omega
              have hkey2 : ∀ (A B C : Nat), A ≤ B → B ≤ C →
                  (B - A) + (C - B) = C - A := by intro A B C h1' h2'; omega
              have htake_decomp : mi_v.take minLen_new
                  = mi_v.take minLen_old0v ++ List.replicate (minLen_new - minLen_old0v) true := by
                rw [hround, h15, List.take_append, hivlen,
                    List.take_of_length_le (by rw [hivlen]; exact hmono), List.take_replicate,
                    hkey1 minLen_old0v minLen_new s_bv_in.length hmono hlen_ge]
              rw [htake_decomp, List.append_assoc, ← List.replicate_add,
                  hkey2 minLen_old0v minLen_new s_bv_in.length hmono hlen_ge]
              exact h15
            refine ⟨almost_mid, mid1, ?_⟩
            dsimp [reducePortMapgetIO, almost_mid, mid1]
            refine ⟨?_, ?_, ?_⟩
            · -- init -> almost_mid : "di" port update
              dsimp [Module.liftL, Module.liftR]
              have ha' : s_h_d <<: v := by rw [h2]; exact ha
              have hdvr : dvr_stable' v s_h_v s_h_r 0#32 := by rw [h3, h4]; exact he
              exact ⟨⟨⟨⟨ha', hb, rfl, hdvr⟩, rfl⟩, rfl⟩, rfl⟩
            · -- almost_mid -> mid1 : Di connect only (no buffer release: buffers no longer
              -- advance on input, they catch up lazily at output time)
              have hDi_eq : Di_new = to_tokens mi_d s_h_v s_h_r := by rw [hDi_new_def, h3]
              have hstrict : s_t_Di <<: Di_new :=
                (strict_prefix_iff_prefix_neq _ _).mpr ⟨hDi_mono, by rw [hDi_new_def]; exact heq⟩
              rw [hDi_eq2]
              refine existSR.step _ _ _ _ List.mem_cons_self ?_ (existSR.done _)
              dsimp [Module.liftL, Module.liftR]
              refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_bd_in,s_bd_out⟩,⟨mi_d,s_h_v,s_h_r⟩,⟨s_t_Di,s_t_ro,s_t_do⟩⟩, Di_new, ?_, ?_⟩
              · exact ⟨⟨⟨⟨rfl, hDi_eq⟩, rfl⟩, rfl⟩, rfl⟩
              · exact ⟨⟨⟨⟨hstrict, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
            · -- φ
              simp only [φ, hDi_eq2]
              have hdlen_le3 : i_d.length ≤ mi_d.length :=
                (strict_prefix_is_prefix _ _ hdd).length_le
              have hminLen_mono :
                  min i_d.length (min mi_v.length mi_r.length) ≤ minLen_new := by
                rw [hminLen_new_def]; omega
              have htake_eq3 : i_d.take (min i_d.length (min mi_v.length mi_r.length))
                  = mi_d.take (min i_d.length (min mi_v.length mi_r.length)) :=
                take_eq_of_prefix_of_le i_d mi_d (strict_prefix_is_prefix _ _ hdd) _ (by omega)
              have hbd_out_le : s_bd_out <+: mi_d.take minLen_new := by
                rw [htake_eq3] at h5
                exact h5.trans (List.take_prefix_take_left hminLen_mono)
              have hbv_out_le : s_bv_out <+: mi_v.take minLen_new :=
                h6.trans (List.take_prefix_take_left hminLen_mono)
              refine ⟨(show dvr_stable' mi_d mi_v mi_r by rw [hb]; exact he),
                trivial, h3, h4, hbd_out_le, hbv_out_le, h7, h8, h9, ?_, h11, rfl, ?_, ?_, hv_eq⟩
              · rw [h10, hg_eq]
              · rw [← hg_eq]; exact h13
              · exact hd_eq
          · -- 2.2: stalled token also grows -- mirrors vi's `hgrow0` + chain (lines 810-1113)
            let almost_mid : h2t_t2h_buf_m_t :=
              ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩
            let mid1 : h2t_t2h_buf_m_t :=
              ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d, s_h_v, s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩
            let s_t_do_new : DV :=
              mi_d.take minLen_new ++
                List.replicate ((token_to_stalled_token Di_new s_t_ro).length - minLen_new)
                  ((mi_d.take minLen_new).getLastD default)
            let mid2 : h2t_t2h_buf_m_t :=
              ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ mi_d, s_h_v, s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩
            let s_bv_in_new : D := token_valid (token_to_stalled_token Di_new s_t_ro)
            let mid3 : h2t_t2h_buf_m_t :=
              ⟨⟨ s_bv_in_new, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ mi_d, s_h_v, s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩
            have hdd_len_le : i_d.length ≤ mi_d.length :=
              (strict_prefix_is_prefix _ _ hdd).length_le
            have htdlen13 : (token_to_stalled_token s_t_Di s_t_ro).length = s_t_do.length :=
              token_data_length _ _ h13
            have hmono_tok0 : token_to_stalled_token s_t_Di s_t_ro
                <+: token_to_stalled_token Di_new s_t_ro :=
              token_to_stalled_token_mono_data s_t_Di s_t_ro 0 Di_new hDi_mono
            have hLlen_le : (token_to_stalled_token s_t_Di s_t_ro).length
                ≤ (token_to_stalled_token Di_new s_t_ro).length := hmono_tok0.length_le
            have hLtotal_simple : s_t_do.length
                ≤ (token_to_stalled_token Di_new s_t_ro).length := by
              rw [← htdlen13]; exact hLlen_le
            have hrepl_prefix : ∀ (A : DV) (x : BitVec 32) (k1 k2 : Nat), k1 ≤ k2 →
                A ++ List.replicate k1 x <+: A ++ List.replicate k2 x := by
              intro A x k1 k2 hk
              refine ⟨List.replicate (k2 - k1) x, ?_⟩
              rw [List.append_assoc, ← List.replicate_add, show k1 + (k2 - k1) = k2 by omega]
            have hgrow0 : s_t_do <+: s_t_do_new := by
              dsimp only [s_t_do_new]
              have hdvr' : dvr_stable' mi_d mi_v mi_r := by rw [hb]; exact he
              have hs_t_ro_eq : s_t_ro = mi_r := by rw [h7, h4]
              set minLen_old0 := min i_d.length (min mi_v.length mi_r.length) with hminLen_old0_def
              by_cases hdcase : i_d = []
              · -- trivial: `i_d = []` forces (via `h13`/`token_data`) `s_t_do = []` too
                have hs_t_Di_nil : s_t_Di = [] := by rw [h12, hdcase]; rfl
                have hs_t_do_nil : s_t_do = [] := by
                  have hlen := htdlen13
                  rw [hs_t_Di_nil, token_to_stalled_token_eq_nil_of_data_nil] at hlen
                  exact List.length_eq_zero_iff.mp hlen.symm
                rw [hs_t_do_nil]
                exact List.nil_prefix
              · by_cases hbneck : i_d.length ≤ min mi_v.length mi_r.length
                · -- hard case: d was the old bottleneck. Establish the hold-boundary facts at
                  -- `i_d.length` (same derivation as case 2.1's `hd_eq`), then split on whether
                  -- the old buffered length already fits within the new real-data window.
                  have hold0_eq : minLen_old0 = i_d.length := by rw [hminLen_old0_def]; omega
                  have hnew_mono : i_d.length ≤ minLen_new := by rw [hminLen_new_def]; omega
                  have hvtake_len : (mi_v.take i_d.length).length = i_d.length := by
                    rw [List.length_take]; omega
                  have hdvr_take : dvr_stable' i_d (mi_v.take i_d.length) mi_r :=
                    dvr_stable'_take_v i_d mi_v mi_r 0 false false i_d.length h1
                  obtain ⟨tailLen, heq1, hcond1⟩ :=
                    to_tokens_stalled_tail_shape_aux i_d.length (mi_v.take i_d.length) mi_r i_d
                      hvtake_len (le_of_eq hvtake_len) hdvr_take
                  have htok_eq : to_tokens i_d (mi_v.take i_d.length) mi_r = to_tokens i_d mi_v mi_r := by
                    rw [to_tokens_take_min i_d mi_v mi_r false false]
                    congr 2
                    omega
                  rw [htok_eq] at heq1
                  have hlen1 : (to_tokens_filled i_d (mi_v.take i_d.length) mi_r false false none).length
                      = i_d.length := by rw [to_tokens_filled_length]; omega
                  have hOLDlen : (token_to_stalled_token (to_tokens i_d mi_v mi_r) mi_r).length
                      = i_d.length + tailLen := by
                    rw [heq1, List.length_append, List.length_replicate, hlen1]
                  have hs_t_Di_eq : to_tokens i_d mi_v mi_r = s_t_Di := by rw [h12, h4]
                  rw [hs_t_Di_eq, ← hs_t_ro_eq] at hOLDlen
                  have hsd_len : s_t_do.length = i_d.length + tailLen := by rw [← htdlen13, hOLDlen]
                  have h14' : s_t_do = i_d ++
                      List.replicate (s_t_do.length - i_d.length) (i_d.getLastD default) := by
                    rw [hold0_eq] at h14
                    rwa [List.take_of_length_le (le_refl i_d.length)] at h14
                  by_cases htl : tailLen = 0
                  · -- no stutter at all past `i_d.length`: `s_t_do` is exactly `i_d` itself
                    have htake_self : mi_d.take i_d.length = i_d := by
                      have hts := take_eq_of_prefix_of_le i_d mi_d
                        (strict_prefix_is_prefix _ _ hdd) _ (le_refl i_d.length)
                      rw [List.take_of_length_le (le_refl i_d.length)] at hts
                      exact hts.symm
                    have hstdo_eq : s_t_do = i_d := by rw [h14', hsd_len, htl]; simp
                    rw [hstdo_eq, ← htake_self]
                    exact (List.take_prefix_take_left hnew_mono).trans (List.prefix_append _ _)
                  · obtain ⟨hvgl, hrgl, hrtail_raw, -, -⟩ := hcond1 htl
                    by_cases hcase : s_t_do.length ≤ minLen_new
                    · -- old buffer's whole length already fits within the new real-data window
                      have hrtail_len : tailLen - 1 ≤ (mi_r.drop i_d.length).length := by
                        have hlc := congrArg List.length hrtail_raw
                        rw [List.length_take, List.length_replicate] at hlc
                        omega
                      have hgap_eq : s_t_do.length - i_d.length = tailLen := by omega
                      have hrtail_sd : (s_t_do.length - i_d.length) = 0 ∨
                          ((s_t_do.length - i_d.length) - 1 ≤ (mi_r.drop i_d.length).length ∧
                           (mi_r.drop i_d.length).take ((s_t_do.length - i_d.length) - 1)
                             = List.replicate ((s_t_do.length - i_d.length) - 1) false) := by
                        rw [hgap_eq]; exact Or.inr ⟨hrtail_len, hrtail_raw⟩
                      have hgen : mi_d.take s_t_do.length = i_d ++
                          List.replicate (s_t_do.length - i_d.length) (i_d.getLastD default) :=
                        dvr_stable'_extend_hold_take i_d mi_d mi_v mi_r
                          (strict_prefix_is_prefix _ _ hdd) hdcase (by omega) (by omega) hvgl hrgl
                          hdvr' s_t_do.length (by omega) (by omega) (by omega) hrtail_sd
                      have hstdo_eq : s_t_do = mi_d.take s_t_do.length := h14'.trans hgen.symm
                      rw [hstdo_eq]
                      exact (List.take_prefix_take_left hcase).trans (List.prefix_append _ _)
                    · -- old buffer's length extends past the new real-data window
                      push Not at hcase
                      have hj_le : minLen_new - i_d.length - 1 ≤ tailLen - 1 := by omega
                      have hrtail' : (mi_r.drop i_d.length).take (minLen_new - i_d.length - 1)
                          = List.replicate (minLen_new - i_d.length - 1) false :=
                        take_prefix_of_replicate_false (mi_r.drop i_d.length) (tailLen - 1)
                          (minLen_new - i_d.length - 1) hj_le hrtail_raw
                      have hrtail_final : (minLen_new - i_d.length) = 0 ∨
                          ((minLen_new - i_d.length) - 1 ≤ (mi_r.drop i_d.length).length ∧
                           (mi_r.drop i_d.length).take ((minLen_new - i_d.length) - 1)
                             = List.replicate ((minLen_new - i_d.length) - 1) false) :=
                        Or.inr ⟨by rw [List.length_drop]; omega, hrtail'⟩
                      have hgen : mi_d.take minLen_new = i_d ++
                          List.replicate (minLen_new - i_d.length) (i_d.getLastD default) :=
                        dvr_stable'_extend_hold_take i_d mi_d mi_v mi_r
                          (strict_prefix_is_prefix _ _ hdd) hdcase (by omega) (by omega) hvgl hrgl
                          hdvr' minLen_new hnew_mono hminLen_new_le_d (by omega) hrtail_final
                      have hlastval_eq : (mi_d.take minLen_new).getLastD default = i_d.getLastD default := by
                        by_cases hgap : minLen_new = i_d.length
                        · rw [hgen, hgap]; simp
                        · have hgt : i_d.length < minLen_new := lt_of_le_of_ne hnew_mono (Ne.symm hgap)
                          rw [hgen, getLastD_append_right_dv _ _ (by
                            intro hcontra2
                            have hlc := congrArg List.length hcontra2
                            simp at hlc
                            omega)]
                          have hsucc : minLen_new - i_d.length = (minLen_new - i_d.length - 1) + 1 := by
                            omega
                          rw [hsucc, getLastD_replicate_succ_dv]
                      have hk2eq : (minLen_new - i_d.length)
                          + ((token_to_stalled_token Di_new s_t_ro).length - minLen_new)
                          = (token_to_stalled_token Di_new s_t_ro).length - i_d.length := by omega
                      have hle_final : s_t_do.length - i_d.length
                          ≤ (token_to_stalled_token Di_new s_t_ro).length - i_d.length := by omega
                      rw [h14', hlastval_eq, hgen, List.append_assoc, ← List.replicate_add, hk2eq]
                      exact hrepl_prefix i_d (i_d.getLastD default) (s_t_do.length - i_d.length) _
                        hle_final
                · -- d was NOT the old bottleneck: growing d doesn't move `minLen` at all, so both
                  -- shapes share the same real prefix and only their stutter-tail lengths differ
                  have hn_eq : minLen_new = minLen_old0 := by
                    rw [hminLen_new_def, hminLen_old0_def]; omega
                  have htake_eq4 : i_d.take minLen_old0 = mi_d.take minLen_old0 :=
                    take_eq_of_prefix_of_le i_d mi_d (strict_prefix_is_prefix _ _ hdd) _
                      (by rw [hminLen_old0_def]; omega)
                  rw [hn_eq, h14, htake_eq4]
                  exact hrepl_prefix (mi_d.take minLen_old0)
                    ((mi_d.take minLen_old0).getLastD default) _ _ (by omega)
            refine ⟨almost_mid, mid3, ?_⟩
            dsimp [reducePortMapgetIO, almost_mid, mid3]
            refine ⟨?_, ?_, ?_⟩
            · -- init -> almost_mid : "di" port update (same shape as case 2.1's)
              dsimp [Module.liftL, Module.liftR]
              have ha' : s_h_d <<: v := by rw [h2]; exact ha
              have hdvr : dvr_stable' v s_h_v s_h_r 0#32 := by rw [h3, h4]; exact he
              exact ⟨⟨⟨⟨ha', hb, rfl, hdvr⟩, rfl⟩, rfl⟩, rfl⟩
            · -- almost_mid -> mid3 : chain the three internal connects via existSR.step
              refine existSR.step _ mid1 _ _ List.mem_cons_self ?_
                (existSR.step _ mid2 _ _ (List.mem_cons_of_mem _ List.mem_cons_self) ?_
                  (existSR.step _ mid3 _ _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
                    (existSR.done _)))
              · -- (1): almost_mid -> mid1 : h2t.Do -> t2h.Di connect
                dsimp [mid1, Module.liftL, Module.liftR]
                have hDi_eq : Di_new = to_tokens mi_d s_h_v s_h_r := by rw [hDi_new_def, h3]
                have hstrict : s_t_Di <<: Di_new :=
                  (strict_prefix_iff_prefix_neq _ _).mpr ⟨hDi_mono, by rw [hDi_new_def]; exact heq⟩
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_bd_in,s_bd_out⟩,⟨mi_d,s_h_v,s_h_r⟩,⟨s_t_Di,s_t_ro,s_t_do⟩⟩, Di_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, hDi_eq⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨⟨⟨hstrict, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              · -- (2): mid1 -> mid2 : t2h.do -> buf_d.in connect
                dsimp [mid1, mid2, s_t_do_new, Module.liftL, Module.liftR]
                have hdvr' : dvr_stable' mi_d mi_v mi_r := by rw [hb]; exact he
                have hDi_new_eq2 : to_tokens mi_d (mi_v.take minLen_new) mi_r = Di_new := by
                  rw [hDi_new_def, h4, to_tokens_take_min mi_d mi_v mi_r false false, hminLen_new_def]
                have hs_t_ro_eq : s_t_ro = mi_r := by rw [h7, h4]
                have hminmin2 : minLen_new
                    = min mi_d.length (min (mi_v.take minLen_new).length mi_r.length) := by
                  rw [List.length_take]; omega
                have htd : token_data (token_to_stalled_token Di_new s_t_ro)
                    (mi_d.take minLen_new ++
                      List.replicate ((token_to_stalled_token Di_new s_t_ro).length - minLen_new)
                        ((mi_d.take minLen_new).getLastD default)) := by
                  rw [hs_t_ro_eq]
                  have hkey := token_data_stalled_token_filled mi_d (mi_v.take minLen_new) mi_r
                    minLen_new hminmin2 (dvr_stable'_take_v mi_d mi_v mi_r 0 false false minLen_new hdvr')
                  rwa [hDi_new_eq2] at hkey
                have hgrow : s_t_do <<: s_t_do_new := by
                  have hmono_tok0' : token_to_stalled_token s_t_Di s_t_ro
                      <+: token_to_stalled_token Di_new s_t_ro :=
                    token_to_stalled_token_mono_data s_t_Di s_t_ro 0 Di_new hDi_mono
                  have hstrict_tok0 : token_to_stalled_token s_t_Di s_t_ro
                      <<: token_to_stalled_token Di_new s_t_ro :=
                    (strict_prefix_iff_prefix_neq _ _).mpr ⟨hmono_tok0', hg_eq⟩
                  have hlen_lt0 : (token_to_stalled_token s_t_Di s_t_ro).length
                      < (token_to_stalled_token Di_new s_t_ro).length :=
                    ((strict_prefix_iff_prefix_length _ _).mp hstrict_tok0).2
                  have htdlen13' : (token_to_stalled_token s_t_Di s_t_ro).length = s_t_do.length :=
                    token_data_length _ _ h13
                  have htdlen_new : (token_to_stalled_token Di_new s_t_ro).length
                      = s_t_do_new.length := token_data_length _ _ htd
                  refine (strict_prefix_iff_prefix_length _ _).mpr ⟨hgrow0, ?_⟩
                  omega
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_bd_in,s_bd_out⟩,⟨mi_d,s_h_v,s_h_r⟩,⟨Di_new,s_t_ro,s_t_do_new⟩⟩,
                  s_t_do_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, rfl, hgrow, htd, rfl⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨⟨(by rw [h8]; exact hgrow), rfl, rfl⟩, rfl⟩, rfl⟩
              · -- (3): mid2 -> mid3 : t2h.vo -> buf_v.in connect
                dsimp [mid2, mid3, Module.liftL, Module.liftR]
                have hmono_tok : token_to_stalled_token s_t_Di s_t_ro
                    <+: token_to_stalled_token Di_new s_t_ro :=
                  token_to_stalled_token_mono_data s_t_Di s_t_ro 0 Di_new hDi_mono
                have hstrict_tok : token_to_stalled_token s_t_Di s_t_ro
                    <<: token_to_stalled_token Di_new s_t_ro :=
                  (strict_prefix_iff_prefix_neq _ _).mpr ⟨hmono_tok, hg_eq⟩
                have hlen_lt : (token_to_stalled_token s_t_Di s_t_ro).length
                    < (token_to_stalled_token Di_new s_t_ro).length :=
                  ((strict_prefix_iff_prefix_length _ _).mp hstrict_tok).2
                have hstrict_bv : s_bv_in <<: s_bv_in_new := by
                  dsimp only [s_bv_in_new]
                  rw [h10]
                  simp only [token_valid]
                  exact (strict_prefix_iff_prefix_length _ _).mpr
                    ⟨List.IsPrefix.map Option.isSome hmono_tok, by simpa using hlen_lt⟩
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨mid2, s_bv_in_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨hstrict_bv, rfl, rfl⟩, rfl⟩
            · -- final state matches φ
              simp only [φ]
              have hminLen_mono :
                  min i_d.length (min mi_v.length mi_r.length) ≤ minLen_new := by
                rw [hminLen_new_def]; omega
              have hbd_out_le : s_bd_out <+: mi_d.take minLen_new := by
                have htake_eq3 : i_d.take (min i_d.length (min mi_v.length mi_r.length))
                    = mi_d.take (min i_d.length (min mi_v.length mi_r.length)) :=
                  take_eq_of_prefix_of_le i_d mi_d (strict_prefix_is_prefix _ _ hdd) _ (by omega)
                rw [htake_eq3] at h5
                exact h5.trans (List.take_prefix_take_left hminLen_mono)
              have hbv_out_le : s_bv_out <+: mi_v.take minLen_new :=
                h6.trans (List.take_prefix_take_left hminLen_mono)
              have hdvr' : dvr_stable' mi_d mi_v mi_r := by rw [hb]; exact he
              have hDi_new_eq2 : to_tokens mi_d (mi_v.take minLen_new) mi_r = Di_new := by
                rw [hDi_new_def, h4, to_tokens_take_min mi_d mi_v mi_r false false, hminLen_new_def]
              have hs_t_ro_eq : s_t_ro = mi_r := by rw [h7, h4]
              have hvtake_len : (mi_v.take minLen_new).length = minLen_new := by
                rw [List.length_take]; omega
              have hminmin2 : minLen_new
                  = min mi_d.length (min (mi_v.take minLen_new).length mi_r.length) := by
                rw [List.length_take]; omega
              have htd : token_data (token_to_stalled_token Di_new s_t_ro) s_t_do_new := by
                dsimp only [s_t_do_new]
                rw [hs_t_ro_eq]
                have hkey := token_data_stalled_token_filled mi_d (mi_v.take minLen_new) mi_r
                  minLen_new hminmin2 (dvr_stable'_take_v mi_d mi_v mi_r 0 false false minLen_new hdvr')
                rwa [hDi_new_eq2] at hkey
              have hgrow : s_t_do <+: s_t_do_new := hgrow0
              have hbd_mono : s_bd_out <+: s_t_do_new := by
                rw [h8] at h9; exact h9.trans hgrow
              have hbv_mono : s_bv_in <+: s_bv_in_new := by
                rw [h10]; dsimp only [s_bv_in_new]; simp only [token_valid]
                exact List.IsPrefix.map Option.isSome (token_to_stalled_token_mono_data
                  s_t_Di s_t_ro 0 Di_new hDi_mono)
              obtain ⟨tailLen2, heq2, hcond2⟩ :=
                to_tokens_stalled_tail_shape_aux minLen_new (mi_v.take minLen_new) mi_r mi_d
                  hvtake_len (by omega)
                  (dvr_stable'_take_v mi_d mi_v mi_r 0 false false minLen_new hdvr')
              rw [hDi_new_eq2] at heq2
              set F : Tok := to_tokens_filled mi_d (mi_v.take minLen_new) mi_r false false none
                with hF_def
              have hminmin : min mi_d.length (min (mi_v.take minLen_new).length mi_r.length)
                  = minLen_new := by rw [hvtake_len]; omega
              have htv := token_valid_to_tokens_filled mi_d (mi_v.take minLen_new) mi_r
                false false none (by simp)
              rw [hminmin, ← hF_def] at htv
              have htv' : token_valid F = mi_v.take minLen_new := by
                rw [htv, List.take_take, min_self]
              have hv_eq : s_bv_in_new = mi_v.take minLen_new ++
                  List.replicate (s_bv_in_new.length - minLen_new) true := by
                have key : s_bv_in_new
                    = token_valid F ++ List.replicate tailLen2 (F.getLastD none).isSome := by
                  show token_valid (token_to_stalled_token Di_new s_t_ro) = _
                  rw [hs_t_ro_eq, heq2]
                  simp only [token_valid, List.map_append, List.map_replicate]
                rw [htv'] at key
                by_cases htl2 : tailLen2 = 0
                · subst htl2
                  simp only [List.replicate_zero, List.append_nil] at key
                  rw [key, hvtake_len]
                  simp
                · obtain ⟨hvgl, -⟩ := hcond2 htl2
                  have hlast_eq : (F.getLastD none).isSome = (mi_v.take minLen_new).getLastD false := by
                    rw [← getLastD_map_isSome, ← token_valid, htv']
                  rw [hlast_eq, hvgl] at key
                  have hlen_new : s_bv_in_new.length = minLen_new + tailLen2 := by
                    rw [key, List.length_append, List.length_replicate, hvtake_len]
                  rw [hlen_new, key]
                  congr 2
                  omega
              exact ⟨(show dvr_stable' mi_d mi_v mi_r by rw [hb]; exact he),
                trivial, h3, h4, hbd_out_le, hbv_out_le, h7, trivial, hbd_mono, rfl,
                h11.trans hbv_mono, rfl, htd,
                (by rw [← token_data_length _ _ htd]), hv_eq⟩
      · -- vi input
        rw [PortMap.rw_rule_execution (by dsimp [reducePortMapgetIO])] at hi
        dsimp [reducePortMapgetIO] at v hi
        obtain ⟨ ha, hb, hc, hd, he, hevr⟩ := hi
        subst hc; subst hd
        by_cases heq : s_t_Di = to_tokens mi_d mi_v s_h_r
        · -- v grew, but the token stream didn't: no internal step needed
          have hvv : i_v <<: mi_v := by rw [hb]; exact ha
          have hlen_old : s_t_Di.length = min mi_d.length (min i_v.length mi_r.length) := by
            rw [h12, to_tokens_length, h4]
          have hlen_new : s_t_Di.length = min mi_d.length (min mi_v.length mi_r.length) := by
            rw [heq, to_tokens_length, h4]
          have hminEq : min mi_d.length (min i_v.length mi_r.length)
              = min mi_d.length (min mi_v.length mi_r.length) := hlen_old.symm.trans hlen_new
          have hn_le : min mi_d.length (min mi_v.length mi_r.length) ≤ i_v.length := by
            rw [← hminEq]
            exact le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
          have htake : i_v.take (min mi_d.length (min mi_v.length mi_r.length))
              = mi_v.take (min mi_d.length (min mi_v.length mi_r.length)) :=
            take_eq_of_prefix_of_le i_v mi_v (strict_prefix_is_prefix _ _ hvv) _ hn_le
          refine ⟨ ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩,
                   ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩, ?_⟩
          dsimp [reducePortMapgetIO]
          refine ⟨?_, existSR.done _, ?_⟩
          · dsimp [Module.liftL, Module.liftR]
            have ha' : s_h_v <<: v := by rw [h3]; exact ha
            have hdvr : dvr_stable' s_h_d v s_h_r 0#32 := by rw [h2, h4]; exact he
            exact ⟨⟨⟨⟨ha', hb, rfl, rfl, hdvr⟩, rfl⟩, rfl⟩, rfl⟩
          · simp only [φ]
            rw [hminEq] at h5 h6 h14 h15
            rw [htake] at h6 h15
            exact ⟨(show dvr_stable' mi_d mi_v mi_r by rw [hb]; exact he),
                   h2, True.intro, h4, h5, h6, h7, h8, h9, h10, h11, heq, h13, h14, h15⟩
        · -- to_tokens changed: connect Do->Di to get Di_new, split directly on whether the
          -- stalled token itself changed (not on the length-based "capped" proxy)
          have hvv : i_v <<: mi_v := by rw [hb]; exact ha
          set Di_new := to_tokens mi_d mi_v s_h_r with hDi_new_def
          set minLen_new := min mi_d.length (min mi_v.length mi_r.length) with hminLen_new_def
          have hminLen_new_le_d : minLen_new ≤ mi_d.length := by rw [hminLen_new_def]; omega
          have hDi_mono : s_t_Di <+: Di_new := by
            rw [h12, hDi_new_def]
            exact to_tokens_mono mi_d mi_d i_v mi_v s_h_r s_h_r
              (List.prefix_refl _) (strict_prefix_is_prefix _ _ hvv) (List.prefix_refl _)
          by_cases hg_eq : token_to_stalled_token s_t_Di s_t_ro
              = token_to_stalled_token Di_new s_t_ro
          · -- 2.1: stalled token unchanged
            let almost_mid : h2t_t2h_buf_m_t := ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, mi_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩
            let mid1 : h2t_t2h_buf_m_t :=  ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, mi_v, s_h_r ⟩, ⟨ to_tokens s_h_d mi_v s_h_r, s_t_ro, s_t_do ⟩⟩
            have hDi_eq2 : to_tokens s_h_d mi_v s_h_r = Di_new := by rw [hDi_new_def, h2]
            -- needs: dvr_stable hold lemma (d constant / v true during hold)
            have hd_eq : s_t_do = mi_d.take minLen_new ++
                List.replicate (s_t_do.length - minLen_new)
                  ((mi_d.take minLen_new).getLastD default) := by
              set minLen_old0 := min mi_d.length (min i_v.length mi_r.length) with hminLen_old0_def
              have hvlen0 : i_v.length ≤ mi_v.length := (strict_prefix_is_prefix _ _ hvv).length_le
              by_cases hbneck : i_v.length ≤ min mi_d.length mi_r.length
              · -- hard case: v was the bottleneck -- `mi_d` itself repeats the stutter value
                -- past `i_v.length`, via the shared `dvr_stable'_bottleneck_stutter_take`
                -- (scratch.lean); `hg_eq` (old token = new token) bridges the old/new anchors
                have hdvr' : dvr_stable' mi_d mi_v mi_r := by rw [hb]; exact he
                have hold0_eq : minLen_old0 = i_v.length := by rw [hminLen_old0_def]; omega
                have hnew_mono : i_v.length ≤ minLen_new := by rw [hminLen_new_def]; omega
                have hvtake_len : (mi_v.take minLen_new).length = minLen_new := by
                  rw [List.length_take]; omega
                obtain ⟨tailLen2, heq2, hcond2⟩ :=
                  to_tokens_stalled_tail_shape_aux minLen_new (mi_v.take minLen_new) mi_r mi_d
                    hvtake_len (by omega)
                    (dvr_stable'_take_v mi_d mi_v mi_r 0 false false minLen_new hdvr')
                have hlen2 : (to_tokens_filled mi_d (mi_v.take minLen_new) mi_r false false none).length
                    = minLen_new := by
                  rw [to_tokens_filled_length, List.length_take]; omega
                have hNEWlen : (token_to_stalled_token (to_tokens mi_d (mi_v.take minLen_new) mi_r) mi_r).length
                    = minLen_new + tailLen2 := by
                  rw [heq2, List.length_append, List.length_replicate, hlen2]
                have hs_t_Di_eq : to_tokens mi_d i_v mi_r = s_t_Di := by rw [h12, h4]
                have hDi_new_eq2 : to_tokens mi_d (mi_v.take minLen_new) mi_r = Di_new := by
                  rw [hDi_new_def, h4, to_tokens_take_min mi_d mi_v mi_r false false, hminLen_new_def]
                have hs_t_ro_eq : s_t_ro = mi_r := by rw [h7, h4]
                rw [hDi_new_eq2, ← hs_t_ro_eq] at hNEWlen
                have htdlen13 : (token_to_stalled_token s_t_Di s_t_ro).length = s_t_do.length :=
                  token_data_length _ _ h13
                have hn2bound : minLen_new ≤ s_t_do.length := by
                  rw [← htdlen13, hg_eq]; omega
                rw [hold0_eq] at h14
                have hgen : mi_d.take minLen_new = mi_d.take i_v.length ++
                    List.replicate (minLen_new - i_v.length) ((mi_d.take i_v.length).getLastD default) :=
                  dvr_stable'_bottleneck_stutter_take mi_d i_v mi_r h1 hbneck minLen_new hnew_mono
                    (by rw [hs_t_Di_eq, ← hs_t_ro_eq, htdlen13]; exact hn2bound) hminLen_new_le_d
                have hlastval_eq : (mi_d.take minLen_new).getLastD default
                    = (mi_d.take i_v.length).getLastD default := by
                  by_cases hgap : minLen_new = i_v.length
                  · rw [hgap]
                  · have hgt : i_v.length < minLen_new := lt_of_le_of_ne hnew_mono (Ne.symm hgap)
                    rw [hgen, getLastD_append_right_dv _ _ (by
                      intro hcontra
                      have hlc := congrArg List.length hcontra
                      simp at hlc
                      omega)]
                    have hsucc : minLen_new - i_v.length = (minLen_new - i_v.length - 1) + 1 := by omega
                    rw [hsucc, getLastD_replicate_succ_dv]
                have hk2eq : (minLen_new - i_v.length) + (s_t_do.length - minLen_new)
                    = s_t_do.length - i_v.length := by omega
                rw [hlastval_eq]
                conv_lhs => rw [h14]
                rw [hgen, List.append_assoc, ← List.replicate_add, hk2eq]
              · -- v was NOT the bottleneck: growing v doesn't change minLen
                have hn_eq : minLen_new = minLen_old0 := by
                  rw [hminLen_new_def, hminLen_old0_def]; omega
                rw [hn_eq]
                exact h14
            have hv_eq : s_bv_in = mi_v.take minLen_new ++
                List.replicate (s_bv_in.length - minLen_new) true := by
              set minLen_old := min mi_d.length (min i_v.length mi_r.length) with hminLen_old_def
              have hvlen : i_v.length ≤ mi_v.length := (strict_prefix_is_prefix _ _ hvv).length_le
              have hmono : minLen_old ≤ minLen_new := by
                rw [hminLen_old_def, hminLen_new_def]; omega
              have hvr_new : vr_stable mi_v mi_r := by rw [hb]; exact hevr
              have hround := to_tokens_token_valid_round_trip2 mi_d mi_v mi_r hvr_new
              have hn_eq : min mi_v.length (min mi_d.length mi_r.length) = minLen_new := by
                rw [hminLen_new_def]; omega
              rw [hn_eq, show to_tokens mi_d mi_v mi_r = Di_new from by rw [hDi_new_def, h4],
                  show (mi_r : D) = s_t_ro from by rw [h7, h4], ← hg_eq, ← h10] at hround
              -- hround : mi_v.take minLen_new = s_bv_in.take minLen_new
              have hlen_ge : minLen_new ≤ s_bv_in.length := by
                have hcl := congrArg List.length hround
                rw [List.length_take, List.length_take] at hcl
                omega
              have hivlen : (i_v.take minLen_old).length = minLen_old := by
                rw [List.length_take]; omega
              have hkey1 : ∀ (A B C : Nat), A ≤ B → B ≤ C →
                  min (B - A) (C - A) = B - A := by intro A B C h1 h2; omega
              have hkey2 : ∀ (A B C : Nat), A ≤ B → B ≤ C →
                  (B - A) + (C - B) = C - A := by intro A B C h1 h2; omega
              have htake_decomp : mi_v.take minLen_new
                  = i_v.take minLen_old ++ List.replicate (minLen_new - minLen_old) true := by
                rw [hround, h15, List.take_append, hivlen,
                    List.take_of_length_le (by rw [hivlen]; exact hmono), List.take_replicate,
                    hkey1 minLen_old minLen_new s_bv_in.length hmono hlen_ge]
              rw [htake_decomp, List.append_assoc, ← List.replicate_add,
                  hkey2 minLen_old minLen_new s_bv_in.length hmono hlen_ge]
              exact h15
            refine ⟨almost_mid, mid1, ?_⟩
            dsimp [reducePortMapgetIO, almost_mid, mid1]
            refine ⟨?_, ?_, ?_⟩
            · -- init -> almost_mid : "vi" port update
              dsimp [Module.liftL, Module.liftR]
              have ha' : s_h_v <<: v := by rw [h3]; exact ha
              have hdvr : dvr_stable' s_h_d v s_h_r 0#32 := by rw [h2, h4]; exact he
              exact ⟨⟨⟨⟨ha', hb, rfl, rfl, hdvr⟩, rfl⟩, rfl⟩, rfl⟩
            · -- almost_mid -> mid1 : Di connect only (no buffer release: buffers no longer
              -- advance on input, they catch up lazily at output time)
              have hDi_eq : Di_new = to_tokens s_h_d mi_v s_h_r := by rw [hDi_new_def, h2]
              have hstrict : s_t_Di <<: Di_new :=
                (strict_prefix_iff_prefix_neq _ _).mpr ⟨hDi_mono, by rw [hDi_new_def]; exact heq⟩
              rw [hDi_eq2]
              refine existSR.step _ _ _ _ List.mem_cons_self ?_ (existSR.done _)
              dsimp [Module.liftL, Module.liftR]
              refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_bd_in,s_bd_out⟩,⟨s_h_d,mi_v,s_h_r⟩,⟨s_t_Di,s_t_ro,s_t_do⟩⟩, Di_new, ?_, ?_⟩
              · exact ⟨⟨⟨⟨rfl, hDi_eq⟩, rfl⟩, rfl⟩, rfl⟩
              · exact ⟨⟨⟨⟨hstrict, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
            · -- φ
              simp only [φ, hDi_eq2]
              have hminLen_mono :
                  min mi_d.length (min i_v.length mi_r.length) ≤ minLen_new := by
                have hvlen : i_v.length ≤ mi_v.length := (strict_prefix_is_prefix _ _ hvv).length_le
                rw [hminLen_new_def]; omega
              have hbd_out_le : s_bd_out <+: mi_d.take minLen_new :=
                h5.trans (List.take_prefix_take_left hminLen_mono)
              have hbv_out_le : s_bv_out <+: mi_v.take minLen_new := by
                have hitake_eq : i_v.take (min mi_d.length (min i_v.length mi_r.length))
                    = mi_v.take (min mi_d.length (min i_v.length mi_r.length)) :=
                  take_eq_of_prefix_of_le i_v mi_v (strict_prefix_is_prefix _ _ hvv)
                    (min mi_d.length (min i_v.length mi_r.length)) (by omega)
                have h6' := h6
                rw [hitake_eq] at h6'
                exact h6'.trans (List.take_prefix_take_left hminLen_mono)
              refine ⟨(show dvr_stable' mi_d mi_v mi_r by rw [hb]; exact he),
                h2, trivial, h4, hbd_out_le, hbv_out_le, h7, h8, h9, ?_, h11, rfl, ?_, ?_, hv_eq⟩
              · rw [h10, hg_eq]
              · rw [← hg_eq]; exact h13
              · exact hd_eq
          · -- 2.2: stalled token changed -- unlike 2.1, the stalled token itself (hence t2h's
            -- "do"/"vo" outputs, hence both buffers) must actually move. The circuit has exactly
            -- three internal connects (`h2t_t2h_buf_s`, in declaration order):
            --   (1) h2t.Do  -> t2h.Di   : advances t_Di  (s_t_Di     -> Di_new)
            --   (2) t2h.do  -> buf_d.in : advances t_do and bd_in together (s_t_do -> s_t_do_new)
            --   (3) t2h.vo  -> buf_v.in : advances bv_in (s_bv_in -> s_bv_in_new)
            -- chained via one `existSR` proof from `almost_mid` to `mid3`.
            let almost_mid : h2t_t2h_buf_m_t :=
              ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, mi_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩
            -- after step (1): only t_Di has advanced so far
            let mid1 : h2t_t2h_buf_m_t :=
              ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, mi_v, s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩
            -- the new buffered tail released by t2h's `do`, once Di_new is in place: set
            -- directly to the canonical `mi_d.take minLen_new ++ replicate ...`-shape (matching
            -- φ's own conjunct-14 shape), using the *new* stalled token's own length so the
            -- lengths line up automatically. `token_data` then follows directly from the general
            -- `token_data_stalled_token_filled` lemma (no witness-construction needed); the only
            -- remaining requirement, `s_t_do <<: s_t_do_new` (growth), needs knowing `mi_d` holds
            -- its value constant from the old stall-point out to `minLen_new` -- proven below as
            -- `hgrow0`, reused here and in the "final state matches φ" bullet.
            let s_t_do_new : DV :=
              mi_d.take minLen_new ++
                List.replicate ((token_to_stalled_token Di_new s_t_ro).length - minLen_new)
                  ((mi_d.take minLen_new).getLastD default)
            -- after step (2): t_do/bd_in have advanced too
            let mid2 : h2t_t2h_buf_m_t :=
              ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ s_h_d, mi_v, s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩
            -- the new buffered valid bits: fully determined by t2h's `vo` output relation
            let s_bv_in_new : D := token_valid (token_to_stalled_token Di_new s_t_ro)
            -- after step (3) = final mid state: everything has caught up
            let mid3 : h2t_t2h_buf_m_t :=
              ⟨⟨ s_bv_in_new, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ s_h_d, mi_v, s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩
            -- growth obligation (#3): `s_t_do <+: s_t_do_new`, i.e. the old buffered tail is a
            -- prefix of the new canonical shape. Hoisted here since both bullet (2) and the
            -- final-φ bullet below need it. Split on whether `v` was the old bottleneck
            -- (`hbneck`): if not, `minLen` doesn't move at all and the two shapes share the same
            -- real prefix, differing only in how much stutter padding is appended (trivial). If
            -- so, apply `to_tokens_stalled_tail_shape_aux` at the OLD anchor (`i_v.length`) to
            -- learn that `mi_d` itself repeats the same stutter value there (not just the
            -- buffer's guess) -- then split again on whether that old stutter run
            -- (`tailLen1` steps) is fully absorbed by the new real-data window (`minLen_new`) or
            -- extends past it, to directly compare the two canonical shapes.
            have hgrow0 : s_t_do <+: s_t_do_new := by
              dsimp only [s_t_do_new]
              have hdvr' : dvr_stable' mi_d mi_v mi_r := by rw [hb]; exact he
              have hs_t_ro_eq : s_t_ro = mi_r := by rw [h7, h4]
              have hmono_tok0 : token_to_stalled_token s_t_Di s_t_ro
                  <+: token_to_stalled_token Di_new s_t_ro :=
                token_to_stalled_token_mono_data s_t_Di s_t_ro 0 Di_new hDi_mono
              have hLlen_le : (token_to_stalled_token s_t_Di s_t_ro).length
                  ≤ (token_to_stalled_token Di_new s_t_ro).length := hmono_tok0.length_le
              have htdlen13 : (token_to_stalled_token s_t_Di s_t_ro).length = s_t_do.length :=
                token_data_length _ _ h13
              have hLtotal_simple : s_t_do.length
                  ≤ (token_to_stalled_token Di_new s_t_ro).length := by
                rw [← htdlen13]; exact hLlen_le
              have hrepl_prefix : ∀ (A : DV) (x : BitVec 32) (k1 k2 : Nat), k1 ≤ k2 →
                  A ++ List.replicate k1 x <+: A ++ List.replicate k2 x := by
                intro A x k1 k2 hk
                refine ⟨List.replicate (k2 - k1) x, ?_⟩
                rw [List.append_assoc, ← List.replicate_add, show k1 + (k2 - k1) = k2 by omega]
              have hvlen0 : i_v.length ≤ mi_v.length := (strict_prefix_is_prefix _ _ hvv).length_le
              set minLen_old0 := min mi_d.length (min i_v.length mi_r.length) with hminLen_old0_def
              by_cases hbneck : i_v.length ≤ min mi_d.length mi_r.length
              · -- hard case: v was the old bottleneck. `dvr_stable'_bottleneck_stutter_take`
                -- (scratch.lean) gives the real `mi_d` data's stutter shape directly, up to
                -- whichever of `s_t_do.length`/`minLen_new` is smaller.
                have hold0_eq : minLen_old0 = i_v.length := by rw [hminLen_old0_def]; omega
                have hnew_mono : i_v.length ≤ minLen_new := by rw [hminLen_new_def]; omega
                have hs_t_Di_eq : to_tokens mi_d i_v mi_r = s_t_Di := by rw [h12, h4]
                have htokLen_eq : (token_to_stalled_token (to_tokens mi_d i_v mi_r) mi_r).length
                    = s_t_do.length := by rw [hs_t_Di_eq, ← hs_t_ro_eq]; exact htdlen13
                rw [hold0_eq] at h14
                have hL_ge : i_v.length ≤ s_t_do.length := by
                  have hlc := congrArg List.length h14
                  simp only [List.length_append, List.length_replicate, List.length_take] at hlc
                  omega
                by_cases hcase : s_t_do.length ≤ minLen_new
                · -- old buffer's whole length already fits within the new real-data window
                  have hgen : mi_d.take s_t_do.length = mi_d.take i_v.length ++
                      List.replicate (s_t_do.length - i_v.length)
                        ((mi_d.take i_v.length).getLastD default) :=
                    dvr_stable'_bottleneck_stutter_take mi_d i_v mi_r h1 hbneck s_t_do.length
                      hL_ge htokLen_eq.symm.le (by omega)
                  have hstdo_eq : s_t_do = mi_d.take s_t_do.length := h14.trans hgen.symm
                  rw [hstdo_eq]
                  exact (List.take_prefix_take_left hcase).trans (List.prefix_append _ _)
                · -- old buffer's length extends past the new real-data window
                  push Not at hcase
                  have hgen : mi_d.take minLen_new = mi_d.take i_v.length ++
                      List.replicate (minLen_new - i_v.length)
                        ((mi_d.take i_v.length).getLastD default) :=
                    dvr_stable'_bottleneck_stutter_take mi_d i_v mi_r h1 hbneck minLen_new
                      hnew_mono (by rw [htokLen_eq]; omega) hminLen_new_le_d
                  have hlastval_eq : (mi_d.take minLen_new).getLastD default
                      = (mi_d.take i_v.length).getLastD default := by
                    by_cases hgap : minLen_new = i_v.length
                    · rw [hgap]
                    · have hgt : i_v.length < minLen_new :=
                        lt_of_le_of_ne hnew_mono (Ne.symm hgap)
                      rw [hgen, getLastD_append_right_dv _ _ (by
                        intro hcontra
                        have hlc := congrArg List.length hcontra
                        simp at hlc
                        omega)]
                      have hsucc : minLen_new - i_v.length = (minLen_new - i_v.length - 1) + 1 := by
                        omega
                      rw [hsucc, getLastD_replicate_succ_dv]
                  have hk2eq : (minLen_new - i_v.length)
                      + ((token_to_stalled_token Di_new s_t_ro).length - minLen_new)
                      = (token_to_stalled_token Di_new s_t_ro).length - i_v.length := by omega
                  have hle_final : s_t_do.length - i_v.length
                      ≤ (token_to_stalled_token Di_new s_t_ro).length - i_v.length := by omega
                  rw [h14, hlastval_eq, hgen, List.append_assoc, ← List.replicate_add, hk2eq]
                  exact hrepl_prefix (mi_d.take i_v.length)
                    ((mi_d.take i_v.length).getLastD default) (s_t_do.length - i_v.length) _
                    hle_final
              · -- v was NOT the old bottleneck: growing v doesn't move `minLen` at all, so both
                -- shapes share the same real prefix and only their stutter-tail lengths differ
                have hn_eq : minLen_new = minLen_old0 := by
                  rw [hminLen_new_def, hminLen_old0_def]; omega
                rw [hn_eq, h14]
                exact hrepl_prefix (mi_d.take minLen_old0)
                  ((mi_d.take minLen_old0).getLastD default) _ _ (by omega)
            refine ⟨almost_mid, mid3, ?_⟩
            dsimp [reducePortMapgetIO, almost_mid, mid3]
            refine ⟨?_, ?_, ?_⟩
            · -- init -> almost_mid : "vi" port update (same shape as case 2.1's)
              dsimp [Module.liftL, Module.liftR]
              have ha' : s_h_v <<: v := by rw [h3]; exact ha
              have hdvr : dvr_stable' s_h_d v s_h_r 0#32 := by rw [h2, h4]; exact he
              exact ⟨⟨⟨⟨ha', hb, rfl, rfl, hdvr⟩, rfl⟩, rfl⟩, rfl⟩
            · -- almost_mid -> mid3 : chain the three internal connects via existSR.step; the
              -- membership proofs below pick out internals[0]/[1]/[2] by position (declaration
              -- order in `h2t_t2h_buf_s`), mirroring case 2.1's single-step use of
              -- `List.mem_cons_self` -- if the macro-generated `internals` list order doesn't
              -- actually match declaration order, these three membership terms (and hence which
              -- `?_` goal below corresponds to which connect) need reordering accordingly
              refine existSR.step _ mid1 _ _ List.mem_cons_self ?_
                (existSR.step _ mid2 _ _ (List.mem_cons_of_mem _ List.mem_cons_self) ?_
                  (existSR.step _ mid3 _ _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
                    (existSR.done _)))
              · -- (1): almost_mid -> mid1 satisfies the h2t.Do -> t2h.Di connect's relation --
                -- identical reasoning to case 2.1's analogous step (Di strictly grows to Di_new,
                -- h2t's own state is untouched by this connect)
                dsimp [mid1, Module.liftL, Module.liftR]
                have hDi_eq : Di_new = to_tokens s_h_d mi_v s_h_r := by rw [hDi_new_def, h2]
                have hstrict : s_t_Di <<: Di_new :=
                  (strict_prefix_iff_prefix_neq _ _).mpr ⟨hDi_mono, by rw [hDi_new_def]; exact heq⟩
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_bd_in,s_bd_out⟩,⟨s_h_d,mi_v,s_h_r⟩,⟨s_t_Di,s_t_ro,s_t_do⟩⟩, Di_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, hDi_eq⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨⟨⟨hstrict, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              · -- (2): mid1 -> mid2 satisfies the t2h.do -> buf_d.in connect's relation --
                -- `s_t_do_new` is the canonical shape directly, so `token_data` follows from the
                -- general `token_data_stalled_token_filled` lemma; growth (`s_t_do <<: s_t_do_new`)
                -- needs "`mi_d` holds during the stall", not yet proven -- deferred
                dsimp [mid1, mid2, s_t_do_new, Module.liftL, Module.liftR]
                have hdvr' : dvr_stable' mi_d mi_v mi_r := by rw [hb]; exact he
                have hDi_new_eq2 : to_tokens mi_d (mi_v.take minLen_new) mi_r = Di_new := by
                  rw [hDi_new_def, h4, to_tokens_take_min mi_d mi_v mi_r false false, hminLen_new_def]
                have hs_t_ro_eq : s_t_ro = mi_r := by rw [h7, h4]
                have hminmin2 : minLen_new
                    = min mi_d.length (min (mi_v.take minLen_new).length mi_r.length) := by
                  rw [List.length_take]; omega
                have htd : token_data (token_to_stalled_token Di_new s_t_ro)
                    (mi_d.take minLen_new ++
                      List.replicate ((token_to_stalled_token Di_new s_t_ro).length - minLen_new)
                        ((mi_d.take minLen_new).getLastD default)) := by
                  rw [hs_t_ro_eq]
                  have hkey := token_data_stalled_token_filled mi_d (mi_v.take minLen_new) mi_r
                    minLen_new hminmin2 (dvr_stable'_take_v mi_d mi_v mi_r 0 false false minLen_new hdvr')
                  rwa [hDi_new_eq2] at hkey
                have hgrow : s_t_do <<: s_t_do_new := by
                  have hmono_tok0 : token_to_stalled_token s_t_Di s_t_ro
                      <+: token_to_stalled_token Di_new s_t_ro :=
                    token_to_stalled_token_mono_data s_t_Di s_t_ro 0 Di_new hDi_mono
                  have hstrict_tok0 : token_to_stalled_token s_t_Di s_t_ro
                      <<: token_to_stalled_token Di_new s_t_ro :=
                    (strict_prefix_iff_prefix_neq _ _).mpr ⟨hmono_tok0, hg_eq⟩
                  have hlen_lt0 : (token_to_stalled_token s_t_Di s_t_ro).length
                      < (token_to_stalled_token Di_new s_t_ro).length :=
                    ((strict_prefix_iff_prefix_length _ _).mp hstrict_tok0).2
                  have htdlen13 : (token_to_stalled_token s_t_Di s_t_ro).length = s_t_do.length :=
                    token_data_length _ _ h13
                  have htdlen_new : (token_to_stalled_token Di_new s_t_ro).length
                      = s_t_do_new.length := token_data_length _ _ htd
                  refine (strict_prefix_iff_prefix_length _ _).mpr ⟨hgrow0, ?_⟩
                  omega
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_bd_in,s_bd_out⟩,⟨s_h_d,mi_v,s_h_r⟩,⟨Di_new,s_t_ro,s_t_do_new⟩⟩,
                  s_t_do_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, rfl, hgrow, htd, rfl⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨⟨(by rw [h8]; exact hgrow), rfl, rfl⟩, rfl⟩, rfl⟩
              · -- (3): mid2 -> mid3 satisfies the t2h.vo -> buf_v.in connect's relation --
                -- t2h's `vo` output is pure combinational (reads the state, doesn't change it),
                -- so the only real content is `s_bv_in <<: s_bv_in_new`, which follows from
                -- `token_to_stalled_token`'s monotonicity in its data argument (`hDi_mono`) plus
                -- `hg_eq`'s negation forcing strictness
                dsimp [mid2, mid3, Module.liftL, Module.liftR]
                have hmono_tok : token_to_stalled_token s_t_Di s_t_ro
                    <+: token_to_stalled_token Di_new s_t_ro :=
                  token_to_stalled_token_mono_data s_t_Di s_t_ro 0 Di_new hDi_mono
                have hstrict_tok : token_to_stalled_token s_t_Di s_t_ro
                    <<: token_to_stalled_token Di_new s_t_ro :=
                  (strict_prefix_iff_prefix_neq _ _).mpr ⟨hmono_tok, hg_eq⟩
                have hlen_lt : (token_to_stalled_token s_t_Di s_t_ro).length
                    < (token_to_stalled_token Di_new s_t_ro).length :=
                  ((strict_prefix_iff_prefix_length _ _).mp hstrict_tok).2
                have hstrict_bv : s_bv_in <<: s_bv_in_new := by
                  dsimp only [s_bv_in_new]
                  rw [h10]
                  simp only [token_valid]
                  exact (strict_prefix_iff_prefix_length _ _).mpr
                    ⟨List.IsPrefix.map Option.isSome hmono_tok, by simpa using hlen_lt⟩
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨mid2, s_bv_in_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨hstrict_bv, rfl, rfl⟩, rfl⟩
                       -- (should be immediate from `s_bv_in_new`'s definition)
            · -- final state matches φ: same conjuncts as case 2.1's, but now with `hg_eq` replaced
              -- by its negation -- every place 2.1 used `hg_eq`/`hd_eq`/`hv_eq` to show the buffered
              -- outputs/invariants are unchanged, this case instead needs the *new* stalled-token
              -- value (`Di_new`, `s_t_do_new`, `s_bv_in_new`) to satisfy the same shape facts
              simp only [φ]
              have hminLen_mono :
                  min mi_d.length (min i_v.length mi_r.length) ≤ minLen_new := by
                have hvlen : i_v.length ≤ mi_v.length := (strict_prefix_is_prefix _ _ hvv).length_le
                rw [hminLen_new_def]; omega
              have hbd_out_le : s_bd_out <+: mi_d.take minLen_new :=
                h5.trans (List.take_prefix_take_left hminLen_mono)
              have hbv_out_le : s_bv_out <+: mi_v.take minLen_new := by
                have hitake_eq : i_v.take (min mi_d.length (min i_v.length mi_r.length))
                    = mi_v.take (min mi_d.length (min i_v.length mi_r.length)) :=
                  take_eq_of_prefix_of_le i_v mi_v (strict_prefix_is_prefix _ _ hvv)
                    (min mi_d.length (min i_v.length mi_r.length)) (by omega)
                have h6' := h6
                rw [hitake_eq] at h6'
                exact h6'.trans (List.take_prefix_take_left hminLen_mono)
              have hdvr' : dvr_stable' mi_d mi_v mi_r := by rw [hb]; exact he
              have hDi_new_eq2 : to_tokens mi_d (mi_v.take minLen_new) mi_r = Di_new := by
                rw [hDi_new_def, h4, to_tokens_take_min mi_d mi_v mi_r false false, hminLen_new_def]
              have hs_t_ro_eq : s_t_ro = mi_r := by rw [h7, h4]
              have hvtake_len : (mi_v.take minLen_new).length = minLen_new := by
                rw [List.length_take]; omega
              have hminmin2 : minLen_new
                  = min mi_d.length (min (mi_v.take minLen_new).length mi_r.length) := by
                rw [List.length_take]; omega
              have htd : token_data (token_to_stalled_token Di_new s_t_ro) s_t_do_new := by
                dsimp only [s_t_do_new]
                rw [hs_t_ro_eq]
                have hkey := token_data_stalled_token_filled mi_d (mi_v.take minLen_new) mi_r
                  minLen_new hminmin2 (dvr_stable'_take_v mi_d mi_v mi_r 0 false false minLen_new hdvr')
                rwa [hDi_new_eq2] at hkey
              have hgrow : s_t_do <+: s_t_do_new := hgrow0
              have hbd_mono : s_bd_out <+: s_t_do_new := by
                rw [h8] at h9; exact h9.trans hgrow
              have hbv_mono : s_bv_in <+: s_bv_in_new := by
                rw [h10]; dsimp only [s_bv_in_new]; simp only [token_valid]
                exact List.IsPrefix.map Option.isSome (token_to_stalled_token_mono_data
                  s_t_Di s_t_ro 0 Di_new hDi_mono)
              obtain ⟨tailLen2, heq2, hcond2⟩ :=
                to_tokens_stalled_tail_shape_aux minLen_new (mi_v.take minLen_new) mi_r mi_d
                  hvtake_len (by omega)
                  (dvr_stable'_take_v mi_d mi_v mi_r 0 false false minLen_new hdvr')
              rw [hDi_new_eq2] at heq2
              set F : Tok := to_tokens_filled mi_d (mi_v.take minLen_new) mi_r false false none
                with hF_def
              have hminmin : min mi_d.length (min (mi_v.take minLen_new).length mi_r.length)
                  = minLen_new := by rw [hvtake_len]; omega
              have htv := token_valid_to_tokens_filled mi_d (mi_v.take minLen_new) mi_r
                false false none (by simp)
              rw [hminmin, ← hF_def] at htv
              have htv' : token_valid F = mi_v.take minLen_new := by
                rw [htv, List.take_take, min_self]
              have hv_eq : s_bv_in_new = mi_v.take minLen_new ++
                  List.replicate (s_bv_in_new.length - minLen_new) true := by
                have key : s_bv_in_new
                    = token_valid F ++ List.replicate tailLen2 (F.getLastD none).isSome := by
                  show token_valid (token_to_stalled_token Di_new s_t_ro) = _
                  rw [hs_t_ro_eq, heq2]
                  simp only [token_valid, List.map_append, List.map_replicate]
                rw [htv'] at key
                by_cases htl2 : tailLen2 = 0
                · subst htl2
                  simp only [List.replicate_zero, List.append_nil] at key
                  rw [key, hvtake_len]
                  simp
                · obtain ⟨hvgl, -⟩ := hcond2 htl2
                  have hlast_eq : (F.getLastD none).isSome = (mi_v.take minLen_new).getLastD false := by
                    rw [← getLastD_map_isSome, ← token_valid, htv']
                  rw [hlast_eq, hvgl] at key
                  have hlen_new : s_bv_in_new.length = minLen_new + tailLen2 := by
                    rw [key, List.length_append, List.length_replicate, hvtake_len]
                  rw [hlen_new, key]
                  congr 2
                  omega
              exact ⟨(show dvr_stable' mi_d mi_v mi_r by rw [hb]; exact he),
                h2, trivial, h4, hbd_out_le, hbv_out_le, h7, trivial, hbd_mono, rfl,
                h11.trans hbv_mono, hDi_new_def, htd,
                -- `s_t_do_new`'s canonical shape is now true by construction; only its length
                -- needs rewriting to match the replicate count used in `s_t_do_new`'s own def
                (by rw [← token_data_length _ _ htd]), hv_eq⟩
      · -- ro input: growing r always needs h2t's "ri" internal step (to resync s_h_r),
        -- then 3 levels depending on how far the growth propagates:
        --   0. to_tokens(d,v,r) unchanged AND the stalled token (token_to_stalled_token Di r)
        --      unchanged -> nothing else moves (port update + ri-sync only)
        --   1. to_tokens unchanged but the stalled token changes (more data releases from
        --      the stall since ready grew) -> + do/vo -> buffer.in connect steps;
        --      buffer OUTPUTS stay the same (minLen unaffected)
        --   2. to_tokens(d,v,r) changes too (r became the new bottleneck) -> + Do/Di connect
        --      + do/vo -> buffer.in connect + buffer internal release (outputs change too)
        sorry
    · exfalso; exact PortMap.getIO_not_contained_false hi HContains
  · -- Output
    intro ident mid_i v hi
    by_cases HContains : wire_top_m.outputs.contains ident
    · obtain ⟨ i_d , i_v , i_r⟩ := init_i
      obtain ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩ := init_s
      simp [wire_top_m] at HContains
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := Hφ
      rcases HContains with rfl | rfl | rfl
      · -- dto output
        rw [PortMap.rw_rule_execution (by dsimp [reducePortMapgetIO])] at hi
        dsimp [reducePortMapgetIO] at v hi
        obtain ⟨ hmid, hv ⟩ := hi
        subst hmid
        have htake_pre : i_d.take (min i_d.length (min i_v.length i_r.length)) <+: s_bd_in := by
          rw [h8, h14]; exact List.prefix_append _ _
        refine ⟨ ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩,
                 ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, i_d.take (min i_d.length (min i_v.length i_r.length)) ⟩,
                   ⟨ s_h_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩, ?_⟩
        refine ⟨existSR.done _, ?_, ?_⟩
        · dsimp [reducePortMapgetIO, Module.liftL, Module.liftR]
          rw [hv]
          repeat' first | exact h5 | exact htake_pre | rfl | constructor
        · simp only [φ]
          exact ⟨h1, h2, h3, h4, List.prefix_refl _, h6, h7, h8, htake_pre, h10, h11, h12, h13, h14, h15⟩
      · -- vo output
        rw [PortMap.rw_rule_execution (by dsimp [reducePortMapgetIO])] at hi
        dsimp [reducePortMapgetIO] at v hi
        obtain ⟨ hmid, hv ⟩ := hi
        subst hmid
        have htake_pre_v : i_v.take (min i_d.length (min i_v.length i_r.length)) <+: s_bv_in := by
          rw [h15]; exact List.prefix_append _ _
        refine ⟨ ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩,
                 ⟨⟨ s_bv_in, i_v.take (min i_d.length (min i_v.length i_r.length)) ⟩, ⟨ s_bd_in, s_bd_out ⟩,
                   ⟨ s_h_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩, ?_⟩
        refine ⟨existSR.done _, ?_, ?_⟩
        · dsimp [reducePortMapgetIO, Module.liftL, Module.liftR]
          rw [hv]
          repeat' first | exact h6 | exact htake_pre_v | rfl | constructor
        · simp only [φ]
          exact ⟨h1, h2, h3, h4, h5, List.prefix_refl _, h7, h8, h9, h10, htake_pre_v, h12, h13, h14, h15⟩
      · -- ri output
        rw [PortMap.rw_rule_execution (by dsimp [reducePortMapgetIO])] at hi
        dsimp [reducePortMapgetIO] at v hi
        obtain ⟨ hmid, hv ⟩ := hi
        subst hmid
        refine ⟨ ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩,
                 ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩, ?_⟩
        refine ⟨existSR.done _, ?_, ?_⟩
        · dsimp [reducePortMapgetIO, Module.liftL, Module.liftR]
          rw [hv, h4]
          and_intros <;> rfl
        · simp only [φ]
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    · exfalso; exact PortMap.getIO_not_contained_false hi HContains
  · -- Internal
    intro rule mid_i hr hstep
    simp [wire_top_m, wire_m] at hr

theorem refines : wire_top_m ⊑ h2t_t2h_buf_m := ⟨inferInstance, φ, refines', refines_init⟩

end Graphiti.LICircuits.Wire
