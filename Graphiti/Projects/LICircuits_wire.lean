import Graphiti.Projects.CombinationalStream

namespace Graphiti.LICircuits.Wire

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
abbrev DV := List (BitVec 32)               --  data vector
abbrev Tok := List (Option (BitVec 32))     --  data tocken

-- Implementation of 𝒜(·)
def to_tokens (d: DV) (v r: D)
              (v0: Bool:= false) (r0: Bool:= false): Tok :=
  match d, v, r   with
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | dh :: dt, vh :: vt, rh :: rt =>
    (if (¬vh ∨ (v0 ∧ ¬r0)) then none else some dh) :: to_tokens dt vt rt vh rh

-- len(to_tokens d v r) = min len(d) len(v) len(r) (ported from LICircuits.lean:168)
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
theorem to_tokens_take (n : Nat) (d : DV) (v r : D) (v0 r0 : Bool)
    (hd : n ≤ d.length) (hv : n ≤ v.length) (hr : n ≤ r.length) :
    to_tokens (d.take n) (v.take n) (r.take n) v0 r0 = (to_tokens d v r v0 r0).take n := by
  induction n generalizing d v r v0 r0 with
  | zero => simp [to_tokens]
  | succ n ih =>
    cases d with
    | nil => simp at hd
    | cons d0 dt =>
      cases v with
      | nil => simp at hv
      | cons vh vt =>
        cases r with
        | nil => simp at hr
        | cons rh rt =>
          show (if (¬vh ∨ (v0 ∧ ¬r0)) then (none : Option (BitVec 32)) else some d0) ::
              to_tokens (dt.take n) (vt.take n) (rt.take n) vh rh
            = ((if (¬vh ∨ (v0 ∧ ¬r0)) then (none : Option (BitVec 32)) else some d0) ::
                to_tokens dt vt rt vh rh).take (n + 1)
          rw [List.take_succ_cons]
          congr 1
          exact ih dt vt rt vh rh (by simpa using hd) (by simpa using hv) (by simpa using hr)

-- minLen unchanged -> to_tokens unchanged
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

def token_to_stalled_token (data : Tok) (ready : D) (c : Nat := 0) : Tok :=
  match data, ready with
  | [], _ => []
  | _, [] => []
  | x :: xs, r :: rs =>
    if (x.isNone && c≠0 ) then token_to_stalled_token  xs (r :: rs) (c-1)      -- skip
    else  x ::
          (if r || x.isNone then token_to_stalled_token xs  rs       (c)       -- advance
          else                   token_to_stalled_token (x :: xs) rs (c+1))    -- stall

-- length <= ready.length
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
def token_valid (s : Tok) : D := s.map Option.isSome
-- token_data : when D has some value, d is the same value otherwise d can be anything
def token_data (D : Tok) (d : DV) : Prop :=
  match D, d with
  | [], []                 => True
  | [], _ :: _             => False
  | _ :: _, []             => False
  | none :: xs, _ :: ys    => token_data xs ys
  | some x :: xs, y::ys    => x = y ∧  token_data xs ys

def vr_stable (v r: D) (vstay : Bool := false ) (rstay: Bool := false): Prop:=
  match v, r with
  | [], _              => True
  | _, []              => True
  | v0 :: vs, r0 :: rs =>
      (vstay -> v0 = true) ∧  (rstay -> r0 = true) ∧
      (if (r0 == v0) then vr_stable vs rs false false  -- if there were any data it is transfered
      else if (r0 = true ∧ v0 = false) then vr_stable vs rs false true
      else vr_stable vs rs true false  -- r0 = false ∧ v0 = true
      )

def dvr_stable (d : DV) (v r: D) (d0 : BitVec 32:= 0) (vstay : Bool := false ) (rstay: Bool := false) : Prop:=
  match d, v, r with
  | [], _, _              => True
  | _, [], _              => True
  | _, _, []             => True
  | d1 :: ds, v0 :: vs, r0 :: rs =>
      (vstay -> d0 = d1) ∧ (vstay -> v0 = true) ∧  (rstay -> r0 = true) ∧
      (if (r0 == v0) then dvr_stable ds vs rs d1 false false  -- if there were any data it is transfered
      else if (r0 = true ∧ v0 = false) then dvr_stable ds vs rs d1 false true
      else dvr_stable ds vs rs d1 true false  -- r0 = false ∧ v0 = true
      )

-- dvr_stable hold lemma: while r stays false (active hold), d stays pinned at d0, v stays true
theorem dvr_stable_hold (d : DV) (v r : D) (d0 : BitVec 32) (n : Nat) :
    n ≤ d.length → n ≤ v.length → n ≤ r.length →
    r.take n = List.replicate n false →
    dvr_stable d v r d0 true false →
    d.take n = List.replicate n d0 ∧ v.take n = List.replicate n true := by
  induction n generalizing d v r d0 with
  | zero => intro _ _ _ _ _; simp
  | succ n ih =>
    intro hd hv hr hrfalse hstable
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
      obtain ⟨hd0, hv0, -, hrest⟩ := hstable
      have hd0' : d0 = d1 := hd0 trivial
      have hv0' : v0 = true := hv0 trivial
      subst hv0'
      have hr0 : r0 = false ∧ rs.take n = List.replicate n false := by
        rw [List.take_succ_cons, List.replicate_succ, List.cons.injEq] at hrfalse
        exact hrfalse
      rw [hr0.1] at hrest
      have hrest' : dvr_stable ds vs rs d1 true false := by
        rw [if_neg (show ¬((false:Bool) == true) = true by decide),
            if_neg (show ¬((false = true) ∧ (true = false)) by decide)] at hrest
        exact hrest
      have hd' : n ≤ ds.length := by simp only [List.length_cons] at hd; omega
      have hv' : n ≤ vs.length := by simp only [List.length_cons] at hv; omega
      have hr' : n ≤ rs.length := by simp only [List.length_cons] at hr; omega
      obtain ⟨ihd, ihv⟩ := ih ds vs rs d1 hd' hv' hr' hr0.2 hrest'
      rw [← hd0'] at ihd
      refine ⟨?_, ?_⟩
      · rw [List.take_succ_cons, List.replicate_succ, ← hd0', ihd]
      · rw [List.take_succ_cons, List.replicate_succ, ihv]

-- dvr_stable drop: unfolding n steps leaves *some* valid continuation state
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
theorem dvr_stable_step (d1 : BitVec 32) (ds : DV) (v0 r0 : Bool) (vs rs : D)
    (d0 : BitVec 32) (vstay rstay : Bool)
    (hstable : dvr_stable (d1 :: ds) (v0 :: vs) (r0 :: rs) d0 vstay rstay)
    (hv0 : v0 = true) (hr0 : r0 = false) :
    dvr_stable ds vs rs d1 true false := by
  simp only [dvr_stable] at hstable
  obtain ⟨-, -, -, hrest⟩ := hstable
  subst hv0; subst hr0
  rw [if_neg (show ¬((false:Bool) == true) = true by decide),
      if_neg (show ¬((false = true) ∧ (true = false)) by decide)] at hrest
  exact hrest

def handshake_to_token_m (s : String := "") : StringModule (Named s (DV × D × D)) := -- (d, v, r)
  { inputs := [(↑"di", ⟨ Named s!"{s}.di" DV, λ s tt s' => s.1 <<: tt ∧ s'.1 = tt ∧ s'.2 = s.2 ∧ dvr_stable tt s.2.1 s.2.2⟩),
               (↑"vi", ⟨ Named s!"{s}.vi" D, λ s tt s' => s.2.1 <<: tt ∧ s'.2.1 = tt ∧ s'.1 = s.1 ∧ s'.2.2 = s.2.2 ∧ dvr_stable s.1 tt s.2.2⟩)].toAssocList,
    outputs := [(↑"Do", ⟨ Named s!"{s}.Do" Tok, λ s tt s' => s = s' ∧ tt = to_tokens s.1 s.2.1 s.2.2⟩),
                (↑"ri", ⟨ Named s!"{s}.ri" D, λ s tt s' => s = s' ∧ tt = s.2.2 ⟩)].toAssocList
    internals := [λ s s' => s.2.2 <+: s'.2.2 ∧ dvr_stable s'.1 s'.2.1 s'.2.2 ∧ s'.1 = s.1 ∧ s'.2.1 = s.2.1]
    init_state := λ s => s = default
  }

def token_to_handshake_m (s : String := "") : StringModule (Named s (Tok × D × DV)) := -- (Di , r, d)
  { inputs := [(↑"Di", ⟨ Named s!"{s}.Di" Tok, λ s tt s' => s.1 <<: tt ∧ s'.1 = tt ∧ s'.2.1 = s.2.1 ∧ s'.2.2 = s.2.2⟩),
               (↑"ro", ⟨ Named s!"{s}.ro" D, λ s tt s' => s.2.1 <<: tt ∧ s'.2.1 = tt ∧ s'.1 = s.1 ∧ s'.2.2 = s.2.2 ∧
                          dvr_stable s.2.2 (token_valid (token_to_stalled_token s.1 tt)) tt⟩)].toAssocList, -- vr_stable of outputed valid and the ready in the input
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
{ inputs := [(↑"di", ⟨ Named s!"{s}.di" DV, λ s tt s' => s.1 <<: tt ∧ s'.1 = tt ∧ s'.2.1 = s.2.1 ∧ s'.2.2 = s.2.2 ∧ dvr_stable tt s.2.1 s.2.2⟩),
            (↑"vi", ⟨ Named s!"{s}.vi" D, λ s tt s' => s.2.1 <<: tt ∧ s'.2.1 = tt ∧ s'.1 = s.1 ∧ s'.2.2 = s.2.2 ∧ dvr_stable s.1 tt s.2.2⟩),
            (↑"ro", ⟨ Named s!"{s}.ro" D, λ s tt s' => s.2.2 <<: tt ∧ s'.2.2 = tt ∧ s'.1 = s.1 ∧ s'.2.1 = s.2.1 ∧ dvr_stable s.1 s.2.1 tt⟩)].toAssocList, -- Note : added to match the T2H rule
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
  outputs := [(↑"out", ⟨ Named s!"{s}.out" D, λ s tt s' => s = s' ∧ tt = s.2 ⟩)].toAssocList
  internals := [λ s s' => s.2 <+: s'.2 ∧ s'.2 <+: s.1 ∧ s'.1 = s.1]
  init_state := λ s => s = default
 }

def buffer_DV_m (s : String := "") : StringModule (Named s (DV × DV)) :=
 {
  inputs := [(↑"in", ⟨ Named s!"{s}.in" DV, λ s tt s' => s.1 <<: tt ∧ s'.1 = tt ∧ s'.2 = s.2 ⟩)].toAssocList,
  outputs := [(↑"out", ⟨ Named s!"{s}.out" DV, λ s tt s' => s = s' ∧ tt = s.2 ⟩)].toAssocList
  internals := [λ s s' => s.2 <+: s'.2 ∧ s'.2 <+: s.1 ∧ s'.1 = s.1]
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

  dvr_stable i_d i_v i_r ∧
  -- inputs
  s_h_d = i_d ∧
  s_h_v = i_v ∧
  s_h_r = i_r ∧
  -- outputs
  s_bd_out = i_d.take minLen ∧
  s_bv_out = i_v.take minLen ∧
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
  s_bv_in = i_v.take minLen ++ List.replicate (s_bv_in.length - minLen) (true)



#eval token_to_stalled_token [some 1, some 2] [true,true]
theorem refines_init : Module.refines_initial wire_top_m h2t_t2h_buf_m φ := by
  intro i hi
  obtain ⟨ d,v,r⟩ := i
  simp [wire_top_m, wire_m] at hi
  refine ⟨ ⟨⟨[], []⟩, ⟨[], []⟩, ⟨[],[],[]⟩, ⟨[],[],[]⟩⟩ ,?_, ?_⟩
  <;> obtain ⟨ rfl, rfl, rfl⟩ := hi
  · simp [h2t_t2h_buf_m, handshake_to_token_m, token_to_handshake_m, buffer_D_m, buffer_DV_m, default]
  · simp only [φ, show (default : DV) = [] from rfl, show (default : D) = [] from rfl,
      dvr_stable, to_tokens, token_to_stalled_token, token_valid, List.nil_prefix, and_true,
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
            have hdvr : dvr_stable v s_h_v s_h_r 0#32 := by rw [h3, h4]; exact he
            exact ⟨⟨⟨⟨ha', hb, rfl, hdvr⟩, rfl⟩, rfl⟩, rfl⟩
          · simp only [φ]
            rw [hminEq] at h5 h6 h14 h15
            rw [htake] at h5 h14
            exact ⟨(show dvr_stable mi_d mi_v mi_r by rw [hb]; exact he),
                   True.intro, h3, h4, h5, h6, h7, h8, h9, h10, h11, heq, h13, h14, h15⟩
        · -- di input, genuinely grows: mirrors "vi" case's split on hcap, with d/v roles swapped
          by_cases hcap : (token_to_stalled_token s_t_Di s_t_ro).length = s_t_ro.length
          · -- 2.1: ready already capped -> stalled token unchanged; buffers just release more
            have hdd : i_d <<: mi_d := by rw [hb]; exact ha
            set Di_new := to_tokens mi_d mi_v s_h_r with hDi_new_def
            set minLen_new := min mi_d.length (min mi_v.length mi_r.length) with hminLen_new_def
            have hDi_mono : s_t_Di <+: Di_new := by
              rw [h12, hDi_new_def]
              exact to_tokens_mono i_d mi_d mi_v mi_v s_h_r s_h_r
                (strict_prefix_is_prefix _ _ hdd) (List.prefix_refl _) (List.prefix_refl _)
            have hg_eq : token_to_stalled_token s_t_Di s_t_ro
                = token_to_stalled_token Di_new s_t_ro :=
              token_to_stalled_token_eq_of_capped s_t_Di Di_new s_t_ro 0 hDi_mono hcap
            have hd_eq : s_t_do = mi_d.take minLen_new ++
                List.replicate (s_t_do.length - minLen_new)
                  ((mi_d.take minLen_new).getLastD default) := by
              sorry
            have hv_eq : s_bv_in = mi_v.take minLen_new ++
                List.replicate (s_bv_in.length - minLen_new) true := by
              sorry
            refine ⟨ ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩,
                     ⟨⟨ s_bv_in, mi_v.take minLen_new ⟩, ⟨ s_bd_in, mi_d.take minLen_new ⟩,
                       ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩, ?_⟩
            dsimp [reducePortMapgetIO]
            refine ⟨?_, ?_, ?_⟩
            · -- init -> mid : "di" port update
              dsimp [Module.liftL, Module.liftR]
              have ha' : s_h_d <<: v := by rw [h2]; exact ha
              have hdvr : dvr_stable v s_h_v s_h_r 0#32 := by rw [h3, h4]; exact he
              exact ⟨⟨⟨⟨ha', hb, rfl, hdvr⟩, rfl⟩, rfl⟩, rfl⟩
            · -- mid -> final : case 2.1 chain (a)(b)(c)
              have hdlen : i_d.length ≤ mi_d.length := (strict_prefix_is_prefix _ _ hdd).length_le
              have hminLen_mono :
                  min i_d.length (min mi_v.length mi_r.length) ≤ minLen_new := by
                rw [hminLen_new_def]; omega
              have hbv_len_le : s_bv_out.length ≤ minLen_new := by
                rw [h6, List.length_take]; omega
              have hbd_len_le : s_bd_out.length ≤ minLen_new := by
                rw [h5, List.length_take]; omega
              have hbv_take_le : s_bv_out.length ≤ (mi_v.take minLen_new).length := by
                rw [List.length_take]; omega
              have hbd_take_le : s_bd_out.length ≤ (mi_d.take minLen_new).length := by
                rw [List.length_take]; omega
              have hbv_out_pre : s_bv_out <+: mi_v.take minLen_new := by
                rw [h6]; exact List.take_prefix_take_left hminLen_mono
              have hbd_out_pre : s_bd_out <+: mi_d.take minLen_new := by
                have h1' := take_eq_of_prefix_of_le s_bd_out s_bd_in h9 s_bd_out.length (le_refl _)
                rw [List.take_length] at h1'
                rw [h1', h8, hd_eq, List.take_append_of_le_length hbd_take_le]
                exact List.take_prefix _ _
              have hDi_eq : Di_new = to_tokens mi_d s_h_v s_h_r := by rw [hDi_new_def, h3]
              have hstrict : s_t_Di <<: Di_new :=
                (strict_prefix_iff_prefix_neq _ _).mpr ⟨hDi_mono, by rw [hDi_new_def]; exact heq⟩
              have step_a : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _ _ List.mem_cons_self ?_ (existSR.done _)
                dsimp [Module.liftL, Module.liftR]
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_bd_in,s_bd_out⟩,⟨mi_d,s_h_v,s_h_r⟩,⟨s_t_Di,s_t_ro,s_t_do⟩⟩, Di_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, hDi_eq⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨⟨⟨hstrict, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              have step_b : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, mi_d.take minLen_new ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _
                  (Module.liftR' (Module.liftL' (fun (s s' : DV × DV) => s.2 <+: s'.2 ∧ s'.2 <+: s.1 ∧ s'.1 = s.1)))
                  ?_ ?_ (existSR.done _)
                · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
                · dsimp [Module.liftR', Module.liftL']
                  have hbd_in_pre : mi_d.take minLen_new <+: s_bd_in := by
                    rw [h8, hd_eq]; exact List.prefix_append _ _
                  repeat' first | exact hbd_out_pre | exact hbd_in_pre | rfl | constructor
              have step_c : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, mi_d.take minLen_new ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in, mi_v.take minLen_new ⟩, ⟨ s_bd_in, mi_d.take minLen_new ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _
                  (Module.liftL' (fun (s s' : D × D) => s.2 <+: s'.2 ∧ s'.2 <+: s.1 ∧ s'.1 = s.1))
                  ?_ ?_ (existSR.done _)
                · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
                · dsimp [Module.liftL']
                  have hbv_in_pre : mi_v.take minLen_new <+: s_bv_in := by
                    rw [hv_eq]; exact List.prefix_append _ _
                  repeat' first | exact hbv_out_pre | exact hbv_in_pre | rfl | constructor
              exact existSR_transitive _ _ _ _ step_a (existSR_transitive _ _ _ _ step_b step_c)
            · -- final state matches φ
              simp only [φ]
              refine ⟨(show dvr_stable mi_d mi_v mi_r by rw [hb]; exact he),
                trivial, h3, h4, rfl, rfl, h7, h8, ?_, ?_, ?_, rfl, ?_, hd_eq, hv_eq⟩
              · rw [h8, hd_eq]; exact List.prefix_append _ _
              · rw [h10, hg_eq]
              · rw [hv_eq]; exact List.prefix_append _ _
              · rw [← hg_eq]; exact h13
          · -- 2.2: chain (a)(b)(c)(d)(e), stalled token also grows
            have hdd : i_d <<: mi_d := by rw [hb]; exact ha
            set Di_new := to_tokens mi_d mi_v s_h_r with hDi_new_def
            set minLen_new := min mi_d.length (min mi_v.length mi_r.length) with hminLen_new_def
            have hDi_mono : s_t_Di <+: Di_new := by
              rw [h12, hDi_new_def]
              exact to_tokens_mono i_d mi_d mi_v mi_v s_h_r s_h_r
                (strict_prefix_is_prefix _ _ hdd) (List.prefix_refl _) (List.prefix_refl _)
            have hdlen : i_d.length ≤ mi_d.length := (strict_prefix_is_prefix _ _ hdd).length_le
            have hminLen_mono :
                min i_d.length (min mi_v.length mi_r.length) ≤ minLen_new := by
              rw [hminLen_new_def]; omega
            have hbv_out_pre2 : s_bv_out <+: mi_v.take minLen_new := by
              rw [h6]; exact List.take_prefix_take_left hminLen_mono
            have hbd_out_pre2 : s_bd_out <+: mi_d.take minLen_new := by
              rw [h5]
              obtain ⟨c, hc⟩ := strict_prefix_is_prefix _ _ hdd
              rw [← hc, List.take_append]
              exact (List.take_prefix_take_left hminLen_mono).trans (List.prefix_append _ _)
            have hgrow : ∃ s_t_do_new s_bv_in_new,
                s_t_do <<: s_t_do_new ∧
                s_bv_in <<: s_bv_in_new ∧
                token_data (token_to_stalled_token Di_new s_t_ro) s_t_do_new ∧
                s_bv_in_new = token_valid (token_to_stalled_token Di_new s_t_ro) ∧
                s_t_do_new = mi_d.take minLen_new ++ List.replicate (s_t_do_new.length - minLen_new)
                  ((mi_d.take minLen_new).getLastD default) ∧
                s_bv_in_new = mi_v.take minLen_new ++
                  List.replicate (s_bv_in_new.length - minLen_new) true := by
              sorry
            obtain ⟨s_t_do_new, s_bv_in_new, hgrow1, hgrow3, hgrow2, hgrow4, hd_eq2, hv_eq2⟩ := hgrow
            have hgrow_bd_pre : mi_d.take minLen_new <+: s_t_do_new := by
              rw [hd_eq2]; exact List.prefix_append _ _
            have hgrow_bv_pre : mi_v.take minLen_new <+: s_bv_in_new := by
              rw [hv_eq2]; exact List.prefix_append _ _
            refine ⟨ ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩,
                     ⟨⟨ s_bv_in_new, mi_v.take minLen_new ⟩, ⟨ s_t_do_new, mi_d.take minLen_new ⟩,
                       ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩, ?_⟩
            dsimp [reducePortMapgetIO]
            refine ⟨?_, ?_, ?_⟩
            · -- init -> mid : "di" port update
              dsimp [Module.liftL, Module.liftR]
              have ha' : s_h_d <<: v := by rw [h2]; exact ha
              have hdvr : dvr_stable v s_h_v s_h_r 0#32 := by rw [h3, h4]; exact he
              exact ⟨⟨⟨⟨ha', hb, rfl, hdvr⟩, rfl⟩, rfl⟩, rfl⟩
            · -- mid -> final : 5-step chain (a)(b)(c)(d)(e)
              have hDi_eq : Di_new = to_tokens mi_d s_h_v s_h_r := by rw [hDi_new_def, h3]
              have hstrict : s_t_Di <<: Di_new :=
                (strict_prefix_iff_prefix_neq _ _).mpr ⟨hDi_mono, by rw [hDi_new_def]; exact heq⟩
              have hbd_grow : s_bd_in <<: s_t_do_new := by rw [h8]; exact hgrow1
              have step_a : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _ _ List.mem_cons_self ?_ (existSR.done _)
                dsimp [Module.liftL, Module.liftR]
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_bd_in,s_bd_out⟩,⟨mi_d,s_h_v,s_h_r⟩,⟨s_t_Di,s_t_ro,s_t_do⟩⟩, Di_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, hDi_eq⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨⟨⟨hstrict, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              have step_b : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self) ?_ (existSR.done _)
                dsimp [Module.liftL, Module.liftR]
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_bd_in,s_bd_out⟩,⟨mi_d,s_h_v,s_h_r⟩,⟨Di_new,s_t_ro,s_t_do_new⟩⟩, s_t_do_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, rfl, hgrow1, hgrow2, rfl⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨⟨hbd_grow, rfl, rfl⟩, rfl⟩, rfl⟩
              have step_c : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in_new, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_ (existSR.done _)
                dsimp [Module.liftL, Module.liftR]
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_t_do_new,s_bd_out⟩,⟨mi_d,s_h_v,s_h_r⟩,⟨Di_new,s_t_ro,s_t_do_new⟩⟩, s_bv_in_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, hgrow4⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨hgrow3, rfl, rfl⟩, rfl⟩
              have step_d : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in_new, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in_new, s_bv_out ⟩, ⟨ s_t_do_new, mi_d.take minLen_new ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _
                  (Module.liftR' (Module.liftL' (fun (s s' : DV × DV) => s.2 <+: s'.2 ∧ s'.2 <+: s.1 ∧ s'.1 = s.1)))
                  ?_ ?_ (existSR.done _)
                · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
                · dsimp [Module.liftR', Module.liftL']
                  repeat' first | exact hbd_out_pre2 | exact hgrow_bd_pre | rfl | constructor
              have step_e : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in_new, s_bv_out ⟩, ⟨ s_t_do_new, mi_d.take minLen_new ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in_new, mi_v.take minLen_new ⟩, ⟨ s_t_do_new, mi_d.take minLen_new ⟩, ⟨ mi_d , s_h_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _
                  (Module.liftL' (fun (s s' : D × D) => s.2 <+: s'.2 ∧ s'.2 <+: s.1 ∧ s'.1 = s.1))
                  ?_ ?_ (existSR.done _)
                · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
                · dsimp [Module.liftL']
                  repeat' first | exact hbv_out_pre2 | exact hgrow_bv_pre | rfl | constructor
              exact existSR_transitive _ _ _ _ step_a
                (existSR_transitive _ _ _ _ step_b
                  (existSR_transitive _ _ _ _ step_c
                    (existSR_transitive _ _ _ _ step_d step_e)))
            · -- final state matches φ
              simp only [φ]
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hb]; exact he
              · trivial
              · exact h3
              · exact h4
              · rfl
              · rfl
              · exact h7
              · first | rfl | trivial
              · exact hgrow_bd_pre
              · exact hgrow4
              · exact hgrow_bv_pre
              · first | rfl | trivial
              · exact hgrow2
              · exact hd_eq2
              · exact hv_eq2
      -- vi input: 3 cases on how far growing v affects to_tokens
      --   1. heq true  (Di unchanged)              -> no internal step (existSR.done)
      --   2. heq false (Di changes), split on hcap (stalled token capped at ready.length):
      --     2.1 hcap true  (stalled token UNCHANGED, hg_eq) -> 3 steps, order-free:
      --           (a) connect'' h2t.Do/t2h.Di  : t2h.Di s_t_Di -> Di_new      [needs s_t_Di <<: Di_new]
      --           (b) buf_d internal            : buf_d.out -> mi_d.take minLen_new [<+: s_bd_in, hd_eq]
      --           (c) buf_v internal            : buf_v.out -> mi_v.take minLen_new [<+: s_bv_in, hv_eq]
      --     2.2 hcap false (stalled token GROWS) -> 5 steps, (a) then (b,c) then (d,e):
      --           (a) connect'' h2t.Do/t2h.Di   : t2h.Di -> Di_new
      --           (b) connect'' t2h.do/buf_d.in : buf_d.in -> new s_t_do  (token_data of Di_new,s_t_ro)
      --           (c) connect'' t2h.vo/buf_v.in : buf_v.in -> new s_bv_in (token_valid of new stalled token)
      --           (d) buf_d internal             : buf_d.out -> mi_d.take minLen_new
      --           (e) buf_v internal             : buf_v.out -> mi_v.take minLen_new
      · -- vi input
        rw [PortMap.rw_rule_execution (by dsimp [reducePortMapgetIO])] at hi
        dsimp [reducePortMapgetIO] at v hi
        obtain ⟨ ha, hb, hc, hd, he⟩ := hi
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
            have hdvr : dvr_stable s_h_d v s_h_r 0#32 := by rw [h2, h4]; exact he
            exact ⟨⟨⟨⟨ha', hb, rfl, rfl, hdvr⟩, rfl⟩, rfl⟩, rfl⟩
          · simp only [φ]
            rw [hminEq] at h5 h6 h14 h15
            rw [htake] at h6 h15
            exact ⟨(show dvr_stable mi_d mi_v mi_r by rw [hb]; exact he),
                   h2, True.intro, h4, h5, h6, h7, h8, h9, h10, h11, heq, h13, h14, h15⟩
        · -- to_tokens changed: connect Do->Di to get Di_new, split on stalled token
          by_cases hcap : (token_to_stalled_token s_t_Di s_t_ro).length = s_t_ro.length
          · -- 2.1: ready already capped -> stalled token unchanged; buffers just release more
            have hvv : i_v <<: mi_v := by rw [hb]; exact ha
            set Di_new := to_tokens mi_d mi_v s_h_r with hDi_new_def
            set minLen_new := min mi_d.length (min mi_v.length mi_r.length) with hminLen_new_def
            have hDi_mono : s_t_Di <+: Di_new := by
              rw [h12, hDi_new_def]
              exact to_tokens_mono mi_d mi_d i_v mi_v s_h_r s_h_r
                (List.prefix_refl _) (strict_prefix_is_prefix _ _ hvv) (List.prefix_refl _)
            have hg_eq : token_to_stalled_token s_t_Di s_t_ro
                = token_to_stalled_token Di_new s_t_ro :=
              token_to_stalled_token_eq_of_capped s_t_Di Di_new s_t_ro 0 hDi_mono hcap
            -- needs: dvr_stable hold lemma (d constant / v true during hold)
            have hd_eq : s_t_do = mi_d.take minLen_new ++
                List.replicate (s_t_do.length - minLen_new)
                  ((mi_d.take minLen_new).getLastD default) := by
              sorry
            have hv_eq : s_bv_in = mi_v.take minLen_new ++
                List.replicate (s_bv_in.length - minLen_new) true := by
              sorry
            refine ⟨ ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩,
                     ⟨⟨ s_bv_in, mi_v.take minLen_new ⟩, ⟨ s_bd_in, mi_d.take minLen_new ⟩,
                       ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩, ?_⟩
            dsimp [reducePortMapgetIO]
            refine ⟨?_, ?_, ?_⟩
            · -- init -> mid : "vi" port update
              dsimp [Module.liftL, Module.liftR]
              have ha' : s_h_v <<: v := by rw [h3]; exact ha
              have hdvr : dvr_stable s_h_d v s_h_r 0#32 := by rw [h2, h4]; exact he
              exact ⟨⟨⟨⟨ha', hb, rfl, rfl, hdvr⟩, rfl⟩, rfl⟩, rfl⟩
            · -- mid -> final : case 2.1 chain (a)(b)(c) above
              have hvlen : i_v.length ≤ mi_v.length := (strict_prefix_is_prefix _ _ hvv).length_le
              have hminLen_mono :
                  min mi_d.length (min i_v.length mi_r.length) ≤ minLen_new := by
                rw [hminLen_new_def]; omega
              have hbv_len_le : s_bv_out.length ≤ minLen_new := by
                rw [h6, List.length_take]; omega
              have hbv_len_le_v : s_bv_out.length ≤ mi_v.length := by
                rw [h6, List.length_take]; omega
              have hbd_len_le : s_bd_out.length ≤ minLen_new := by
                rw [h5, List.length_take]; omega
              have hbd_len_le_d : s_bd_out.length ≤ mi_d.length := by
                rw [h5, List.length_take]; omega
              have hbv_take_le : s_bv_out.length ≤ (mi_v.take minLen_new).length := by
                rw [List.length_take]; omega
              have hbd_take_le : s_bd_out.length ≤ (mi_d.take minLen_new).length := by
                rw [List.length_take]; omega
              have hbv_out_pre : s_bv_out <+: mi_v.take minLen_new := by
                have h1' := take_eq_of_prefix_of_le s_bv_out s_bv_in h11 s_bv_out.length (le_refl _)
                rw [List.take_length] at h1'
                rw [h1', hv_eq, List.take_append_of_le_length hbv_take_le]
                exact List.take_prefix _ _
              have hbd_out_pre : s_bd_out <+: mi_d.take minLen_new := by
                have h1' := take_eq_of_prefix_of_le s_bd_out s_bd_in h9 s_bd_out.length (le_refl _)
                rw [List.take_length] at h1'
                rw [h1', h8, hd_eq, List.take_append_of_le_length hbd_take_le]
                exact List.take_prefix _ _
              have hDi_eq : Di_new = to_tokens s_h_d mi_v s_h_r := by rw [hDi_new_def, h2]
              have hstrict : s_t_Di <<: Di_new :=
                (strict_prefix_iff_prefix_neq _ _).mpr ⟨hDi_mono, by rw [hDi_new_def]; exact heq⟩
              have step_a : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _ _ List.mem_cons_self ?_ (existSR.done _)
                dsimp [Module.liftL, Module.liftR]
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_bd_in,s_bd_out⟩,⟨s_h_d,mi_v,s_h_r⟩,⟨s_t_Di,s_t_ro,s_t_do⟩⟩, Di_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, hDi_eq⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨⟨⟨hstrict, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              have step_b : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, mi_d.take minLen_new ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _
                  (Module.liftR' (Module.liftL' (fun (s s' : DV × DV) => s.2 <+: s'.2 ∧ s'.2 <+: s.1 ∧ s'.1 = s.1)))
                  ?_ ?_ (existSR.done _)
                · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
                · dsimp [Module.liftR', Module.liftL']
                  have hbd_in_pre : mi_d.take minLen_new <+: s_bd_in := by
                    rw [h8, hd_eq]; exact List.prefix_append _ _
                  repeat' first | exact hbd_out_pre | exact hbd_in_pre | rfl | constructor
              have step_c : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, mi_d.take minLen_new ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in, mi_v.take minLen_new ⟩, ⟨ s_bd_in, mi_d.take minLen_new ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _
                  (Module.liftL' (fun (s s' : D × D) => s.2 <+: s'.2 ∧ s'.2 <+: s.1 ∧ s'.1 = s.1))
                  ?_ ?_ (existSR.done _)
                · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
                · dsimp [Module.liftL']
                  have hbv_in_pre : mi_v.take minLen_new <+: s_bv_in := by
                    rw [hv_eq]; exact List.prefix_append _ _
                  repeat' first | exact hbv_out_pre | exact hbv_in_pre | rfl | constructor
              exact existSR_transitive _ _ _ _ step_a (existSR_transitive _ _ _ _ step_b step_c)
            · -- final state matches φ
              simp only [φ]
              refine ⟨(show dvr_stable mi_d mi_v mi_r by rw [hb]; exact he),
                h2, True.intro, h4, rfl, rfl, h7, h8, ?_, ?_, ?_, rfl, ?_, hd_eq, hv_eq⟩
              · rw [h8, hd_eq]; exact List.prefix_append _ _
              · rw [h10, hg_eq]
              · rw [hv_eq]; exact List.prefix_append _ _
              · rw [← hg_eq]; exact h13
          · -- 2.2: chain (a)(b)(c)(d)(e) above
            have hvv : i_v <<: mi_v := by rw [hb]; exact ha
            set Di_new := to_tokens mi_d mi_v s_h_r with hDi_new_def
            set minLen_new := min mi_d.length (min mi_v.length mi_r.length) with hminLen_new_def
            have hDi_mono : s_t_Di <+: Di_new := by
              rw [h12, hDi_new_def]
              exact to_tokens_mono mi_d mi_d i_v mi_v s_h_r s_h_r
                (List.prefix_refl _) (strict_prefix_is_prefix _ _ hvv) (List.prefix_refl _)
            have hvlen : i_v.length ≤ mi_v.length := (strict_prefix_is_prefix _ _ hvv).length_le
            have hminLen_mono :
                min mi_d.length (min i_v.length mi_r.length) ≤ minLen_new := by
              rw [hminLen_new_def]; omega
            -- easy: Condition1 facts are plain take-monotonicity, independent of hcap
            have hbd_out_pre2 : s_bd_out <+: mi_d.take minLen_new := by
              rw [h5]; exact List.take_prefix_take_left hminLen_mono
            have hbv_out_pre2 : s_bv_out <+: mi_v.take minLen_new := by
              rw [h6]
              obtain ⟨c, hc⟩ := strict_prefix_is_prefix _ _ hvv
              rw [← hc, List.take_append]
              exact (List.take_prefix_take_left hminLen_mono).trans (List.prefix_append _ _)
            -- hard math: growth of the stalled token under Di_new, bundled into one lemma
            have hgrow : ∃ s_t_do_new s_bv_in_new,
                s_t_do <<: s_t_do_new ∧
                s_bv_in <<: s_bv_in_new ∧
                token_data (token_to_stalled_token Di_new s_t_ro) s_t_do_new ∧
                s_bv_in_new = token_valid (token_to_stalled_token Di_new s_t_ro) ∧
                s_t_do_new = mi_d.take minLen_new ++ List.replicate (s_t_do_new.length - minLen_new)
                  ((mi_d.take minLen_new).getLastD default) ∧
                s_bv_in_new = mi_v.take minLen_new ++
                  List.replicate (s_bv_in_new.length - minLen_new) true := by
              sorry
            obtain ⟨s_t_do_new, s_bv_in_new, hgrow1, hgrow3, hgrow2, hgrow4, hd_eq2, hv_eq2⟩ := hgrow
            have hgrow_bd_pre : mi_d.take minLen_new <+: s_t_do_new := by
              rw [hd_eq2]; exact List.prefix_append _ _
            have hgrow_bv_pre : mi_v.take minLen_new <+: s_bv_in_new := by
              rw [hv_eq2]; exact List.prefix_append _ _
            refine ⟨ ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩,
                     ⟨⟨ s_bv_in_new, mi_v.take minLen_new ⟩, ⟨ s_t_do_new, mi_d.take minLen_new ⟩,
                       ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩, ?_⟩
            dsimp [reducePortMapgetIO]
            refine ⟨?_, ?_, ?_⟩
            · -- init -> mid : "vi" port update
              dsimp [Module.liftL, Module.liftR]
              have ha' : s_h_v <<: v := by rw [h3]; exact ha
              have hdvr : dvr_stable s_h_d v s_h_r 0#32 := by rw [h2, h4]; exact he
              exact ⟨⟨⟨⟨ha', hb, rfl, rfl, hdvr⟩, rfl⟩, rfl⟩, rfl⟩
            · -- mid -> final : 5-step chain (a)(b)(c)(d)(e) above
              have hDi_eq : Di_new = to_tokens s_h_d mi_v s_h_r := by rw [hDi_new_def, h2]
              have hstrict : s_t_Di <<: Di_new :=
                (strict_prefix_iff_prefix_neq _ _).mpr ⟨hDi_mono, by rw [hDi_new_def]; exact heq⟩
              have hbd_grow : s_bd_in <<: s_t_do_new := by rw [h8]; exact hgrow1
              have step_a : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _ _ List.mem_cons_self ?_ (existSR.done _)
                dsimp [Module.liftL, Module.liftR]
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_bd_in,s_bd_out⟩,⟨s_h_d,mi_v,s_h_r⟩,⟨s_t_Di,s_t_ro,s_t_do⟩⟩, Di_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, hDi_eq⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨⟨⟨hstrict, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              have step_b : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self) ?_ (existSR.done _)
                dsimp [Module.liftL, Module.liftR]
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_bd_in,s_bd_out⟩,⟨s_h_d,mi_v,s_h_r⟩,⟨Di_new,s_t_ro,s_t_do_new⟩⟩, s_t_do_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, rfl, hgrow1, hgrow2, rfl⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨⟨hbd_grow, rfl, rfl⟩, rfl⟩, rfl⟩
              have step_c : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in_new, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_ (existSR.done _)
                dsimp [Module.liftL, Module.liftR]
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_t_do_new,s_bd_out⟩,⟨s_h_d,mi_v,s_h_r⟩,⟨Di_new,s_t_ro,s_t_do_new⟩⟩, s_bv_in_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, hgrow4⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨hgrow3, rfl, rfl⟩, rfl⟩
              have step_d : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in_new, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in_new, s_bv_out ⟩, ⟨ s_t_do_new, mi_d.take minLen_new ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _
                  (Module.liftR' (Module.liftL' (fun (s s' : DV × DV) => s.2 <+: s'.2 ∧ s'.2 <+: s.1 ∧ s'.1 = s.1)))
                  ?_ ?_ (existSR.done _)
                · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
                · dsimp [Module.liftR', Module.liftL']
                  repeat' first | exact hbd_out_pre2 | exact hgrow_bd_pre | rfl | constructor
              have step_e : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in_new, s_bv_out ⟩, ⟨ s_t_do_new, mi_d.take minLen_new ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in_new, mi_v.take minLen_new ⟩, ⟨ s_t_do_new, mi_d.take minLen_new ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _
                  (Module.liftL' (fun (s s' : D × D) => s.2 <+: s'.2 ∧ s'.2 <+: s.1 ∧ s'.1 = s.1))
                  ?_ ?_ (existSR.done _)
                · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
                · dsimp [Module.liftL']
                  repeat' first | exact hbv_out_pre2 | exact hgrow_bv_pre | rfl | constructor
              exact existSR_transitive _ _ _ _ step_a
                (existSR_transitive _ _ _ _ step_b
                  (existSR_transitive _ _ _ _ step_c
                    (existSR_transitive _ _ _ _ step_d step_e)))
            · -- final state matches φ
              simp only [φ]
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hb]; exact he
              · exact h2
              · first | rfl | trivial
              · exact h4
              · rfl
              · rfl
              · exact h7
              · first | rfl | trivial
              · exact hgrow_bd_pre
              · exact hgrow4
              · exact hgrow_bv_pre
              · first | rfl | trivial
              · exact hgrow2
              · exact hd_eq2
              · exact hv_eq2
      · -- ro input: growing r always needs h2t's "ri" internal step (to resync s_h_r),
        -- then 3 levels depending on how far the growth propagates:
        --   0. to_tokens(d,v,r) unchanged AND the stalled token (token_to_stalled_token Di r)
        --      unchanged -> nothing else moves (port update + ri-sync only)
        --   1. to_tokens unchanged but the stalled token changes (more data releases from
        --      the stall since ready grew) -> + do/vo -> buffer.in connect steps;
        --      buffer OUTPUTS stay the same (minLen unaffected)
        --   2. to_tokens(d,v,r) changes too (r became the new bottleneck) -> + Do/Di connect
        --      + do/vo -> buffer.in connect + buffer internal release (outputs change too)
        rw [PortMap.rw_rule_execution (by dsimp [reducePortMapgetIO])] at hi
        dsimp [reducePortMapgetIO] at v hi
        obtain ⟨ha, hb, hc, hd, he⟩ := hi
        subst hc; subst hd
        have hrr : i_r <<: mi_r := by rw [hb]; exact ha
        have hrr' : s_h_r <+: mi_r := by rw [h4]; exact strict_prefix_is_prefix _ _ hrr
        have hsync : dvr_stable mi_d mi_v mi_r := by rw [hb]; exact he
        have hro_grow : s_t_ro <<: v := by rw [h7, h4]; exact ha
        have hprec0 : dvr_stable s_t_do (token_valid (token_to_stalled_token s_t_Di v)) v := by
          sorry -- hard: dvr_stable preservation of t2h's do/valid/ready triple under ready growth
        by_cases heq : s_t_Di = to_tokens mi_d mi_v mi_r
        · -- heq true: to_tokens unaffected by r's growth
          have hlen_old : s_t_Di.length = min mi_d.length (min mi_v.length i_r.length) := by
            rw [h12, to_tokens_length, h4]
          have hlen_new : s_t_Di.length = min mi_d.length (min mi_v.length mi_r.length) := by
            rw [heq, to_tokens_length]
          have hminEq : min mi_d.length (min mi_v.length i_r.length)
              = min mi_d.length (min mi_v.length mi_r.length) := hlen_old.symm.trans hlen_new
          by_cases hstall : token_to_stalled_token s_t_Di s_t_ro = token_to_stalled_token s_t_Di mi_r
          · -- level 0: nothing beyond the port-update + ri-sync moves
            refine ⟨ ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , s_h_v , s_h_r ⟩, ⟨ s_t_Di, mi_r, s_t_do ⟩⟩,
                     ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ s_t_Di, mi_r, s_t_do ⟩⟩, ?_⟩
            dsimp [reducePortMapgetIO]
            refine ⟨?_, ?_, ?_⟩
            · -- init -> mid : "ro" port update (external ro -> t2h.ro)
              dsimp [Module.liftL, Module.liftR]
              exact ⟨⟨⟨⟨hro_grow, hb, rfl, rfl, hprec0⟩, rfl⟩, rfl⟩, rfl⟩
            · -- mid -> final : h2t "ri" internal sync step
              refine existSR.step _ _ _
                (Module.liftR' (Module.liftR' (Module.liftL'
                  (fun (s s' : DV × D × D) => s.2.2 <+: s'.2.2 ∧ dvr_stable s'.1 s'.2.1 s'.2.2 ∧
                    s'.1 = s.1 ∧ s'.2.1 = s.2.1))))
                ?_ ?_ (existSR.done _)
              · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
              · dsimp [Module.liftR', Module.liftL']
                exact ⟨⟨⟨⟨hrr', hsync, h2.symm, h3.symm⟩, rfl⟩, rfl⟩, rfl⟩
            · -- final state matches φ
              simp only [φ]
              rw [hminEq] at h5 h6 h14 h15
              refine ⟨hsync, trivial, trivial, trivial, h5, h6, trivial, h8, h9, ?_, h11, heq, ?_, h14, h15⟩
              · rw [← hstall]; exact h10
              · rw [← hstall]; exact h13
          · -- level 1: stalled token changes (more release), Di unchanged -- the do/vo ->
            -- buffer.in connect-step mechanics (step_b/step_c) remain unresolved, same as
            -- the "vi" case's 2.2; bundle the hard growth math into one lemma (hgrow_r),
            -- same shape as hgrow there
            have hgrow_r : ∃ s_t_do_new s_bv_in_new,
                s_t_do <<: s_t_do_new ∧
                s_bv_in <<: s_bv_in_new ∧
                token_data (token_to_stalled_token s_t_Di mi_r) s_t_do_new ∧
                s_bv_in_new = token_valid (token_to_stalled_token s_t_Di mi_r) ∧
                s_t_do_new = mi_d.take (min mi_d.length (min mi_v.length mi_r.length)) ++
                  List.replicate (s_t_do_new.length - min mi_d.length (min mi_v.length mi_r.length))
                    ((mi_d.take (min mi_d.length (min mi_v.length mi_r.length))).getLastD default) ∧
                s_bv_in_new = mi_v.take (min mi_d.length (min mi_v.length mi_r.length)) ++
                  List.replicate (s_bv_in_new.length - min mi_d.length (min mi_v.length mi_r.length))
                    true := by
              sorry
            obtain ⟨s_t_do_new, s_bv_in_new, hr_grow1, hr_grow3, hr_grow2, hr_grow4, hd_eq_r, hv_eq_r⟩ :=
              hgrow_r
            have hbd_grow : s_bd_in <<: s_t_do_new := by rw [h8]; exact hr_grow1
            have hbd_pre_r : s_bd_out <+: s_t_do_new := by
              have h9' := h9; rw [h8] at h9'
              exact h9'.trans (strict_prefix_is_prefix _ _ hr_grow1)
            have hbv_pre_r : s_bv_out <+: s_bv_in_new :=
              h11.trans (strict_prefix_is_prefix _ _ hr_grow3)
            refine ⟨ ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , s_h_v , s_h_r ⟩, ⟨ s_t_Di, mi_r, s_t_do ⟩⟩,
                     ⟨⟨ s_bv_in_new, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ s_t_Di, mi_r, s_t_do_new ⟩⟩, ?_⟩
            dsimp [reducePortMapgetIO]
            refine ⟨?_, ?_, ?_⟩
            · -- init -> mid : "ro" port update (external ro -> t2h.ro)
              dsimp [Module.liftL, Module.liftR]
              exact ⟨⟨⟨⟨hro_grow, hb, rfl, rfl, hprec0⟩, rfl⟩, rfl⟩, rfl⟩
            · -- mid -> final : h2t "ri" internal sync, then the do/vo -> buffer.in connects
              have step_ri : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , s_h_v , s_h_r ⟩, ⟨ s_t_Di, mi_r, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ s_t_Di, mi_r, s_t_do ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _
                  (Module.liftR' (Module.liftR' (Module.liftL'
                    (fun (s s' : DV × D × D) => s.2.2 <+: s'.2.2 ∧ dvr_stable s'.1 s'.2.1 s'.2.2 ∧
                      s'.1 = s.1 ∧ s'.2.1 = s.2.1))))
                  ?_ ?_ (existSR.done _)
                · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
                · dsimp [Module.liftR', Module.liftL']
                  exact ⟨⟨⟨⟨hrr', hsync, h2.symm, h3.symm⟩, rfl⟩, rfl⟩, rfl⟩
              have step_b : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ s_t_Di, mi_r, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ s_t_Di, mi_r, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self) ?_ (existSR.done _)
                dsimp [Module.liftL, Module.liftR]
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_bd_in,s_bd_out⟩,⟨mi_d,mi_v,mi_r⟩,⟨s_t_Di,mi_r,s_t_do_new⟩⟩, s_t_do_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, rfl, hr_grow1, hr_grow2, rfl⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨⟨hbd_grow, rfl, rfl⟩, rfl⟩, rfl⟩
              have step_c : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ s_t_Di, mi_r, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in_new, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ s_t_Di, mi_r, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_ (existSR.done _)
                dsimp [Module.liftL, Module.liftR]
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_t_do_new,s_bd_out⟩,⟨mi_d,mi_v,mi_r⟩,⟨s_t_Di,mi_r,s_t_do_new⟩⟩, s_bv_in_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, hr_grow4⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨hr_grow3, rfl, rfl⟩, rfl⟩
              exact existSR_transitive _ _ _ _ step_ri (existSR_transitive _ _ _ _ step_b step_c)
            · -- final state matches φ
              simp only [φ]
              rw [hminEq] at h5 h6
              refine ⟨hsync, trivial, trivial, trivial, h5, h6, trivial, trivial, hbd_pre_r, hr_grow4,
                hbv_pre_r, heq, hr_grow2, hd_eq_r, hv_eq_r⟩
        · -- level 2: to_tokens(d,v,r) changes too (r became the new bottleneck) -- full 6-step
          -- chain: h2t ri-sync, then the "vi" case's 2.2 pattern (Do/Di connect, do/vo ->
          -- buffer.in connects, buffer internal releases), driven by the same growing-ready r
          set Di_new := to_tokens mi_d mi_v mi_r with hDi_new_def
          set minLen_new := min mi_d.length (min mi_v.length mi_r.length) with hminLen_new_def
          have hDi_mono : s_t_Di <+: Di_new := by
            rw [h12, h4, hDi_new_def]
            exact to_tokens_mono mi_d mi_d mi_v mi_v i_r mi_r
              (List.prefix_refl _) (List.prefix_refl _) (strict_prefix_is_prefix _ _ hrr)
          have hrlen : i_r.length ≤ mi_r.length := (strict_prefix_is_prefix _ _ hrr).length_le
          have hminLen_mono :
              min mi_d.length (min mi_v.length i_r.length) ≤ minLen_new := by
            rw [hminLen_new_def]; omega
          -- easy: Condition1 facts, d/v unchanged here so this is plain same-list monotonicity
          have hbd_out_pre2 : s_bd_out <+: mi_d.take minLen_new := by
            rw [h5]; exact List.take_prefix_take_left hminLen_mono
          have hbv_out_pre2 : s_bv_out <+: mi_v.take minLen_new := by
            rw [h6]; exact List.take_prefix_take_left hminLen_mono
          -- hard math: growth of the stalled token under Di_new/mi_r, bundled into one lemma
          have hgrow : ∃ s_t_do_new s_bv_in_new,
              s_t_do <<: s_t_do_new ∧
              s_bv_in <<: s_bv_in_new ∧
              token_data (token_to_stalled_token Di_new mi_r) s_t_do_new ∧
              s_bv_in_new = token_valid (token_to_stalled_token Di_new mi_r) ∧
              s_t_do_new = mi_d.take minLen_new ++ List.replicate (s_t_do_new.length - minLen_new)
                ((mi_d.take minLen_new).getLastD default) ∧
              s_bv_in_new = mi_v.take minLen_new ++
                List.replicate (s_bv_in_new.length - minLen_new) true := by
            sorry
          obtain ⟨s_t_do_new, s_bv_in_new, hgrow1, hgrow3, hgrow2, hgrow4, hd_eq2, hv_eq2⟩ := hgrow
          have hgrow_bd_pre : mi_d.take minLen_new <+: s_t_do_new := by
            rw [hd_eq2]; exact List.prefix_append _ _
          have hgrow_bv_pre : mi_v.take minLen_new <+: s_bv_in_new := by
            rw [hv_eq2]; exact List.prefix_append _ _
          refine ⟨ ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , s_h_v , s_h_r ⟩, ⟨ s_t_Di, mi_r, s_t_do ⟩⟩,
                   ⟨⟨ s_bv_in_new, mi_v.take minLen_new ⟩, ⟨ s_t_do_new, mi_d.take minLen_new ⟩,
                     ⟨ mi_d , mi_v , mi_r ⟩, ⟨ Di_new, mi_r, s_t_do_new ⟩⟩, ?_⟩
          dsimp [reducePortMapgetIO]
          refine ⟨?_, ?_, ?_⟩
          · -- init -> mid : "ro" port update (external ro -> t2h.ro)
            dsimp [Module.liftL, Module.liftR]
            exact ⟨⟨⟨⟨hro_grow, hb, rfl, rfl, hprec0⟩, rfl⟩, rfl⟩, rfl⟩
          · -- mid -> final : ri-sync, then the 5-step (a)(b)(c)(d)(e) chain
            have step_ri : existSR h2t_t2h_buf_m.internals
                (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , s_h_v , s_h_r ⟩, ⟨ s_t_Di, mi_r, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ s_t_Di, mi_r, s_t_do ⟩⟩ : h2t_t2h_buf_m_t) := by
              refine existSR.step _ _ _
                (Module.liftR' (Module.liftR' (Module.liftL'
                  (fun (s s' : DV × D × D) => s.2.2 <+: s'.2.2 ∧ dvr_stable s'.1 s'.2.1 s'.2.2 ∧
                    s'.1 = s.1 ∧ s'.2.1 = s.2.1))))
                ?_ ?_ (existSR.done _)
              · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
              · dsimp [Module.liftR', Module.liftL']
                exact ⟨⟨⟨⟨hrr', hsync, h2.symm, h3.symm⟩, rfl⟩, rfl⟩, rfl⟩
            have hstrict : s_t_Di <<: Di_new :=
              (strict_prefix_iff_prefix_neq _ _).mpr ⟨hDi_mono, by rw [hDi_new_def]; exact heq⟩
            have hbd_grow : s_bd_in <<: s_t_do_new := by rw [h8]; exact hgrow1
            have step_a : existSR h2t_t2h_buf_m.internals
                (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ s_t_Di, mi_r, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ Di_new, mi_r, s_t_do ⟩⟩ : h2t_t2h_buf_m_t) := by
              refine existSR.step _ _ _ _ List.mem_cons_self ?_ (existSR.done _)
              dsimp [Module.liftL, Module.liftR]
              refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_bd_in,s_bd_out⟩,⟨mi_d,mi_v,mi_r⟩,⟨s_t_Di,mi_r,s_t_do⟩⟩, Di_new, ?_, ?_⟩
              · exact ⟨⟨⟨⟨rfl, hDi_new_def⟩, rfl⟩, rfl⟩, rfl⟩
              · exact ⟨⟨⟨⟨hstrict, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
            have step_b : existSR h2t_t2h_buf_m.internals
                (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ Di_new, mi_r, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ Di_new, mi_r, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t) := by
              refine existSR.step _ _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self) ?_ (existSR.done _)
              dsimp [Module.liftL, Module.liftR]
              refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_bd_in,s_bd_out⟩,⟨mi_d,mi_v,mi_r⟩,⟨Di_new,mi_r,s_t_do_new⟩⟩, s_t_do_new, ?_, ?_⟩
              · exact ⟨⟨⟨⟨rfl, rfl, hgrow1, hgrow2, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              · exact ⟨⟨⟨hbd_grow, rfl, rfl⟩, rfl⟩, rfl⟩
            have step_c : existSR h2t_t2h_buf_m.internals
                (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ Di_new, mi_r, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t)
                (⟨⟨ s_bv_in_new, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ Di_new, mi_r, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t) := by
              refine existSR.step _ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_ (existSR.done _)
              dsimp [Module.liftL, Module.liftR]
              refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_t_do_new,s_bd_out⟩,⟨mi_d,mi_v,mi_r⟩,⟨Di_new,mi_r,s_t_do_new⟩⟩, s_bv_in_new, ?_, ?_⟩
              · exact ⟨⟨⟨⟨rfl, hgrow4⟩, rfl⟩, rfl⟩, rfl⟩
              · exact ⟨⟨hgrow3, rfl, rfl⟩, rfl⟩
            have step_d : existSR h2t_t2h_buf_m.internals
                (⟨⟨ s_bv_in_new, s_bv_out ⟩, ⟨ s_t_do_new, s_bd_out ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ Di_new, mi_r, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t)
                (⟨⟨ s_bv_in_new, s_bv_out ⟩, ⟨ s_t_do_new, mi_d.take minLen_new ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ Di_new, mi_r, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t) := by
              refine existSR.step _ _ _
                (Module.liftR' (Module.liftL' (fun (s s' : DV × DV) => s.2 <+: s'.2 ∧ s'.2 <+: s.1 ∧ s'.1 = s.1)))
                ?_ ?_ (existSR.done _)
              · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
              · dsimp [Module.liftR', Module.liftL']
                repeat' first | exact hbd_out_pre2 | exact hgrow_bd_pre | rfl | constructor
            have step_e : existSR h2t_t2h_buf_m.internals
                (⟨⟨ s_bv_in_new, s_bv_out ⟩, ⟨ s_t_do_new, mi_d.take minLen_new ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ Di_new, mi_r, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t)
                (⟨⟨ s_bv_in_new, mi_v.take minLen_new ⟩, ⟨ s_t_do_new, mi_d.take minLen_new ⟩, ⟨ mi_d , mi_v , mi_r ⟩, ⟨ Di_new, mi_r, s_t_do_new ⟩⟩ : h2t_t2h_buf_m_t) := by
              refine existSR.step _ _ _
                (Module.liftL' (fun (s s' : D × D) => s.2 <+: s'.2 ∧ s'.2 <+: s.1 ∧ s'.1 = s.1))
                ?_ ?_ (existSR.done _)
              · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
              · dsimp [Module.liftL']
                repeat' first | exact hbv_out_pre2 | exact hgrow_bv_pre | rfl | constructor
            exact existSR_transitive _ _ _ _ step_ri
              (existSR_transitive _ _ _ _ step_a
                (existSR_transitive _ _ _ _ step_b
                  (existSR_transitive _ _ _ _ step_c
                    (existSR_transitive _ _ _ _ step_d step_e))))
          · -- final state matches φ
            simp only [φ]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · exact hsync
            · first | rfl | trivial
            · first | rfl | trivial
            · first | rfl | trivial
            · rfl
            · rfl
            · first | rfl | trivial
            · first | rfl | trivial
            · exact hgrow_bd_pre
            · exact hgrow4
            · exact hgrow_bv_pre
            · first | rfl | trivial
            · exact hgrow2
            · exact hd_eq2
            · exact hv_eq2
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
        refine ⟨ ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩,
                 ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩, ?_⟩
        refine ⟨existSR.done _, ?_, ?_⟩
        · dsimp [reducePortMapgetIO, Module.liftL, Module.liftR]
          rw [hv, h5]
          and_intros <;> rfl
        · simp only [φ]
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
      · -- vo output
        rw [PortMap.rw_rule_execution (by dsimp [reducePortMapgetIO])] at hi
        dsimp [reducePortMapgetIO] at v hi
        obtain ⟨ hmid, hv ⟩ := hi
        subst hmid
        refine ⟨ ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩,
                 ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩, ?_⟩
        refine ⟨existSR.done _, ?_, ?_⟩
        · dsimp [reducePortMapgetIO, Module.liftL, Module.liftR]
          rw [hv, h6]
          and_intros <;> rfl
        · simp only [φ]
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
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

end Graphiti.LICircuits.Wire
