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

-- `vr_stable v r` only ever inspects `r` up to `v`'s own length (the recursion stops as soon
-- as either list runs out), so extending `r` further (while `r` stays long enough for `v`)
-- can't break it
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

-- ===========================================================================
-- the generalized round-trip theorem `vr_stable_round_trip_aux`, ported verbatim from
-- `LICircuits_scratch.lean` (dropping the `v.length = r.length` hypothesis needed by the
-- original `main_dichotomy_aux`-style reconstruction, since `v`/`r` grow independently here)
-- ===========================================================================

-- same recursion as `token_to_stalled_token`, but additionally returns the final skip-credit
-- `c` and whether the recursion ended because `data` ran out (`true`) or `ready` ran out (`false`)
def token_to_stalled_token' (data : Tok) (ready : D) (c : Nat := 0) : Tok × Nat × Bool :=
  match data, ready with
  | [], _ => ([], c, true)
  | _, [] => ([], c, false)
  | x :: xs, r :: rs =>
    if (x.isNone && c ≠ 0) then token_to_stalled_token' xs (r :: rs) (c - 1)
    else
      let (rest, c', done) :=
        if r || x.isNone then token_to_stalled_token' xs rs c
        else token_to_stalled_token' (x :: xs) rs (c + 1)
      (x :: rest, c', done)

theorem token_to_stalled_token'_fst (data : Tok) (ready : D) (c : Nat) :
    (token_to_stalled_token' data ready c).1 = token_to_stalled_token data ready c := by
  induction data, ready, c using token_to_stalled_token.induct
  · simp [token_to_stalled_token, token_to_stalled_token']
  · rename_i data c hne
    cases data with
    | nil => exact absurd rfl hne
    | cons x xs => simp [token_to_stalled_token, token_to_stalled_token']
  · rename_i c x xs r rs hcond ih
    simp only [token_to_stalled_token, token_to_stalled_token', if_pos hcond]
    exact ih
  · rename_i c x xs r rs hcond ih1 ih2
    simp only [token_to_stalled_token, token_to_stalled_token', if_neg hcond]
    by_cases hr : r || x.isNone
    · simp only [if_pos hr]
      rw [← ih1]
    · simp only [if_neg hr]
      rw [← ih2]

-- while stalling on a non-`none` head, each of `n` leading `false`s in `ready` outputs one more
-- copy of `x` and banks one more unit of credit into `c`
theorem stall_phase (n : Nat) (x : Option (BitVec 32)) (xs : Tok) (r' : D) (c : Nat)
    (hx : x ≠ none) :
    token_to_stalled_token' (x :: xs) (List.replicate n false ++ r') c
    = (List.replicate n x ++ (token_to_stalled_token' (x :: xs) r' (c + n)).1,
       (token_to_stalled_token' (x :: xs) r' (c + n)).2) := by
  have hxnone : x.isNone = false := by cases x with | none => exact absurd rfl hx | some _ => rfl
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    conv_lhs => unfold token_to_stalled_token'
    simp only [hxnone, Bool.and_false, Bool.false_and, Bool.false_or, if_false,
      Bool.false_eq_true]
    rw [ih]
    have heq : c + 1 + n = c + (n + 1) := by omega
    rw [heq, List.replicate_succ, List.cons_append]

-- while skipping `n` leading `none`s with enough credit, `ready` is untouched and `c` drains by `n`
theorem skip_phase (n c : Nat) (hc : n ≤ c) (rest : Tok) (ready : D) (hready : ready ≠ []) :
    token_to_stalled_token' (List.replicate n none ++ rest) ready c
    = token_to_stalled_token' rest ready (c - n) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    cases ready with
    | nil => exact absurd rfl hready
    | cons r rs =>
      have hc' : c ≠ 0 := by omega
      have step : token_to_stalled_token' (List.replicate (n+1) none ++ rest) (r :: rs) c
          = token_to_stalled_token' (List.replicate n none ++ rest) (r :: rs) (c - 1) := by
        rw [List.replicate_succ, List.cons_append]
        conv_lhs => unfold token_to_stalled_token'
        simp [hc']
      rw [step, ih (c - 1) (by omega)]
      congr 1
      omega

theorem advance_step (x : BitVec 32) (xs : Tok) (rs : D) (c : Nat) :
    token_to_stalled_token' (some x :: xs) (true :: rs) c
    = (some x :: (token_to_stalled_token' xs rs c).1, (token_to_stalled_token' xs rs c).2) := by
  conv_lhs => unfold token_to_stalled_token'
  simp

-- processing one complete "hold": `x` held for `n` extra cycles (ready false, false, ..., true)
-- followed by `n` trailing `none`s, exactly consumes those `n+1` ready bits, nets `c` back to
-- its starting value, and outputs `n+1` copies of `x`, then continues cleanly on `rest`/`r'`
theorem segment_phase (n : Nat) (x : BitVec 32) (rest : Tok) (r' : D) (c : Nat)
    (hr' : r' ≠ []) :
    token_to_stalled_token' (some x :: (List.replicate n none ++ rest))
        (List.replicate n false ++ [true] ++ r') c
    = (List.replicate (n + 1) (some x) ++ (token_to_stalled_token' rest r' c).1,
       (token_to_stalled_token' rest r' c).2) := by
  rw [show List.replicate n false ++ [true] ++ r' = List.replicate n false ++ (true :: r') by
    simp]
  rw [stall_phase n (some x) (List.replicate n none ++ rest) (true :: r') c (by simp)]
  rw [advance_step x (List.replicate n none ++ rest) r' (c + n)]
  have hskip := skip_phase n (c + n) (by omega) rest r' hr'
  rw [show c + n - n = c from by omega] at hskip
  rw [hskip]
  simp only [List.replicate_succ' ]
  simp [List.append_assoc]

-- counts how many leading `(true,false)` pairs `v,r` share before either list runs out
-- or the pair stops matching `(true,false)` (i.e. the length of a maximal "hold run")
def hold_run : D → D → Nat
  | v0 :: vs, r0 :: rs => if v0 = true ∧ r0 = false then (hold_run vs rs) + 1 else 0
  | _, _ => 0

theorem hold_run_le_left (v r : D) : hold_run v r ≤ v.length := by
  induction v, r using hold_run.induct with
  | case1 v0 vs r0 rs h ih => simp only [hold_run, if_pos h]; simp; omega
  | case2 v0 vs r0 rs h => simp only [hold_run, if_neg h]; simp
  | case3 => simp [hold_run]

theorem hold_run_le_right (v r : D) : hold_run v r ≤ r.length := by
  induction v, r using hold_run.induct with
  | case1 v0 vs r0 rs h ih => simp only [hold_run, if_pos h]; simp; omega
  | case2 v0 vs r0 rs h => simp only [hold_run, if_neg h]; simp
  | case3 => simp [hold_run]

-- the defining property of `hold_run`: under a hold (`vr_stable v r true false`),
-- either `r` is entirely consumed as `false`s (length exactly `n`), or at position `n`
-- both lists have a further element and it is `(true,true)` (the hold cleanly resolves)
theorem hold_run_spec (v r : D) (hv : v ≠ []) (hr : r ≠ [])
    (hstable : vr_stable v r true false) :
    let n := hold_run v r
    (v.length ≤ n) ∨
    (v.length > n ∧ r = List.replicate n false) ∨
    (∃ v' r', v = List.replicate n true ++ true :: v' ∧
              r = List.replicate n false ++ true :: r') := by
  induction v, r using hold_run.induct with
  | case1 v0 vs r0 rs h ih =>
    simp only [vr_stable] at hstable
    obtain ⟨hv0, hr0, hrest⟩ := hstable
    have hv0' : v0 = true := hv0 trivial
    subst hv0'
    have hr0' : r0 = false := by
      rcases h with ⟨_, hr0f⟩; exact hr0f
    subst hr0'
    have hn : hold_run (true :: vs) (false :: rs) = hold_run vs rs + 1 := by
      simp [hold_run, h]
    rw [hn]
    have heq : (false == true) = false := by decide
    rw [heq] at hrest
    simp only [if_neg (by decide : ¬ (false = true ∧ true = false))] at hrest
    by_cases hvs : vs = []
    · subst hvs
      have h0 : hold_run ([] : D) rs = 0 := Nat.le_zero.mp (hold_run_le_left [] rs)
      rw [h0]
      left; simp
    · by_cases hrs : rs = []
      · subst hrs
        have h0 : hold_run vs ([] : D) = 0 := Nat.le_zero.mp (hold_run_le_right vs [])
        rw [h0]
        right; left
        have hvsl : vs.length > 0 := by
          cases vs with
          | nil => exact absurd rfl hvs
          | cons _ _ => simp
        refine ⟨?_, by simp⟩
        simp only [List.length_cons]
        omega
      · obtain hA | ⟨hB1, hB2⟩ | ⟨v', r', hveq, hreq⟩ := ih hvs hrs hrest
        · left; simp; omega
        · right; left
          refine ⟨by simp; omega, ?_⟩
          rw [List.replicate_succ]
          exact congrArg (false :: ·) hB2
        · right; right
          refine ⟨v', r', ?_, ?_⟩
          · rw [List.replicate_succ, List.cons_append]
            exact congrArg (true :: ·) hveq
          · rw [List.replicate_succ, List.cons_append]
            exact congrArg (false :: ·) hreq
  | case2 v0 vs r0 rs h =>
    simp only [hold_run, if_neg h]
    simp only [vr_stable] at hstable
    obtain ⟨hv0, hr0, hrest⟩ := hstable
    have hv0' : v0 = true := hv0 trivial
    subst hv0'
    by_cases hr0' : r0 = true
    · subst hr0'
      right; right
      exact ⟨vs, rs, by simp, by simp⟩
    · exfalso; apply h; exact ⟨rfl, by cases r0 <;> simp_all⟩
  | case3 v r =>
    exfalso
    rcases v with _ | ⟨v0, vs⟩
    · exact hv rfl
    · rcases r with _ | ⟨r0, rs⟩
      · exact hr rfl
      · rename_i hx
        exact hx v0 vs r0 rs rfl rfl

-- a carry of `(true, false)` is the only one that forces every subsequent token to `none`;
-- any other carry value behaves exactly like the "fresh" carry `(false, false)`
theorem to_tokens_carry_irrelevant (d : DV) (v r : D) (v0 r0 : Bool)
    (h : ¬ (v0 = true ∧ r0 = false)) :
    to_tokens d v r v0 r0 = to_tokens d v r false false := by
  cases d with
  | nil => simp [to_tokens]
  | cons dh dt =>
    cases v with
    | nil => simp [to_tokens]
    | cons vh vt =>
      cases r with
      | nil => simp [to_tokens]
      | cons rh rt =>
        simp only [to_tokens]
        congr 2
        cases v0 <;> cases r0 <;> simp_all

-- while a hold persists (`n` leading `(true,false)` pairs in `v,r`), `to_tokens` just stutters
-- `n` `none`s and the carry stays `(true,false)` throughout
theorem to_tokens_stall (n : Nat) (d : DV) (v' r' : D) (hd : n ≤ d.length) :
    to_tokens d (List.replicate n true ++ v') (List.replicate n false ++ r') true false
    = List.replicate n none ++ to_tokens (d.drop n) v' r' true false := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    cases d with
    | nil => simp at hd
    | cons dh dt =>
      rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
      show (if (¬ true ∨ (true ∧ ¬ false)) then none else some dh) ::
          to_tokens dt (List.replicate n true ++ v') (List.replicate n false ++ r') true false
        = none :: (List.replicate n none ++ to_tokens (dt.drop n) v' r' true false)
      rw [if_pos (show (¬ true ∨ (true ∧ ¬ false)) by decide)]
      congr 1
      exact ih dt (by simpa using hd)

-- once a hold (`vr_stable v r true false`) cleanly resolves (the `(true,true)` pair at
-- `hold_run v r`), `vr_stable` continues completely fresh on what follows
theorem vr_stable_hold_resolve (n : Nat) (v' r' : D)
    (hstable : vr_stable (List.replicate n true ++ true :: v') (List.replicate n false ++ true :: r') true false) :
    vr_stable v' r' false false := by
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append] at hstable
    simp only [vr_stable] at hstable
    obtain ⟨_, _, hrest⟩ := hstable
    simpa using hrest
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append] at hstable
    simp only [vr_stable] at hstable
    obtain ⟨_, _, hrest⟩ := hstable
    have heq : (false == true) = false := by decide
    rw [heq] at hrest
    simp only [if_neg (by decide : ¬ (false = true ∧ true = false))] at hrest
    exact ih hrest

-- the full "hold assembly" for `to_tokens`: a run of `n` extra `(true,false)` pairs after the
-- entry step, resolved by a `(true,true)` pair, produces `n+1` leading `none`s and then
-- continues completely fresh (carry `(false,false)`) on `v'`, `r'`
-- we have this assumption that data is stable, so `dt.drop (n + 1)` doesn't loose valid new data
theorem to_tokens_hold (n : Nat) (d0 : BitVec 32) (dt : DV) (v' r' : D)
    (hd : n + 1 ≤ dt.length) :
    to_tokens (d0 :: dt) (true :: (List.replicate n true ++ true :: v'))
        (false :: (List.replicate n false ++ true :: r')) false false
    = some d0 :: (List.replicate (n + 1) none ++ to_tokens (dt.drop (n + 1)) v' r' false false) := by
  show (if (¬ true ∨ (false ∧ ¬ false)) then (none : Option (BitVec 32)) else some d0) ::
      to_tokens dt (List.replicate n true ++ true :: v') (List.replicate n false ++ true :: r') true false
    = some d0 :: (List.replicate (n + 1) none ++ to_tokens (dt.drop (n + 1)) v' r' false false)
  rw [if_neg (show ¬ (¬ true ∨ (false ∧ ¬ false)) by decide)]
  have hinner : to_tokens dt (List.replicate n true ++ true :: v') (List.replicate n false ++ true :: r') true false
      = List.replicate (n + 1) none ++ to_tokens (dt.drop (n + 1)) v' r' false false := by
    rw [to_tokens_stall n dt (true :: v') (true :: r') (by omega)]
    have hdtlen : n < dt.length := by omega
    obtain ⟨dh, dt', hdt_eq⟩ := List.exists_cons_of_ne_nil
      (show dt.drop n ≠ [] by
        simp only [ne_eq, List.drop_eq_nil_iff]
        omega)
    have hdrop : dt.drop (n + 1) = dt' := by
      have h1 : List.drop 1 (List.drop n dt) = List.drop (n + 1) dt := by rw [List.drop_drop]
      rw [hdt_eq] at h1
      simpa using h1.symm
    rw [hdt_eq, hdrop]
    show List.replicate n none ++
        ((if (¬ true ∨ (true ∧ ¬ false)) then (none : Option (BitVec 32)) else some dh) ::
          to_tokens dt' v' r' true true)
      = List.replicate (n + 1) none ++ to_tokens dt' v' r' false false
    rw [if_pos (show (¬ true ∨ (true ∧ ¬ false)) by decide)]
    rw [to_tokens_carry_irrelevant dt' v' r' true true (by decide)]
    simp [List.replicate_succ', List.append_assoc]
  rw [hinner]

-- one-step unfolding of plain `token_to_stalled_token` (credit `c = 0`) for the two
-- "non-hold" shapes it can face: a ready advance on a present token, or any step on `none`
theorem advance_step_tv (x : Option (BitVec 32)) (xs : Tok) (rs : D) (hx : x ≠ none) :
    token_to_stalled_token (x :: xs) (true :: rs) = x :: token_to_stalled_token xs rs := by
  have hxnone : x.isNone = false := by cases x with | none => exact absurd rfl hx | some _ => rfl
  conv_lhs => unfold token_to_stalled_token
  simp [hxnone]

theorem none_step_tv (xs : Tok) (r0 : Bool) (rs : D) :
    token_to_stalled_token (none :: xs) (r0 :: rs) = none :: token_to_stalled_token xs rs := by
  conv_lhs => unfold token_to_stalled_token
  simp

-- the "trivial advance" lemma: for any non-hold head (`¬(v0 = true ∧ r0 = false)`), one step of
-- `to_tokens`+`token_to_stalled_token` emits exactly `v0`'s validity and continues completely
-- fresh (carry `(false,false)`) on the tail
theorem step_valid_eq (d0 : BitVec 32) (dt : DV) (v0 r0 : Bool) (vt rt : D)
    (hnh : ¬ (v0 = true ∧ r0 = false)) :
    token_valid (token_to_stalled_token
        (to_tokens (d0 :: dt) (v0 :: vt) (r0 :: rt) false false) (r0 :: rt))
    = v0 :: token_valid (token_to_stalled_token (to_tokens dt vt rt false false) rt) := by
  have step1 : to_tokens (d0 :: dt) (v0 :: vt) (r0 :: rt) false false
      = (if v0 then some d0 else none) :: to_tokens dt vt rt false false := by
    show (if (¬v0 ∨ (false ∧ ¬false)) then (none : Option (BitVec 32)) else some d0) ::
        to_tokens dt vt rt v0 r0
      = (if v0 then some d0 else none) :: to_tokens dt vt rt false false
    rw [to_tokens_carry_irrelevant dt vt rt v0 r0 hnh]
    congr 1
    cases v0 <;> simp
  rw [step1]
  cases v0 with
  | true =>
    have hr0 : r0 = true := by
      cases r0 with
      | true => rfl
      | false => exact absurd ⟨rfl, rfl⟩ hnh
    subst hr0
    rw [show (if true then some d0 else none) = some d0 from rfl]
    rw [advance_step_tv (some d0) (to_tokens dt vt rt false false) rt (by simp)]
    simp [token_valid]
  | false =>
    rw [show (if false then some d0 else none) = none from rfl]
    rw [none_step_tv (to_tokens dt vt rt false false) r0 rt]
    simp [token_valid]

-- the "hold exhausted" terminal case: `v` is entirely a run of `k+1` `true`s and `r` is
-- exactly `k+1` matching `false`s (case A of `hold_run_spec` under equal lengths) — the whole
-- computation collapses to `k+1` copies of the one data value, i.e. `v` exactly
theorem hold_exhausted_valid (k : Nat) (d0 : BitVec 32) (dt : DV) (hd : k ≤ dt.length) :
    token_valid (token_to_stalled_token
        (to_tokens (d0 :: dt) (List.replicate (k+1) true) (List.replicate (k+1) false) false false)
        (List.replicate (k+1) false))
    = List.replicate (k+1) true := by
  have htok : to_tokens (d0 :: dt) (List.replicate (k+1) true) (List.replicate (k+1) false) false false
      = some d0 :: List.replicate k none := by
    rw [List.replicate_succ, List.replicate_succ]
    show (if (¬ true ∨ (false ∧ ¬ false)) then (none : Option (BitVec 32)) else some d0) ::
        to_tokens dt (List.replicate k true) (List.replicate k false) true false
      = some d0 :: List.replicate k none
    rw [if_neg (show ¬(¬ true ∨ (false ∧ ¬ false)) by decide)]
    congr 1
    rw [show List.replicate k true = List.replicate k true ++ ([] : D) from (List.append_nil _).symm,
        show List.replicate k false = List.replicate k false ++ ([] : D) from (List.append_nil _).symm]
    rw [to_tokens_stall k dt [] [] hd]
    have : to_tokens (List.drop k dt) ([] : D) ([] : D) true = [] := by
      cases List.drop k dt with
      | nil => rfl
      | cons dh dt' => rfl
    rw [this]
    simp
  rw [htok]
  have hfst : token_to_stalled_token (some d0 :: List.replicate k none) (List.replicate (k+1) false)
      = (token_to_stalled_token' (some d0 :: List.replicate k none) (List.replicate (k+1) false) 0).1 :=
    (token_to_stalled_token'_fst _ _ 0).symm
  rw [hfst]
  have hstall := stall_phase (k+1) (some d0) (List.replicate k none) [] 0 (by simp)
  simp only [List.append_nil] at hstall
  rw [hstall]
  simp [token_to_stalled_token', token_valid]

-- the "hold resolves" composition: a clean hold (`n` extra `(true,false)` pairs, resolved by a
-- `(true,true)` pair) contributes exactly `n+2` leading `true`s to the output and then continues
-- fresh (`v'`, `r'`), combining `to_tokens_hold` with `segment_phase`
theorem hold_resolve_valid (n : Nat) (d0 : BitVec 32) (dt : DV) (v' r' : D)
    (hd : n + 1 ≤ dt.length) :
    token_valid (token_to_stalled_token
        (to_tokens (d0 :: dt) (true :: (List.replicate n true ++ true :: v'))
            (false :: (List.replicate n false ++ true :: r')) false false)
        (false :: (List.replicate n false ++ true :: r')))
    = List.replicate (n+2) true ++
      token_valid (token_to_stalled_token (to_tokens (dt.drop (n+1)) v' r' false false) r') := by
  rw [to_tokens_hold n d0 dt v' r' hd]
  have hready : (false :: (List.replicate n false ++ true :: r') : D)
      = List.replicate (n+1) false ++ [true] ++ r' := by
    simp [List.replicate_succ]
  rw [hready]
  have hfst : token_to_stalled_token
        (some d0 :: (List.replicate (n+1) none ++ to_tokens (dt.drop (n+1)) v' r' false false))
        (List.replicate (n+1) false ++ [true] ++ r')
      = (token_to_stalled_token'
          (some d0 :: (List.replicate (n+1) none ++ to_tokens (dt.drop (n+1)) v' r' false false))
          (List.replicate (n+1) false ++ [true] ++ r') 0).1 :=
    (token_to_stalled_token'_fst _ _ 0).symm
  rw [hfst]
  by_cases hr' : r' = []
  · subst hr'
    have hrest : to_tokens (dt.drop (n+1)) v' ([] : D) false false = [] := by
      cases (dt.drop (n+1)) with
      | nil => cases v' with | nil => rfl | cons _ _ => rfl
      | cons dh dt' => cases v' with | nil => rfl | cons _ _ => rfl
    rw [hrest]
    simp only [List.append_nil]
    have hstall := stall_phase (n+1) (some d0) (List.replicate (n+1) none) [true] 0 (by simp)
    rw [hstall]
    have hlast : (token_to_stalled_token' (some d0 :: List.replicate (n+1) none) [true] (0 + (n+1))).1
        = [some d0] := by
      show (token_to_stalled_token' (some d0 :: List.replicate (n+1) none) (true :: []) (0 + (n+1))).1
        = [some d0]
      rw [advance_step (d0) (List.replicate (n+1) none) [] (0 + (n+1))]
      simp [token_to_stalled_token']
    rw [hlast]
    simp [token_valid, token_to_stalled_token, List.replicate_succ']
  · rw [segment_phase (n+1) d0 (to_tokens (dt.drop (n+1)) v' r' false false) r' 0 hr']
    rw [show (token_to_stalled_token' (to_tokens (dt.drop (n+1)) v' r' false false) r' 0).1
        = token_to_stalled_token (to_tokens (dt.drop (n+1)) v' r' false false) r'
        from token_to_stalled_token'_fst _ _ 0]
    simp [token_valid, List.replicate_succ']

-- `vr_stable`'s "stay" flags only ever add constraints on the current head; dropping to the
-- default `(false,false)` flags always weakens a `vr_stable` fact
theorem vr_stable_weaken (v r : D) (vstay rstay : Bool) (h : vr_stable v r vstay rstay) :
    vr_stable v r false false := by
  cases v with
  | nil => trivial
  | cons v0 vs =>
    cases r with
    | nil => trivial
    | cons r0 rs =>
      simp only [vr_stable] at h ⊢
      obtain ⟨_, _, h3⟩ := h
      exact ⟨by simp, by simp, h3⟩

-- `vr_stable` is trivially `True` once `r` is empty, regardless of `v`'s shape or the flags --
-- stated as its own lemma since `v` is often an opaque/stuck expression in practice, so `trivial`
-- alone can't force the match to fire without first destructing `v`
theorem vr_stable_right_nil (v : D) (vstay rstay : Bool) : vr_stable v [] vstay rstay := by
  cases v <;> trivial

-- the converse of `vr_stable_weaken`: a default `vr_stable` fact upgrades to any flags whose
-- "stay" obligations are already known to hold of the current heads
theorem vr_stable_strengthen (v r : D) (vstay rstay : Bool) (h : vr_stable v r false false)
    (hv0 : ∀ v0 vs, v = v0 :: vs → vstay → v0 = true)
    (hr0 : ∀ r0 rs, r = r0 :: rs → rstay → r0 = true) :
    vr_stable v r vstay rstay := by
  cases v with
  | nil => trivial
  | cons v0 vs =>
    cases r with
    | nil => trivial
    | cons r0 rs =>
      simp only [vr_stable] at h ⊢
      obtain ⟨_, _, h3⟩ := h
      exact ⟨hv0 v0 vs rfl, hr0 r0 rs rfl, h3⟩

-- any `Bool` list is either all-`false`, or has a leading run of `false`s followed by a `true`
theorem leading_false_dichotomy (r : D) :
    r = List.replicate r.length false ∨ ∃ k r', r = List.replicate k false ++ true :: r' := by
  induction r with
  | nil => left; simp
  | cons r0 rs ih =>
    cases r0 with
    | true => right; exact ⟨0, rs, by simp⟩
    | false =>
      rcases ih with h | ⟨k, r', hr'⟩
      · left
        rw [List.length_cons, List.replicate_succ]
        exact congrArg (false :: ·) h
      · right
        exact ⟨k + 1, r', by rw [List.replicate_succ]; exact congrArg (false :: ·) hr'⟩

-- a pure stall (`true`s against matching `false`s, same length) always satisfies `vr_stable`
theorem vr_stable_replicate_hold (m : Nat) (vstay : Bool) :
    vr_stable (List.replicate m true) (List.replicate m false) vstay false := by
  induction m generalizing vstay with
  | zero => simp [vr_stable]
  | succ m ih =>
    rw [List.replicate_succ, List.replicate_succ]
    simp only [vr_stable]
    refine ⟨by simp, by simp, ?_⟩
    have heq : (false == true) = false := by decide
    rw [heq, if_neg (by decide : ¬ (false = true ∧ true = false))]
    exact ih true

-- a stall that resolves after `k` `false`s (one more `true` than `false`s seen): `vr_stable`
-- holds no matter what follows the resolving `true`, since `v` (the `k+1` `true`s) runs out
-- exactly there
theorem vr_stable_replicate_hold_resolve (k : Nat) (tail : D) (vstay : Bool) :
    vr_stable (List.replicate (k + 1) true) (List.replicate k false ++ true :: tail) vstay false := by
  induction k generalizing vstay with
  | zero =>
    simp only [List.replicate_succ, List.replicate_zero, List.nil_append]
    simp only [vr_stable]
    refine ⟨by simp, by simp, ?_⟩
    simp
  | succ k ih =>
    rw [List.replicate_succ,
      show List.replicate (k + 1) false ++ true :: tail
        = false :: (List.replicate k false ++ true :: tail) from by
          rw [List.replicate_succ, List.cons_append]]
    simp only [vr_stable]
    refine ⟨by simp, by simp, ?_⟩
    have heq : (false == true) = false := by decide
    rw [heq, if_neg (by decide : ¬ (false = true ∧ true = false))]
    exact ih true

-- stalling a single present token `some d0` against an arbitrary `ready` list `r` (no length
-- constraint with `v`/`r`): either `r` is all-`false` and the output is `r.length` copies of
-- `some d0`, or `r` resolves after `k` leading `false`s and the output is exactly `k+1` copies
theorem token_to_stalled_token_single_stall (d0 : BitVec 32) (r : D) :
    (r = List.replicate r.length false ∧
      token_to_stalled_token ([some d0] : Tok) r = List.replicate r.length (some d0)) ∨
    (∃ k tail, r = List.replicate k false ++ true :: tail ∧
      token_to_stalled_token ([some d0] : Tok) r = List.replicate (k + 1) (some d0)) := by
  have hfst : token_to_stalled_token ([some d0] : Tok) r
      = (token_to_stalled_token' ([some d0] : Tok) r 0).1 := (token_to_stalled_token'_fst _ _ 0).symm
  rcases leading_false_dichotomy r with hall | ⟨k, tail, hr⟩
  · left
    refine ⟨hall, ?_⟩
    rw [hfst, hall]
    have hstall := stall_phase r.length (some d0) [] ([] : D) 0 (by simp)
    simp only [List.append_nil] at hstall
    rw [hstall]
    simp [token_to_stalled_token']
  · right
    refine ⟨k, tail, hr, ?_⟩
    rw [hfst, hr]
    have hstall := stall_phase k (some d0) [] (true :: tail) 0 (by simp)
    rw [hstall]
    rw [advance_step d0 [] tail (0 + k)]
    simp [token_to_stalled_token', List.replicate_succ']

-- the full "single hold" step: `v = [true]` against any `ready` list `r` always leaves the
-- round-tripped validity pattern `vr_stable`-compatible with `r`, regardless of how `r`
-- compares in length to `v`/`d`
theorem hold_single_valid (d0 : BitVec 32) (dt : DV) (r : D) :
    vr_stable (token_valid (token_to_stalled_token
        (to_tokens (d0 :: dt) [true] r false false) r)) r := by
  rcases r with _ | ⟨r0, rs⟩
  · simp [to_tokens, token_to_stalled_token, token_valid, vr_stable]
  · have htok : to_tokens (d0 :: dt) [true] (r0 :: rs) false false = [some d0] := by
      show (if (¬ true ∨ (false ∧ ¬ false)) then (none : Option (BitVec 32)) else some d0) ::
          to_tokens dt ([] : D) rs true r0 = [some d0]
      rw [if_neg (by decide : ¬ (¬ true ∨ (false ∧ ¬ false)))]
      have htail : to_tokens dt ([] : D) rs true r0 = [] := by
        cases dt <;> rfl
      rw [htail]
    rw [htok]
    rcases token_to_stalled_token_single_stall d0 (r0 :: rs) with ⟨hshape, heqtok⟩ | ⟨k, tail, hr, heqtok⟩
    · rw [heqtok]
      have hval : token_valid (List.replicate (r0 :: rs).length (some d0))
          = List.replicate (r0 :: rs).length true := by simp [token_valid]
      rw [hval]
      have hgen := vr_stable_replicate_hold (r0 :: rs).length false
      rw [← hshape] at hgen
      exact hgen
    · rw [heqtok]
      have hval : token_valid (List.replicate (k + 1) (some d0))
          = List.replicate (k + 1) true := by simp [token_valid]
      rw [hval, hr]
      exact vr_stable_replicate_hold_resolve k tail false

-- the nested sub-problem inside `hold_full_valid`: stalling `some d0` (with `k` trailing
-- `none`s already queued and `k+1` banked skip-credit) against an arbitrary `rest` always
-- lands on exactly the same two shapes as `token_to_stalled_token_single_stall`
theorem token_to_stalled_token_single_stall_credit (d0 : BitVec 32) (k : Nat) (rest : D) :
    (rest = List.replicate rest.length false ∧
      (token_to_stalled_token' (some d0 :: List.replicate k none : Tok) rest (k + 1)).1
        = List.replicate rest.length (some d0)) ∨
    (∃ j tail, rest = List.replicate j false ++ true :: tail ∧
      (token_to_stalled_token' (some d0 :: List.replicate k none : Tok) rest (k + 1)).1
        = List.replicate (j + 1) (some d0)) := by
  rcases leading_false_dichotomy rest with hall | ⟨j, tail, hr⟩
  · left
    refine ⟨hall, ?_⟩
    rw [hall]
    have hstall := stall_phase rest.length (some d0) (List.replicate k none) ([] : D) (k + 1) (by simp)
    simp only [List.append_nil] at hstall
    rw [hstall]
    simp [token_to_stalled_token']
  · right
    refine ⟨j, tail, hr, ?_⟩
    rw [hr]
    have hstall := stall_phase j (some d0) (List.replicate k none) (true :: tail) (k + 1) (by simp)
    rw [hstall]
    rw [advance_step d0 (List.replicate k none) tail (k + 1 + j)]
    by_cases htail : tail = []
    · subst htail
      have : (token_to_stalled_token' (List.replicate k none : Tok) ([] : D) (k + 1 + j)).1 = [] := by
        rcases (List.replicate k none : Tok) with _ | ⟨a, as⟩ <;> simp [token_to_stalled_token']
      rw [this]
      simp [List.replicate_succ']
    · have hskip := skip_phase k (k + 1 + j) (by omega) ([] : Tok) tail htail
      simp only [List.append_nil] at hskip
      rw [hskip]
      have : (token_to_stalled_token' ([] : Tok) tail (k + 1 + j - k)).1 = [] := by
        simp [token_to_stalled_token']
      rw [this]
      simp [List.replicate_succ']

-- the full generalization of `hold_exhausted_valid`/`hold_resolve_valid`'s "pure hold" shape:
-- `v = replicate (k+1) true` against ANY `ready = replicate (k+1) false ++ rest` (no constraint
-- relating `rest`'s length to anything) always leaves the round-tripped validity pattern
-- `vr_stable`-compatible with the full ready list
theorem hold_full_valid (k : Nat) (d0 : BitVec 32) (dt : DV) (rest : D) (hd : k ≤ dt.length) :
    vr_stable (token_valid (token_to_stalled_token
        (to_tokens (d0 :: dt) (List.replicate (k + 1) true) (List.replicate (k + 1) false ++ rest) false false)
        (List.replicate (k + 1) false ++ rest)))
      (List.replicate (k + 1) false ++ rest) := by
  have htok : to_tokens (d0 :: dt) (List.replicate (k + 1) true) (List.replicate (k + 1) false ++ rest) false false
      = some d0 :: List.replicate k none := by
    rw [List.replicate_succ, List.replicate_succ]
    show (if (¬ true ∨ (false ∧ ¬ false)) then (none : Option (BitVec 32)) else some d0) ::
        to_tokens dt (List.replicate k true) (List.replicate k false ++ rest) true false
      = some d0 :: List.replicate k none
    rw [if_neg (show ¬ (¬ true ∨ (false ∧ ¬ false)) by decide)]
    congr 1
    rw [show List.replicate k true = List.replicate k true ++ ([] : D) from (List.append_nil _).symm]
    rw [to_tokens_stall k dt [] rest hd]
    have hv'nil : to_tokens (dt.drop k) ([] : D) rest true false = [] := by
      cases dt.drop k <;> rfl
    rw [hv'nil]
    simp
  rw [htok]
  have hfst : token_to_stalled_token (some d0 :: List.replicate k none : Tok) (List.replicate (k + 1) false ++ rest)
      = (token_to_stalled_token' (some d0 :: List.replicate k none : Tok)
          (List.replicate (k + 1) false ++ rest) 0).1 :=
    (token_to_stalled_token'_fst _ _ 0).symm
  rw [hfst]
  have hstall1 := stall_phase (k + 1) (some d0) (List.replicate k none) rest 0 (by simp)
  simp only [Nat.zero_add] at hstall1
  rw [hstall1]
  simp only [List.append_right_inj]
  rcases token_to_stalled_token_single_stall_credit d0 k rest with ⟨hshape, heqtok⟩ | ⟨j, tail, hr, heqtok⟩
  · rw [heqtok]
    have hval : token_valid (List.replicate (k + 1) (some d0) ++ List.replicate rest.length (some d0))
        = List.replicate (k + 1 + rest.length) true := by
      simp [token_valid, ← List.replicate_add]
    rw [hval]
    have hgen := vr_stable_replicate_hold (k + 1 + rest.length) false
    rw [show List.replicate (k + 1 + rest.length) false
        = List.replicate (k + 1) false ++ List.replicate rest.length false from
        (List.replicate_add _ _ _)] at hgen
    rw [← hshape] at hgen
    exact hgen
  · rw [heqtok]
    have hval : token_valid (List.replicate (k + 1) (some d0) ++ List.replicate (j + 1) (some d0))
        = List.replicate (k + 1 + (j + 1)) true := by
      simp [token_valid, ← List.replicate_add]
    rw [hval]
    have hgen := vr_stable_replicate_hold_resolve (k + j + 1) tail false
    rw [show List.replicate (k + 1 + (j + 1)) true = List.replicate (k + j + 1 + 1) true from by
        congr 1; omega]
    rw [show List.replicate (k + j + 1) false ++ true :: tail
        = List.replicate (k + 1) false ++ List.replicate j false ++ true :: tail from by
        rw [← List.replicate_add]; congr 2; omega] at hgen
    rw [hr, ← List.append_assoc]
    exact hgen

-- a weaker version of `hold_run_eq_length_forces` dropping the length-match hypothesis: if a
-- hold run covers the whole of `v` (`hold_run v r = v.length`), `v` is entirely `true` and
-- `r`'s matching PREFIX (of the same length) is entirely `false` -- `r` may continue arbitrarily
-- beyond that, unlike the original lemma which forced `r` to end exactly there
theorem hold_run_eq_length_forces_prefix (v r : D) (heq : hold_run v r = v.length) :
    v = List.replicate v.length true ∧ r.take v.length = List.replicate v.length false := by
  induction v, r using hold_run.induct with
  | case1 v0 vs r0 rs h ih =>
    obtain ⟨hv0, hr0⟩ := h
    subst hv0
    subst hr0
    have hn : hold_run (true :: vs) (false :: rs) = hold_run vs rs + 1 := by simp [hold_run]
    rw [hn] at heq
    simp only [List.length_cons] at heq
    have heq' : hold_run vs rs = vs.length := by omega
    obtain ⟨hvs, hrs⟩ := ih heq'
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, List.replicate_succ]
      exact congrArg (true :: ·) hvs
    · rw [List.length_cons, List.replicate_succ, List.take_succ_cons]
      exact congrArg (false :: ·) hrs
  | case2 v0 vs r0 rs h =>
    exfalso
    have h0 : hold_run (v0 :: vs) (r0 :: rs) = 0 := by simp [hold_run, h]
    rw [h0] at heq
    simp only [List.length_cons] at heq
    omega
  | case3 v r =>
    rcases v with _ | ⟨v0, vs⟩
    · simp
    · exfalso
      rcases r with _ | ⟨r0, rs⟩
      · have h0 : hold_run (v0 :: vs) ([] : D) = 0 := by simp [hold_run]
        rw [h0] at heq
        simp only [List.length_cons] at heq
        omega
      · rename_i hx
        exact hx v0 vs r0 rs rfl rfl

-- the mirror image of `hold_full_valid`: `r` is exactly `replicate (n+1) false` (fully consumed,
-- nothing after), while `v` continues past `n+1` with an arbitrary `vtail` -- the extra tail of
-- `v` is never reached by `to_tokens` since `r` is the bottleneck, so the round trip is exactly
-- as if `v` had stopped at `n+1`
theorem hold_full_valid_ready_capped (n : Nat) (d0 : BitVec 32) (dt : DV) (vtail : D)
    (hd : n ≤ dt.length) :
    vr_stable (token_valid (token_to_stalled_token
        (to_tokens (d0 :: dt) (List.replicate (n + 1) true ++ vtail) (List.replicate (n + 1) false)
          false false)
        (List.replicate (n + 1) false)))
      (List.replicate (n + 1) false) := by
  have heq : to_tokens (d0 :: dt) (List.replicate (n + 1) true ++ vtail) (List.replicate (n + 1) false)
      false false
      = to_tokens (d0 :: dt) (List.replicate (n + 1) true) (List.replicate (n + 1) false) false false := by
    rw [List.replicate_succ, List.replicate_succ, List.cons_append]
    show (if (¬ true ∨ (false ∧ ¬ false)) then (none : Option (BitVec 32)) else some d0) ::
        to_tokens dt (List.replicate n true ++ vtail) (List.replicate n false) true false
      = (if (¬ true ∨ (false ∧ ¬ false)) then (none : Option (BitVec 32)) else some d0) ::
        to_tokens dt (List.replicate n true) (List.replicate n false) true false
    congr 1
    rw [show (List.replicate n false : D) = List.replicate n false ++ ([] : D) from
      (List.append_nil _).symm]
    rw [to_tokens_stall n dt vtail ([] : D) hd]
    conv_rhs => rw [show List.replicate n true = List.replicate n true ++ ([] : D) from
        (List.append_nil _).symm,
      to_tokens_stall n dt ([] : D) ([] : D) hd]
    have h1 : to_tokens (dt.drop n) vtail ([] : D) true false = [] := by
      cases dt.drop n <;> cases vtail <;> rfl
    have h2 : to_tokens (dt.drop n) ([] : D) ([] : D) true false = [] := by
      cases dt.drop n <;> rfl
    rw [h1, h2]
  rw [heq, hold_exhausted_valid n d0 dt hd]
  exact vr_stable_replicate_hold (n + 1) false

-- a hold of `n+1` `(true,false)` pairs followed by `vr_stable X r'` on whatever comes next is
-- itself `vr_stable` as a whole -- the companion of `vr_stable_hold_resolve`, concluding
-- `vr_stable` of the combined lists rather than requiring an exact hold shape as input
theorem vr_stable_chain_hold_resolve (n : Nat) (X r' : D) (h : vr_stable X r') :
    vr_stable (List.replicate (n + 1) true ++ X) (List.replicate n false ++ true :: r') := by
  induction n with
  | zero =>
    have hvshape : List.replicate (0 + 1) true ++ X = true :: X := by
      rw [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
    have hrshape : List.replicate 0 false ++ true :: r' = true :: r' := by
      rw [List.replicate_zero, List.nil_append]
    rw [hvshape, hrshape]
    simp only [vr_stable]
    refine ⟨by simp, by simp, ?_⟩
    have heq : ((true : Bool) == true) = true := by decide
    simp only [heq]
    exact h
  | succ n ih =>
    have hvshape : List.replicate (n + 1 + 1) true ++ X
        = true :: (List.replicate (n + 1) true ++ X) := by
      rw [List.replicate_succ, List.cons_append]
    have hrshape : List.replicate (n + 1) false ++ true :: r'
        = false :: (List.replicate n false ++ true :: r') := by
      rw [List.replicate_succ, List.cons_append]
    rw [hvshape, hrshape]
    simp only [vr_stable]
    refine ⟨by simp, by simp, ?_⟩
    have heq : ((false : Bool) == true) = false := by decide
    simp only [heq, if_neg (by decide : ¬ (false = true ∧ true = false))]
    apply vr_stable_strengthen (List.replicate (n + 1) true ++ X)
      (List.replicate n false ++ true :: r') true false ih
    · intro v0 vs hv0eq _
      have hh : (List.replicate (n + 1) true ++ X).head? = some true := by
        rw [List.replicate_succ, List.cons_append]; rfl
      rw [hv0eq] at hh
      simpa using hh
    · intro r0 rs _ hfa
      exact absurd hfa (by decide)

-- the mirror image of `hold_run_eq_length_forces_prefix`: if a hold run exactly exhausts all
-- of `r` (`hold_run v r = r.length`), `r` is entirely `false` and `v`'s matching PREFIX (of the
-- same length) is entirely `true` -- `v` may continue arbitrarily beyond that
theorem hold_run_eq_rlength_forces_prefix (v r : D) (heq : hold_run v r = r.length) :
    r = List.replicate r.length false ∧ v.take r.length = List.replicate r.length true := by
  induction v, r using hold_run.induct with
  | case1 v0 vs r0 rs h ih =>
    obtain ⟨hv0, hr0⟩ := h
    subst hv0
    subst hr0
    have hn : hold_run (true :: vs) (false :: rs) = hold_run vs rs + 1 := by simp [hold_run]
    rw [hn] at heq
    simp only [List.length_cons] at heq
    have heq' : hold_run vs rs = rs.length := by omega
    obtain ⟨hrs, hvs⟩ := ih heq'
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, List.replicate_succ]
      exact congrArg (false :: ·) hrs
    · rw [List.length_cons, List.replicate_succ, List.take_succ_cons]
      exact congrArg (true :: ·) hvs
  | case2 v0 vs r0 rs h =>
    exfalso
    have h0 : hold_run (v0 :: vs) (r0 :: rs) = 0 := by simp [hold_run, h]
    rw [h0] at heq
    simp only [List.length_cons] at heq
    omega
  | case3 v r =>
    rcases r with _ | ⟨r0, rs⟩
    · simp
    · exfalso
      rcases v with _ | ⟨v0, vs⟩
      · have h0 : hold_run ([] : D) (r0 :: rs) = 0 := by simp [hold_run]
        rw [h0] at heq
        simp only [List.length_cons] at heq
        omega
      · rename_i hx
        exact hx v0 vs r0 rs rfl rfl

-- the generalized round-trip theorem, dropping the `v.length = r.length` hypothesis of
-- `main_dichotomy_aux`: `v` and `r` may grow at independent rates, and the round-trip
-- validity pattern is only guaranteed to stay `vr_stable` with `r`, not exactly equal to `v`
theorem vr_stable_round_trip_aux : ∀ n : Nat, ∀ (v r : D) (d : DV),
    v.length = n → v.length ≤ d.length → vr_stable v r →
    vr_stable (token_valid (token_to_stalled_token (to_tokens d v r) r)) r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v r d hvn hvd hstable
    cases v with
    | nil =>
      have h1 : to_tokens d ([] : D) r = [] := by cases d <;> rfl
      rw [h1]
      simp [token_to_stalled_token, token_valid, vr_stable]
    | cons v0 vs =>
      cases r with
      | nil =>
        have h1 : to_tokens d (v0 :: vs) ([] : D) = [] := by cases d <;> rfl
        rw [h1]
        simp [token_to_stalled_token, token_valid, vr_stable]
      | cons r0 rs =>
        cases d with
        | nil =>
          simp only [List.length_cons, List.length_nil] at hvd
          omega
        | cons d0 dt =>
          simp only [List.length_cons] at hvn
          simp only [vr_stable] at hstable
          obtain ⟨_, _, hrest⟩ := hstable
          have hlend : vs.length ≤ dt.length := by
            simp only [List.length_cons] at hvd
            omega
          by_cases hhold : v0 = true ∧ r0 = false
          · obtain ⟨hv0, hr0⟩ := hhold
            subst hv0
            subst hr0
            have heq1 : (false == true) = false := by decide
            simp only [heq1, if_neg (by decide : ¬ (false = true ∧ true = false))] at hrest
            by_cases hvs : vs = []
            · subst hvs
              have hres := hold_single_valid d0 dt (false :: rs)
              simpa using hres
            · by_cases hrs : rs = []
              · subst hrs
                have htok_eq : to_tokens (d0 :: dt) (true :: vs) (false :: ([] : D))
                    = to_tokens (d0 :: dt) ([true] : D) (false :: ([] : D)) := by
                  show (if (¬ true ∨ (false ∧ ¬ false)) then (none : Option (BitVec 32))
                      else some d0) :: to_tokens dt vs ([] : D) true false
                    = (if (¬ true ∨ (false ∧ ¬ false)) then (none : Option (BitVec 32))
                      else some d0) :: to_tokens dt ([] : D) ([] : D) true false
                  congr 1
                  rw [show to_tokens dt vs ([] : D) true false = [] from
                    by cases dt <;> cases vs <;> rfl]
                  rw [show to_tokens dt ([] : D) ([] : D) true false = [] from
                    by cases dt <;> rfl]
                rw [htok_eq]
                exact hold_single_valid d0 dt (false :: [])
              · obtain hA | ⟨_hB1, hB2⟩ | ⟨v', r', hveq, hreq⟩ :=
                  hold_run_spec vs rs hvs hrs hrest
                · -- case A: `vs` exhausted entirely within the hold, `rs` possibly longer
                  have hle : hold_run vs rs ≤ vs.length := hold_run_le_left vs rs
                  have heqlen : hold_run vs rs = vs.length := le_antisymm hle hA
                  obtain ⟨hvseq, hrpre⟩ := hold_run_eq_length_forces_prefix vs rs heqlen
                  have hrseq : rs = List.replicate vs.length false ++ rs.drop vs.length := by
                    conv_lhs => rw [← List.take_append_drop vs.length rs]
                    rw [hrpre]
                  have hv_eq : (true :: vs : D) = List.replicate (vs.length + 1) true := by
                    rw [List.replicate_succ]
                    exact congrArg (true :: ·) hvseq
                  have hr_eq : (false :: rs : D)
                      = List.replicate (vs.length + 1) false ++ rs.drop vs.length := by
                    conv_lhs => rw [hrseq]
                    rw [List.replicate_succ, List.cons_append]
                  rw [hv_eq, hr_eq]
                  exact hold_full_valid vs.length d0 dt (rs.drop vs.length) hlend
                · -- case B: `rs` runs out mid-hold while `vs` continues
                  have hm_le : hold_run vs rs ≤ vs.length := hold_run_le_left vs rs
                  have heqlen : hold_run vs rs = rs.length := by
                    conv_rhs => rw [hB2]
                    rw [List.length_replicate]
                  rw [heqlen] at hB2
                  obtain ⟨_, hvpre⟩ := hold_run_eq_rlength_forces_prefix vs rs heqlen
                  have hvseq : vs = List.replicate rs.length true ++ vs.drop rs.length := by
                    conv_lhs => rw [← List.take_append_drop rs.length vs]
                    rw [hvpre]
                  have hmdt : rs.length ≤ dt.length := by omega
                  have hv_eq : (true :: vs : D)
                      = List.replicate (rs.length + 1) true ++ vs.drop rs.length := by
                    conv_lhs => rw [hvseq]
                    rw [List.replicate_succ, List.cons_append]
                  have hr_eq : (false :: rs : D) = List.replicate (rs.length + 1) false := by
                    conv_lhs => rw [hB2]
                    rw [List.replicate_succ]
                  rw [hv_eq, hr_eq]
                  exact hold_full_valid_ready_capped rs.length d0 dt (vs.drop rs.length) hmdt
                · -- case C: the hold cleanly resolves
                  have hvlen : vs.length = hold_run vs rs + 1 + v'.length := by
                    conv_lhs => rw [hveq]
                    simp only [List.length_append, List.length_replicate, List.length_cons]
                    omega
                  have hdm : hold_run vs rs + 1 ≤ dt.length := by omega
                  have hv_eq : (true :: vs : D)
                      = true :: (List.replicate (hold_run vs rs) true ++ true :: v') :=
                    congrArg (true :: ·) hveq
                  have hr_eq : (false :: rs : D)
                      = false :: (List.replicate (hold_run vs rs) false ++ true :: r') :=
                    congrArg (false :: ·) hreq
                  rw [hv_eq, hr_eq, hold_resolve_valid (hold_run vs rs) d0 dt v' r' hdm]
                  have hstable' : vr_stable v' r' := by
                    apply vr_stable_hold_resolve (hold_run vs rs) v' r'
                    rw [← hveq, ← hreq]
                    exact hrest
                  have hdroplen : v'.length ≤ (dt.drop (hold_run vs rs + 1)).length := by
                    rw [List.length_drop]
                    omega
                  have hihlt : v'.length < n := by omega
                  have hres := ih v'.length hihlt v' r' (dt.drop (hold_run vs rs + 1)) rfl
                    hdroplen hstable'
                  have hr_conv : (false :: (List.replicate (hold_run vs rs) false ++ true :: r')
                      : D) = List.replicate (hold_run vs rs + 1) false ++ true :: r' := by
                    rw [List.replicate_succ, List.cons_append]
                  rw [hr_conv]
                  exact vr_stable_chain_hold_resolve (hold_run vs rs + 1)
                    (token_valid (token_to_stalled_token
                      (to_tokens (dt.drop (hold_run vs rs + 1)) v' r' false false) r')) r' hres
          · -- non-hold branch: idle or ready-waiting
            rw [step_valid_eq d0 dt v0 r0 vs rs hhold]
            have hihlt : vs.length < n := by omega
            cases vs with
            | nil =>
              have hvs0 : to_tokens dt ([] : D) rs = [] := by cases dt <;> rfl
              have hihout0 : token_valid (token_to_stalled_token
                  (to_tokens dt ([] : D) rs) rs) = [] := by
                rw [hvs0]; simp [token_to_stalled_token, token_valid]
              rw [hihout0]
              simp [vr_stable]
            | cons v0' vs' =>
              by_cases hcond : (r0 == v0) = true
              · have hvrs : vr_stable (v0' :: vs') rs := by
                  rw [if_pos hcond] at hrest; exact hrest
                have hres := ih (v0' :: vs').length hihlt (v0' :: vs') rs dt rfl hlend hvrs
                simp only [vr_stable]
                refine ⟨by simp, by simp, ?_⟩
                rw [if_pos hcond]
                exact hres
              · by_cases hcond2 : r0 = true ∧ v0 = false
                · have hrest' : vr_stable (v0' :: vs') rs false true := by
                    rw [if_neg hcond, if_pos hcond2] at hrest; exact hrest
                  have hvrs : vr_stable (v0' :: vs') rs :=
                    vr_stable_weaken (v0' :: vs') rs false true hrest'
                  have hres := ih (v0' :: vs').length hihlt (v0' :: vs') rs dt rfl hlend hvrs
                  simp only [vr_stable]
                  refine ⟨by simp, by simp, ?_⟩
                  rw [if_neg hcond, if_pos hcond2]
                  cases rs with
                  | nil => exact vr_stable_right_nil _ false true
                  | cons r0' rs' =>
                    have hr0' : r0' = true := by
                      simp only [vr_stable] at hrest'
                      exact hrest'.2.1 trivial
                    apply vr_stable_strengthen _ _ false true hres
                    · intro _ _ _ hfalse
                      exact absurd hfalse (by decide)
                    · intro r0'' rs'' hreq _
                      injection hreq with h1 _
                      rw [← h1]
                      exact hr0'
                · exfalso
                  apply hhold
                  cases v0 <;> cases r0 <;> simp_all

-- `to_tokens` only ever consumes `d.length` elements of `v` (and of `r`) once `d` is the
-- bottleneck: truncating `v` down to `d`'s own length changes nothing
theorem to_tokens_take_v (d : DV) (v r : D) (cv cr : Bool) (h : d.length ≤ v.length) :
    to_tokens d v r cv cr = to_tokens d (v.take d.length) r cv cr := by
  induction d generalizing v r cv cr with
  | nil => simp [to_tokens]
  | cons d0 dt ih =>
    cases v with
    | nil => simp only [List.length_nil, List.length_cons] at h; omega
    | cons v0 vt =>
      have hvt : dt.length ≤ vt.length := by simp only [List.length_cons] at h; omega
      rw [List.length_cons, List.take_succ_cons]
      cases r with
      | nil => simp [to_tokens]
      | cons r0 rt =>
        simp only [to_tokens]
        congr 1
        exact ih vt rt v0 r0 hvt

-- truncating just `v` (not `r`) still preserves `vr_stable`: the recursion only ever needs `v`
-- to run out somewhere, and cutting it short early is no different from it being short to
-- begin with
theorem vr_stable_take_v (v r : D) (n : Nat) (vstay rstay : Bool) (h : vr_stable v r vstay rstay) :
    vr_stable (v.take n) r vstay rstay := by
  induction v generalizing r n vstay rstay with
  | nil => simp only [List.take_nil]; trivial
  | cons v0 vs ih =>
    cases r with
    | nil => exact vr_stable_right_nil _ vstay rstay
    | cons r0 rs =>
      cases n with
      | zero => simp only [List.take_zero]; trivial
      | succ n =>
        rw [List.take_succ_cons]
        simp only [vr_stable] at h ⊢
        obtain ⟨hv0, hr0, hrest⟩ := h
        refine ⟨hv0, hr0, ?_⟩
        split_ifs at hrest ⊢ with h1 h2
        · exact ih rs n false false hrest
        · exact ih rs n false true hrest
        · exact ih rs n true false hrest

-- the fully general round-trip theorem: no relationship between `v`, `r`, `d`'s lengths is
-- needed at all. When `d` is the bottleneck (shorter than `v`), truncate `v` down to `d`'s
-- length first (`to_tokens` doesn't see the rest anyway), apply the length-bounded version,
-- then nothing further is needed since the conclusion is already stated against the full `r`
theorem vr_stable_round_trip_free (v r : D) (d : DV) (hstable : vr_stable v r) :
    vr_stable (token_valid (token_to_stalled_token (to_tokens d v r) r)) r := by
  by_cases hdv : v.length ≤ d.length
  · exact vr_stable_round_trip_aux v.length v r d rfl hdv hstable
  · push Not at hdv
    rw [to_tokens_take_v d v r false false (le_of_lt hdv)]
    have hv'len : (v.take d.length).length ≤ d.length := by
      rw [List.length_take]; exact Nat.min_le_left _ _
    have hv'stable : vr_stable (v.take d.length) r := vr_stable_take_v v r d.length false false hstable
    exact vr_stable_round_trip_aux (v.take d.length).length (v.take d.length) r d rfl hv'len hv'stable

-- ===========================================================================
-- end of `vr_stable_round_trip_aux` port
-- ===========================================================================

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

----------------------------------------------------------------------------
-- ported from LICircuits_scratch.lean: the equal-length round-trip theorem
-- (`main_dichotomy`) and its "first n elements" generalization
-- (`to_tokens_token_valid_round_trip2`), needed for `hv_eq`
----------------------------------------------------------------------------

theorem hold_run_eq_length_forces (v r : D) (hlen : v.length = r.length)
    (heq : hold_run v r = v.length) :
    v = List.replicate v.length true ∧ r = List.replicate v.length false := by
  induction v, r using hold_run.induct with
  | case1 v0 vs r0 rs h ih =>
    obtain ⟨hv0, hr0⟩ := h
    subst hv0
    subst hr0
    have hn : hold_run (true :: vs) (false :: rs) = hold_run vs rs + 1 := by simp [hold_run]
    rw [hn] at heq
    simp only [List.length_cons] at heq hlen
    have heq' : hold_run vs rs = vs.length := by omega
    have hlen' : vs.length = rs.length := by omega
    obtain ⟨hvs, hrs⟩ := ih hlen' heq'
    have hvlen : (true :: vs : D).length = vs.length + 1 := by simp
    constructor
    · rw [hvlen, List.replicate_succ]
      exact congrArg (true :: ·) hvs
    · rw [hvlen, List.replicate_succ]
      exact congrArg (false :: ·) hrs
  | case2 v0 vs r0 rs h =>
    exfalso
    have h0 : hold_run (v0 :: vs) (r0 :: rs) = 0 := by simp [hold_run, h]
    rw [h0] at heq
    simp only [List.length_cons] at heq
    omega
  | case3 v r =>
    rcases v with _ | ⟨v0, vs⟩
    · have hr : r = [] := by
        simp only [List.length_nil] at hlen
        exact List.length_eq_zero_iff.mp hlen.symm
      subst hr
      simp
    · exfalso
      rcases r with _ | ⟨r0, rs⟩
      · simp only [List.length_cons, List.length_nil] at hlen
        omega
      · rename_i hx
        exact hx v0 vs r0 rs rfl rfl

theorem to_tokens_length_le (d : DV) (v r : D) (cv cr : Bool) :
    (to_tokens d v r cv cr).length ≤ d.length ∧
    (to_tokens d v r cv cr).length ≤ v.length ∧
    (to_tokens d v r cv cr).length ≤ r.length := by
  induction d generalizing v r cv cr with
  | nil => simp [to_tokens]
  | cons d0 dt ihd =>
    cases v with
    | nil => simp [to_tokens]
    | cons vh vt =>
      cases r with
      | nil => simp [to_tokens]
      | cons rh rt =>
        obtain ⟨ih1, ih2, ih3⟩ := ihd vt rt vh rh
        simp only [to_tokens, List.length_cons]
        omega

theorem vr_stable_take (v r : D) (n : Nat) (vstay rstay : Bool) (h : vr_stable v r vstay rstay) :
    vr_stable (v.take n) (r.take n) vstay rstay := by
  induction v generalizing r n vstay rstay with
  | nil => simp [vr_stable]
  | cons v0 vs ihv =>
    cases r with
    | nil =>
      cases n with
      | zero => simp [vr_stable]
      | succ n => simp [vr_stable, List.take_succ_cons]
    | cons r0 rs =>
      cases n with
      | zero => simp [vr_stable]
      | succ n =>
        rw [List.take_succ_cons, List.take_succ_cons]
        simp only [vr_stable] at h ⊢
        obtain ⟨hv0, hr0, hrest⟩ := h
        refine ⟨hv0, hr0, ?_⟩
        by_cases hcond : (r0 == v0)
        · rw [if_pos hcond] at hrest
          rw [if_pos hcond]
          exact ihv rs n false false hrest
        · rw [if_neg hcond] at hrest
          rw [if_neg hcond]
          by_cases hcond2 : (r0 = true ∧ v0 = false)
          · rw [if_pos hcond2] at hrest
            rw [if_pos hcond2]
            exact ihv rs n false true hrest
          · rw [if_neg hcond2] at hrest
            rw [if_neg hcond2]
            exact ihv rs n true false hrest

theorem token_to_stalled_token_take_ready (T : Tok) (r : D) (c : Nat) :
    ∀ n, n ≤ r.length → token_to_stalled_token T (r.take n) c <+: token_to_stalled_token T r c := by
  induction T, r, c using token_to_stalled_token.induct
  · intro n hn
    simp [token_to_stalled_token]
  · rename_i data c hne
    intro n hn
    simp [token_to_stalled_token]
  · rename_i c x xs r rs hcond ih
    intro n hn
    cases n with
    | zero => simp [token_to_stalled_token]
    | succ m =>
      have hm : m + 1 ≤ (r :: rs).length := hn
      rw [List.take_succ_cons]
      simp only [token_to_stalled_token, if_pos hcond]
      exact ih (m + 1) hm
  · rename_i c x xs r rs hcond ih1 ih2
    intro n hn
    cases n with
    | zero => simp [token_to_stalled_token]
    | succ m =>
      have hm : m ≤ rs.length := by
        simp only [List.length_cons] at hn
        omega
      rw [List.take_succ_cons]
      simp only [token_to_stalled_token, if_neg hcond]
      by_cases hr : r || x.isNone
      · simp only [if_pos hr]
        exact List.cons_prefix_cons.mpr ⟨rfl, ih1 m hm⟩
      · simp only [if_neg hr]
        exact List.cons_prefix_cons.mpr ⟨rfl, ih2 m hm⟩

theorem token_valid_take (l : Tok) (n : Nat) :
    token_valid (l.take n) = (token_valid l).take n := by
  simp [token_valid, List.map_take]

theorem main_dichotomy_aux : ∀ n : Nat, ∀ (v r : D) (d : DV),
    v.length = n → v.length ≤ d.length → v.length = r.length → vr_stable v r →
    token_valid (token_to_stalled_token (to_tokens d v r) r) = v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v r d hvn hvd hvr hstable
    cases v with
    | nil =>
      have hr : r = [] := by
        simp only [List.length_nil] at hvr
        exact List.length_eq_zero_iff.mp hvr.symm
      subst hr
      have h1 : to_tokens d ([] : D) ([] : D) = [] := by cases d <;> rfl
      rw [h1]
      simp [token_to_stalled_token, token_valid]
    | cons v0 vs =>
      cases r with
      | nil =>
        simp only [List.length_cons, List.length_nil] at hvr
        omega
      | cons r0 rs =>
        cases d with
        | nil =>
          simp only [List.length_cons, List.length_nil] at hvd
          omega
        | cons d0 dt =>
          simp only [List.length_cons] at hvn
          simp only [vr_stable] at hstable
          obtain ⟨_, _, hrest⟩ := hstable
          have hlenvr : vs.length = rs.length := by
            simp only [List.length_cons] at hvr
            omega
          have hlend : vs.length ≤ dt.length := by
            simp only [List.length_cons] at hvd
            omega
          by_cases hhold : v0 = true ∧ r0 = false
          · obtain ⟨hv0, hr0⟩ := hhold
            subst hv0
            subst hr0
            have heq1 : (false == true) = false := by decide
            rw [heq1] at hrest
            rw [if_neg (by decide : ¬ (false = true ∧ true = false))] at hrest
            by_cases hvs : vs = []
            · subst hvs
              have hrs : rs = [] := by
                simp only [List.length_nil] at hlenvr
                exact List.length_eq_zero_iff.mp hlenvr.symm
              subst hrs
              have hres := hold_exhausted_valid 0 d0 dt (Nat.zero_le _)
              simpa using hres
            · have hrs : rs ≠ [] := by
                intro hrsnil
                apply hvs
                have : vs.length = 0 := by
                  rw [hrsnil] at hlenvr
                  simpa using hlenvr
                exact List.length_eq_zero_iff.mp this
              obtain hA | ⟨hB1, hB2⟩ | ⟨v', r', hveq, hreq⟩ := hold_run_spec vs rs hvs hrs hrest
              · -- case A: vs exhausted entirely within the hold
                have hle : hold_run vs rs ≤ vs.length := hold_run_le_left vs rs
                have heqlen : hold_run vs rs = vs.length := le_antisymm hle hA
                obtain ⟨hvseq, hrseq⟩ := hold_run_eq_length_forces vs rs hlenvr heqlen
                have hv_eq : (true :: vs : D) = List.replicate (vs.length + 1) true := by
                  rw [List.replicate_succ]
                  exact congrArg (true :: ·) hvseq
                have hr_eq : (false :: rs : D) = List.replicate (vs.length + 1) false := by
                  rw [List.replicate_succ]
                  exact congrArg (false :: ·) hrseq
                rw [hv_eq, hr_eq]
                exact hold_exhausted_valid vs.length d0 dt hlend
              · -- case B: vacuous under the equal-length invariant
                exfalso
                have hlenrs : rs.length = hold_run vs rs := by
                  conv_lhs => rw [hB2]
                  simp
                omega
              · -- case C: the hold cleanly resolves
                have hvlen : vs.length = hold_run vs rs + 1 + v'.length := by
                  conv_lhs => rw [hveq]
                  simp only [List.length_append, List.length_replicate, List.length_cons]
                  omega
                have hrlen : rs.length = hold_run vs rs + 1 + r'.length := by
                  conv_lhs => rw [hreq]
                  simp only [List.length_append, List.length_replicate, List.length_cons]
                  omega
                have hv'r' : v'.length = r'.length := by omega
                have hdm : hold_run vs rs + 1 ≤ dt.length := by omega
                have hv_eq : (true :: vs : D)
                    = true :: (List.replicate (hold_run vs rs) true ++ true :: v') :=
                  congrArg (true :: ·) hveq
                have hr_eq : (false :: rs : D)
                    = false :: (List.replicate (hold_run vs rs) false ++ true :: r') :=
                  congrArg (false :: ·) hreq
                rw [hv_eq, hr_eq]
                rw [hold_resolve_valid (hold_run vs rs) d0 dt v' r' hdm]
                have hstable' : vr_stable v' r' false false := by
                  apply vr_stable_hold_resolve (hold_run vs rs) v' r'
                  rw [← hveq, ← hreq]
                  exact hrest
                have hdroplen : v'.length ≤ (dt.drop (hold_run vs rs + 1)).length := by
                  rw [List.length_drop]
                  omega
                have hihlt : v'.length < n := by omega
                have hres := ih v'.length hihlt v' r' (dt.drop (hold_run vs rs + 1)) rfl
                  hdroplen hv'r' hstable'
                rw [hres]
                have hcomb : (true :: (List.replicate (hold_run vs rs) true ++ true :: v') : D)
                    = List.replicate (hold_run vs rs + 2) true ++ v' := by
                  rw [← List.cons_append, ← List.replicate_succ]
                  rw [show (true :: v' : D) = [true] ++ v' from rfl]
                  rw [← List.append_assoc]
                  rw [← List.replicate_succ']
                exact hcomb.symm
          · -- non-hold branch: idle or ready-waiting
            have hvrs : vr_stable vs rs := by
              split_ifs at hrest
              all_goals exact vr_stable_weaken vs rs _ _ hrest
            rw [step_valid_eq d0 dt v0 r0 vs rs hhold]
            have hihlt : vs.length < n := by omega
            have hres := ih vs.length hihlt vs rs dt rfl hlend hlenvr hvrs
            rw [hres]

theorem main_dichotomy (v r : D) (d : DV)
    (hvd : v.length ≤ d.length) (hvr : v.length = r.length) (hstable : vr_stable v r) :
    token_valid (token_to_stalled_token (to_tokens d v r) r) = v :=
  main_dichotomy_aux v.length v r d rfl hvd hvr hstable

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

theorem hold_exhausted_exact (k : Nat) (d0 : BitVec 32) (dt : DV) (hd : k ≤ dt.length) :
    token_to_stalled_token
        (to_tokens (d0 :: dt) (List.replicate (k+1) true) (List.replicate (k+1) false) false false)
        (List.replicate (k+1) false)
    = List.replicate (k+1) (some d0) := by
  have htok : to_tokens (d0 :: dt) (List.replicate (k+1) true) (List.replicate (k+1) false) false false
      = some d0 :: List.replicate k none := by
    rw [List.replicate_succ, List.replicate_succ]
    show (if (¬ true ∨ (false ∧ ¬ false)) then (none : Option (BitVec 32)) else some d0) ::
        to_tokens dt (List.replicate k true) (List.replicate k false) true false
      = some d0 :: List.replicate k none
    rw [if_neg (show ¬(¬ true ∨ (false ∧ ¬ false)) by decide)]
    congr 1
    rw [show List.replicate k true = List.replicate k true ++ ([] : D) from (List.append_nil _).symm,
        show List.replicate k false = List.replicate k false ++ ([] : D) from (List.append_nil _).symm]
    rw [to_tokens_stall k dt [] [] hd]
    have : to_tokens (List.drop k dt) ([] : D) ([] : D) true = [] := by
      cases List.drop k dt with
      | nil => rfl
      | cons dh dt' => rfl
    rw [this]
    simp
  rw [htok]
  have hfst : token_to_stalled_token (some d0 :: List.replicate k none : Tok) (List.replicate (k+1) false)
      = (token_to_stalled_token' (some d0 :: List.replicate k none : Tok) (List.replicate (k+1) false) 0).1 :=
    (token_to_stalled_token'_fst _ _ 0).symm
  rw [hfst]
  have hstall := stall_phase (k+1) (some d0) (List.replicate k none) [] 0 (by simp)
  simp only [List.append_nil] at hstall
  rw [hstall]
  simp [token_to_stalled_token']

theorem hold_full_capped_exact (n : Nat) (d0 : BitVec 32) (dt : DV) (vtail : D) (hd : n ≤ dt.length) :
    token_to_stalled_token
        (to_tokens (d0 :: dt) (List.replicate (n+1) true ++ vtail) (List.replicate (n+1) false) false false)
        (List.replicate (n+1) false)
    = List.replicate (n+1) (some d0) := by
  have heq : to_tokens (d0 :: dt) (List.replicate (n + 1) true ++ vtail) (List.replicate (n + 1) false)
      false false
      = to_tokens (d0 :: dt) (List.replicate (n + 1) true) (List.replicate (n + 1) false) false false := by
    rw [List.replicate_succ, List.replicate_succ, List.cons_append]
    show (if (¬ true ∨ (false ∧ ¬ false)) then (none : Option (BitVec 32)) else some d0) ::
        to_tokens dt (List.replicate n true ++ vtail) (List.replicate n false) true false
      = (if (¬ true ∨ (false ∧ ¬ false)) then (none : Option (BitVec 32)) else some d0) ::
        to_tokens dt (List.replicate n true) (List.replicate n false) true false
    congr 1
    rw [show (List.replicate n false : D) = List.replicate n false ++ ([] : D) from
      (List.append_nil _).symm]
    rw [to_tokens_stall n dt vtail ([] : D) hd]
    conv_rhs => rw [show List.replicate n true = List.replicate n true ++ ([] : D) from
        (List.append_nil _).symm,
      to_tokens_stall n dt ([] : D) ([] : D) hd]
    have h1 : to_tokens (dt.drop n) vtail ([] : D) true false = [] := by
      cases dt.drop n <;> cases vtail <;> rfl
    have h2 : to_tokens (dt.drop n) ([] : D) ([] : D) true false = [] := by
      cases dt.drop n <;> rfl
    rw [h1, h2]
  rw [heq]
  exact hold_exhausted_exact n d0 dt hd

theorem hold_full_exact (k : Nat) (d0 : BitVec 32) (dt : DV) (rest : D) (hd : k ≤ dt.length) :
    (rest = List.replicate rest.length false ∧
      token_to_stalled_token
          (to_tokens (d0 :: dt) (List.replicate (k + 1) true) (List.replicate (k + 1) false ++ rest) false false)
          (List.replicate (k + 1) false ++ rest)
        = List.replicate (k + 1 + rest.length) (some d0)) ∨
    (∃ j tail, rest = List.replicate j false ++ true :: tail ∧
      token_to_stalled_token
          (to_tokens (d0 :: dt) (List.replicate (k + 1) true) (List.replicate (k + 1) false ++ rest) false false)
          (List.replicate (k + 1) false ++ rest)
        = List.replicate (k + 1 + (j + 1)) (some d0)) := by
  have htok : to_tokens (d0 :: dt) (List.replicate (k + 1) true) (List.replicate (k + 1) false ++ rest) false false
      = some d0 :: List.replicate k none := by
    rw [List.replicate_succ, List.replicate_succ]
    show (if (¬ true ∨ (false ∧ ¬ false)) then (none : Option (BitVec 32)) else some d0) ::
        to_tokens dt (List.replicate k true) (List.replicate k false ++ rest) true false
      = some d0 :: List.replicate k none
    rw [if_neg (show ¬(¬ true ∨ (false ∧ ¬ false)) by decide)]
    congr 1
    rw [show List.replicate k true = List.replicate k true ++ ([] : D) from (List.append_nil _).symm]
    rw [to_tokens_stall k dt [] rest hd]
    have hv'nil : to_tokens (dt.drop k) ([] : D) rest true false = [] := by
      cases dt.drop k <;> rfl
    rw [hv'nil]
    simp
  have hcommon : token_to_stalled_token
        (to_tokens (d0 :: dt) (List.replicate (k + 1) true) (List.replicate (k + 1) false ++ rest) false false)
        (List.replicate (k + 1) false ++ rest)
      = List.replicate (k+1) (some d0) ++
        (token_to_stalled_token' (some d0 :: List.replicate k none : Tok) rest (k+1)).1 := by
    rw [htok]
    have hfst : token_to_stalled_token (some d0 :: List.replicate k none : Tok) (List.replicate (k + 1) false ++ rest)
        = (token_to_stalled_token' (some d0 :: List.replicate k none : Tok)
            (List.replicate (k + 1) false ++ rest) 0).1 :=
      (token_to_stalled_token'_fst _ _ 0).symm
    rw [hfst]
    have hstall1 := stall_phase (k + 1) (some d0) (List.replicate k none) rest 0 (by simp)
    simp only [Nat.zero_add] at hstall1
    rw [hstall1]
  rcases token_to_stalled_token_single_stall_credit d0 k rest with ⟨hshape, heqtok⟩ | ⟨j, tail, hr, heqtok⟩
  · left
    refine ⟨hshape, ?_⟩
    rw [hcommon, heqtok, ← List.replicate_add]
  · right
    refine ⟨j, tail, hr, ?_⟩
    rw [hcommon, heqtok, ← List.replicate_add]

theorem hold_resolve_exact (n : Nat) (d0 : BitVec 32) (dt : DV) (v' r' : D) (hd : n + 1 ≤ dt.length) :
    token_to_stalled_token
        (to_tokens (d0 :: dt) (true :: (List.replicate n true ++ true :: v'))
            (false :: (List.replicate n false ++ true :: r')) false false)
        (false :: (List.replicate n false ++ true :: r'))
    = List.replicate (n+2) (some d0) ++
      token_to_stalled_token (to_tokens (dt.drop (n+1)) v' r' false false) r' := by
  rw [to_tokens_hold n d0 dt v' r' hd]
  have hready : (false :: (List.replicate n false ++ true :: r') : D)
      = List.replicate (n+1) false ++ [true] ++ r' := by
    simp [List.replicate_succ]
  rw [hready]
  have hfst : token_to_stalled_token
        (some d0 :: (List.replicate (n+1) none ++ to_tokens (dt.drop (n+1)) v' r' false false))
        (List.replicate (n+1) false ++ [true] ++ r')
      = (token_to_stalled_token'
          (some d0 :: (List.replicate (n+1) none ++ to_tokens (dt.drop (n+1)) v' r' false false))
          (List.replicate (n+1) false ++ [true] ++ r') 0).1 :=
    (token_to_stalled_token'_fst _ _ 0).symm
  rw [hfst]
  by_cases hr' : r' = []
  · subst hr'
    have hrest : to_tokens (dt.drop (n+1)) v' ([] : D) false false = [] := by
      cases (dt.drop (n+1)) with
      | nil => cases v' with | nil => rfl | cons _ _ => rfl
      | cons dh dt' => cases v' with | nil => rfl | cons _ _ => rfl
    rw [hrest]
    simp only [List.append_nil]
    have hstall := stall_phase (n+1) (some d0) (List.replicate (n+1) none) [true] 0 (by simp)
    rw [hstall]
    have hlast : (token_to_stalled_token' (some d0 :: List.replicate (n+1) none) [true] (0 + (n+1))).1
        = [some d0] := by
      show (token_to_stalled_token' (some d0 :: List.replicate (n+1) none) (true :: []) (0 + (n+1))).1
        = [some d0]
      rw [advance_step (d0) (List.replicate (n+1) none) [] (0 + (n+1))]
      simp [token_to_stalled_token']
    rw [hlast]
    have hempty : token_to_stalled_token ([] : Tok) ([] : D) = [] := by
      simp [token_to_stalled_token]
    rw [hempty]
    simp [List.replicate_succ']
  · rw [segment_phase (n+1) d0 (to_tokens (dt.drop (n+1)) v' r' false false) r' 0 hr']
    rw [show (token_to_stalled_token' (to_tokens (dt.drop (n+1)) v' r' false false) r' 0).1
        = token_to_stalled_token (to_tokens (dt.drop (n+1)) v' r' false false) r'
        from token_to_stalled_token'_fst _ _ 0]


def to_tokens_filled (d : DV) (v r : D) (v0 r0 : Bool := false)
    (last : Option (BitVec 32) := none) : Tok :=
  match d, v, r with
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | dh :: dt, vh :: vt, rh :: rt =>
    if ¬vh then
      none :: to_tokens_filled dt vt rt vh rh last
    else if v0 ∧ ¬r0 then
      last :: to_tokens_filled dt vt rt vh rh last
    else
      some dh :: to_tokens_filled dt vt rt vh rh (some dh)

-- same "carry-irrelevance" fact as `to_tokens_carry_irrelevant`: any non-hold carry behaves
-- exactly like the fresh carry `(false, false)`
theorem to_tokens_filled_carry_irrelevant (d : DV) (v r : D) (v0 r0 : Bool)
    (last : Option (BitVec 32)) (h : ¬ (v0 = true ∧ r0 = false)) :
    to_tokens_filled d v r v0 r0 last = to_tokens_filled d v r false false last := by
  cases d with
  | nil => simp [to_tokens_filled]
  | cons dh dt =>
    cases v with
    | nil => simp [to_tokens_filled]
    | cons vh vt =>
      cases r with
      | nil => simp [to_tokens_filled]
      | cons rh rt =>
        simp only [to_tokens_filled]
        congr 2
        cases v0 <;> cases r0 <;> simp_all

-- while the carry's `v0`-component is `false`, the incoming `last` value is never actually
-- read (it can only be read by a FILL step, which requires carry `v0 = true`, and that can only
-- be reached by first passing through a REAL emission that overwrites `last` anyway)
theorem to_tokens_filled_last_irrelevant (d : DV) (v r : D) (r0 : Bool)
    (last1 last2 : Option (BitVec 32)) :
    to_tokens_filled d v r false r0 last1 = to_tokens_filled d v r false r0 last2 := by
  induction d generalizing v r r0 last1 last2 with
  | nil => simp [to_tokens_filled]
  | cons dh dt ih =>
    cases v with
    | nil => simp [to_tokens_filled]
    | cons vh vt =>
      cases r with
      | nil => simp [to_tokens_filled]
      | cons rh rt =>
        simp only [to_tokens_filled]
        by_cases hvh : vh = true
        · subst hvh; simp
        · have hvh' : vh = false := by cases vh <;> simp_all
          subst hvh'
          rw [if_pos (by simp)]
          congr 1
          exact ih vt rt rh last1 last2

-- `to_tokens_filled`'s output length matches `to_tokens`'s own bottleneck structure
theorem to_tokens_filled_length (d : DV) (v r : D) (v0 r0 : Bool) (last : Option (BitVec 32)) :
    (to_tokens_filled d v r v0 r0 last).length = min d.length (min v.length r.length) := by
  induction d generalizing v r v0 r0 last with
  | nil => simp [to_tokens_filled]
  | cons dh dt ih =>
    cases v with
    | nil => simp [to_tokens_filled]
    | cons vh vt =>
      cases r with
      | nil => simp [to_tokens_filled]
      | cons rh rt =>
        simp only [to_tokens_filled]
        split_ifs <;> simp only [List.length_cons] <;>
          first
            | (rw [ih vt rt vh rh last]; omega)
            | (rw [ih vt rt vh rh (some dh)]; omega)

-- `to_tokens_filled` only ever consumes `d.length` elements of `v` (mirrors `to_tokens_take_v`)
theorem to_tokens_filled_take_v (d : DV) (v r : D) (v0 r0 : Bool) (last : Option (BitVec 32))
    (h : d.length ≤ v.length) :
    to_tokens_filled d v r v0 r0 last = to_tokens_filled d (v.take d.length) r v0 r0 last := by
  induction d generalizing v r v0 r0 last with
  | nil => simp [to_tokens_filled]
  | cons dh dt ih =>
    cases v with
    | nil => simp only [List.length_nil, List.length_cons] at h; omega
    | cons vh vt =>
      have hvt : dt.length ≤ vt.length := by simp only [List.length_cons] at h; omega
      rw [List.length_cons, List.take_succ_cons]
      cases r with
      | nil => simp [to_tokens_filled]
      | cons rh rt =>
        simp only [to_tokens_filled]
        split_ifs <;> congr 1 <;> exact ih vt rt vh rh _ hvt

----------------------------------------------------------------------------
-- `to_tokens_filled` siblings of the hold_*_exact lemmas, needed to combine with those
-- (already-exact) lemmas when proving `to_tokens_stalled_eq_filled`
----------------------------------------------------------------------------

-- while an active hold persists (carry `(true,false)`), `to_tokens_filled` just repeats `last`
theorem to_tokens_filled_hold_run (k : Nat) (d0 : BitVec 32) (dt : DV) (hd : k ≤ dt.length) :
    to_tokens_filled dt (List.replicate k true) (List.replicate k false) true false (some d0)
    = List.replicate k (some d0) := by
  induction k generalizing dt with
  | zero => cases dt <;> simp [to_tokens_filled]
  | succ k ih =>
    cases dt with
    | nil => simp at hd
    | cons d1 dt' =>
      have hd' : k ≤ dt'.length := by simp only [List.length_cons] at hd; omega
      rw [List.replicate_succ, List.replicate_succ]
      show (if ¬(true : Bool) then (none : Option (BitVec 32)) :: _
            else if (true : Bool) ∧ ¬(false : Bool) then
              some d0 :: to_tokens_filled dt' (List.replicate k true) (List.replicate k false) true false (some d0)
            else _)
          = some d0 :: List.replicate k (some d0)
      rw [if_neg (by simp), if_pos (by simp)]
      congr 1
      exact ih dt' hd'

-- a pure hold run of `k+1` `(true,false)` pairs produces `k+1` copies of `some d0`
theorem to_tokens_filled_replicate_hold (k : Nat) (d0 : BitVec 32) (dt : DV) (hd : k ≤ dt.length) :
    to_tokens_filled (d0 :: dt) (List.replicate (k+1) true) (List.replicate (k+1) false) false false none
    = List.replicate (k+1) (some d0) := by
  rw [List.replicate_succ, List.replicate_succ]
  show (if ¬(true : Bool) then (none : Option (BitVec 32)) :: _
        else if (false : Bool) ∧ ¬(false : Bool) then _
        else some d0 :: to_tokens_filled dt (List.replicate k true) (List.replicate k false) true false (some d0))
      = some d0 :: List.replicate k (some d0)
  rw [if_neg (by simp), if_neg (by simp)]
  congr 1
  exact to_tokens_filled_hold_run k d0 dt hd

-- an active hold's stutter never reads past `v`'s own length, so appending arbitrary `rest`
-- onto `r` (which is never reached once `v` runs out) changes nothing
theorem to_tokens_filled_hold_run_rest_irrelevant (k : Nat) (dt : DV) (rest : D)
    (last : Option (BitVec 32)) (hd : k ≤ dt.length) :
    to_tokens_filled dt (List.replicate k true) (List.replicate k false ++ rest) true false last
    = to_tokens_filled dt (List.replicate k true) (List.replicate k false) true false last := by
  induction k generalizing dt with
  | zero => cases dt <;> simp [to_tokens_filled]
  | succ k ih =>
    cases dt with
    | nil => simp at hd
    | cons d1 dt' =>
      have hd' : k ≤ dt'.length := by simp only [List.length_cons] at hd; omega
      rw [List.replicate_succ, List.replicate_succ, List.cons_append]
      show (if ¬(true : Bool) then (none : Option (BitVec 32)) :: _
            else if (true : Bool) ∧ ¬(false : Bool) then
              last :: to_tokens_filled dt' (List.replicate k true) (List.replicate k false ++ rest) true false last
            else _)
          = (if ¬(true : Bool) then (none : Option (BitVec 32)) :: _
            else if (true : Bool) ∧ ¬(false : Bool) then
              last :: to_tokens_filled dt' (List.replicate k true) (List.replicate k false) true false last
            else _)
      rw [if_neg (by simp), if_pos (by simp)]
      congr 1
      exact ih dt' hd'

-- mirrors the `to_tokens` fact underlying `hold_full_exact`: once `v` is EXACTLY a hold run of
-- `k+1` `true`s (no more), `to_tokens_filled` stops there regardless of what `r` does afterward
theorem to_tokens_filled_hold_full (k : Nat) (d0 : BitVec 32) (dt : DV) (rest : D)
    (hd : k ≤ dt.length) :
    to_tokens_filled (d0 :: dt) (List.replicate (k+1) true) (List.replicate (k+1) false ++ rest)
        false false none
    = List.replicate (k+1) (some d0) := by
  have heq : to_tokens_filled (d0 :: dt) (List.replicate (k + 1) true)
      (List.replicate (k + 1) false ++ rest) false false none
      = to_tokens_filled (d0 :: dt) (List.replicate (k + 1) true) (List.replicate (k + 1) false)
          false false none := by
    rw [List.replicate_succ, List.replicate_succ, List.cons_append]
    show (if ¬(true : Bool) then (none : Option (BitVec 32)) :: _
          else if (false : Bool) ∧ ¬(false : Bool) then _
          else some d0 :: to_tokens_filled dt (List.replicate k true) (List.replicate k false ++ rest)
              true false (some d0))
        = (if ¬(true : Bool) then (none : Option (BitVec 32)) :: _
          else if (false : Bool) ∧ ¬(false : Bool) then _
          else some d0 :: to_tokens_filled dt (List.replicate k true) (List.replicate k false)
              true false (some d0))
    rw [if_neg (by simp), if_neg (by simp)]
    congr 1
    exact to_tokens_filled_hold_run_rest_irrelevant k dt rest (some d0) hd
  rw [heq]
  exact to_tokens_filled_replicate_hold k d0 dt hd

-- mirrors `to_tokens_stall`: while an active hold persists, `to_tokens_filled` stutters `last`
-- `n` more times and the carry stays `(true, false)` throughout
theorem to_tokens_filled_stall (n : Nat) (d : DV) (v' r' : D) (last : Option (BitVec 32))
    (hd : n ≤ d.length) :
    to_tokens_filled d (List.replicate n true ++ v') (List.replicate n false ++ r') true false last
    = List.replicate n last ++ to_tokens_filled (d.drop n) v' r' true false last := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    cases d with
    | nil => simp at hd
    | cons dh dt =>
      rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
      show (if ¬(true : Bool) then (none : Option (BitVec 32)) :: _
            else if (true : Bool) ∧ ¬(false : Bool) then
              last :: to_tokens_filled dt (List.replicate n true ++ v') (List.replicate n false ++ r') true false last
            else _)
          = last :: (List.replicate n last ++ to_tokens_filled (dt.drop n) v' r' true false last)
      rw [if_neg (by simp), if_pos (by simp)]
      congr 1
      exact ih dt (by simpa using hd)

-- mirrors `hold_full_capped_exact`: growing `v` arbitrarily (`vtail`) past a hold that's capped
-- by `r` (exactly `n+1` long) changes nothing, since `r` is the bottleneck
theorem to_tokens_filled_hold_full_capped (n : Nat) (d0 : BitVec 32) (dt : DV) (vtail : D)
    (hd : n ≤ dt.length) :
    to_tokens_filled (d0 :: dt) (List.replicate (n+1) true ++ vtail) (List.replicate (n+1) false)
        false false none
    = List.replicate (n+1) (some d0) := by
  have heq : to_tokens_filled (d0 :: dt) (List.replicate (n + 1) true ++ vtail)
      (List.replicate (n + 1) false) false false none
      = to_tokens_filled (d0 :: dt) (List.replicate (n + 1) true) (List.replicate (n + 1) false)
          false false none := by
    rw [List.replicate_succ, List.replicate_succ, List.cons_append]
    show (if ¬(true : Bool) then (none : Option (BitVec 32)) :: _
          else if (false : Bool) ∧ ¬(false : Bool) then _
          else some d0 :: to_tokens_filled dt (List.replicate n true ++ vtail) (List.replicate n false)
              true false (some d0))
        = (if ¬(true : Bool) then (none : Option (BitVec 32)) :: _
          else if (false : Bool) ∧ ¬(false : Bool) then _
          else some d0 :: to_tokens_filled dt (List.replicate n true) (List.replicate n false)
              true false (some d0))
    rw [if_neg (by simp), if_neg (by simp)]
    congr 1
    rw [show (List.replicate n false : D) = List.replicate n false ++ ([] : D) from
      (List.append_nil _).symm]
    rw [to_tokens_filled_stall n dt vtail ([] : D) (some d0) hd]
    conv_rhs => rw [show List.replicate n true = List.replicate n true ++ ([] : D) from
        (List.append_nil _).symm,
      to_tokens_filled_stall n dt ([] : D) ([] : D) (some d0) hd]
    have h1 : to_tokens_filled (dt.drop n) vtail ([] : D) true false (some d0) = [] := by
      cases dt.drop n <;> cases vtail <;> simp [to_tokens_filled]
    have h2 : to_tokens_filled (dt.drop n) ([] : D) ([] : D) true false (some d0) = [] := by
      cases dt.drop n <;> simp [to_tokens_filled]
    rw [h1, h2]
  rw [heq]
  exact to_tokens_filled_replicate_hold n d0 dt hd

-- mirrors `hold_resolve_exact`: a clean hold resolution contributes `n+2` copies of `some d0`
-- and then continues completely fresh (`v'`, `r'`)
theorem to_tokens_filled_hold_resolve (n : Nat) (d0 : BitVec 32) (dt : DV) (v' r' : D)
    (hd : n + 1 ≤ dt.length) :
    to_tokens_filled (d0 :: dt) (true :: (List.replicate n true ++ true :: v'))
        (false :: (List.replicate n false ++ true :: r')) false false none
    = List.replicate (n+2) (some d0) ++ to_tokens_filled (dt.drop (n+1)) v' r' false false none := by
  show (if ¬(true : Bool) then (none : Option (BitVec 32)) :: _
        else if (false : Bool) ∧ ¬(false : Bool) then _
        else some d0 :: to_tokens_filled dt (List.replicate n true ++ true :: v')
            (List.replicate n false ++ true :: r') true false (some d0))
      = List.replicate (n+2) (some d0) ++ to_tokens_filled (dt.drop (n+1)) v' r' false false none
  rw [if_neg (by simp), if_neg (by simp)]
  rw [to_tokens_filled_stall n dt (true :: v') (true :: r') (some d0) (by omega)]
  have hdtlen : n < dt.length := by omega
  obtain ⟨dh, dt', hdt_eq⟩ := List.exists_cons_of_ne_nil
    (show dt.drop n ≠ [] by
      simp only [ne_eq, List.drop_eq_nil_iff]
      omega)
  have hdrop : dt.drop (n + 1) = dt' := by
    have h1 : List.drop 1 (List.drop n dt) = List.drop (n + 1) dt := by rw [List.drop_drop]
    rw [hdt_eq] at h1
    simpa using h1.symm
  rw [hdt_eq, hdrop]
  show some d0 :: (List.replicate n (some d0) ++
      (if ¬(true : Bool) then (none : Option (BitVec 32)) :: _
        else if (true : Bool) ∧ ¬(false : Bool) then
          some d0 :: to_tokens_filled dt' v' r' true true (some d0)
        else _))
    = List.replicate (n+2) (some d0) ++ to_tokens_filled dt' v' r' false false none
  rw [if_neg (by simp), if_pos (by simp)]
  rw [to_tokens_filled_carry_irrelevant dt' v' r' true true (some d0) (by decide)]
  rw [to_tokens_filled_last_irrelevant dt' v' r' false (some d0) none]
  rw [← List.cons_append, ← List.replicate_succ]
  conv_rhs => rw [show n + 2 = (n + 1) + 1 from rfl, List.replicate_succ']
  rw [List.append_assoc, List.singleton_append]

-- exact-value sibling of `hold_single_valid`: `v = [true]` against any `ready` list `r`
theorem hold_single_exact (d0 : BitVec 32) (dt : DV) (r : D) :
    (r = List.replicate r.length false ∧
      token_to_stalled_token (to_tokens (d0 :: dt) [true] r false false) r
        = List.replicate r.length (some d0)) ∨
    (∃ k tail, r = List.replicate k false ++ true :: tail ∧
      token_to_stalled_token (to_tokens (d0 :: dt) [true] r false false) r
        = List.replicate (k + 1) (some d0)) := by
  rcases r with _ | ⟨r0, rs⟩
  · left; exact ⟨by simp, by simp [to_tokens, token_to_stalled_token]⟩
  · have htok : to_tokens (d0 :: dt) [true] (r0 :: rs) false false = [some d0] := by
      show (if (¬ true ∨ (false ∧ ¬ false)) then (none : Option (BitVec 32)) else some d0) ::
          to_tokens dt ([] : D) rs true r0 = [some d0]
      rw [if_neg (by decide : ¬ (¬ true ∨ (false ∧ ¬ false)))]
      have htail : to_tokens dt ([] : D) rs true r0 = [] := by cases dt <;> rfl
      rw [htail]
    rw [htok]
    exact token_to_stalled_token_single_stall d0 (r0 :: rs)

-- exact-value sibling of `step_valid_eq`: one step of `to_tokens`+`token_to_stalled_token`,
-- keeping the recursive tail an *unresolved* `token_to_stalled_token` term (to be closed by
-- the external induction's IH, exactly like `step_valid_eq` leaves its tail unresolved)
theorem step_token_eq (d0 : BitVec 32) (dt : DV) (v0 r0 : Bool) (vt rt : D)
    (hnh : ¬ (v0 = true ∧ r0 = false)) :
    token_to_stalled_token (to_tokens (d0 :: dt) (v0 :: vt) (r0 :: rt) false false) (r0 :: rt)
    = (if v0 then some d0 else none) ::
        token_to_stalled_token (to_tokens dt vt rt false false) rt := by
  have step1 : to_tokens (d0 :: dt) (v0 :: vt) (r0 :: rt) false false
      = (if v0 then some d0 else none) :: to_tokens dt vt rt false false := by
    show (if (¬v0 ∨ (false ∧ ¬false)) then (none : Option (BitVec 32)) else some d0) ::
        to_tokens dt vt rt v0 r0
      = (if v0 then some d0 else none) :: to_tokens dt vt rt false false
    rw [to_tokens_carry_irrelevant dt vt rt v0 r0 hnh]
    congr 1
    cases v0 <;> simp
  rw [step1]
  cases v0 with
  | true =>
    have hr0 : r0 = true := by
      cases r0 with
      | true => rfl
      | false => exact absurd ⟨rfl, rfl⟩ hnh
    subst hr0
    rw [show (if true then some d0 else none) = some d0 from rfl]
    exact advance_step_tv (some d0) (to_tokens dt vt rt false false) rt (by simp)
  | false =>
    rw [show (if false then some d0 else none) = none from rfl]
    exact none_step_tv (to_tokens dt vt rt false false) r0 rt

-- the companion structural fact for `to_tokens_filled` (true unconditionally, no `hnh` needed):
-- one step just emits according to the head and continues with the current head as carry
theorem to_tokens_filled_step_eq (d0 : BitVec 32) (dt : DV) (v0 r0 : Bool) (vt rt : D) :
    to_tokens_filled (d0 :: dt) (v0 :: vt) (r0 :: rt) false false none
    = (if v0 then some d0 else none) ::
        to_tokens_filled dt vt rt v0 r0 (if v0 then some d0 else none) := by
  simp only [to_tokens_filled]
  cases v0 <;> simp

-- combining `step_token_eq`/`to_tokens_filled_step_eq` with carry/last-irrelevance: under a
-- non-hold step, the external recursive tail (fresh carry, fresh `last := none`) is exactly what
-- `to_tokens_filled`'s own one-step unfolding reduces to
theorem to_tokens_filled_step_fresh (d0 : BitVec 32) (dt : DV) (v0 r0 : Bool) (vt rt : D)
    (hnh : ¬ (v0 = true ∧ r0 = false)) :
    to_tokens_filled (d0 :: dt) (v0 :: vt) (r0 :: rt) false false none
    = (if v0 then some d0 else none) :: to_tokens_filled dt vt rt false false none := by
  rw [to_tokens_filled_step_eq]
  cases v0 with
  | true =>
    have hr0 : r0 = true := by
      cases r0 with
      | true => rfl
      | false => exact absurd ⟨rfl, rfl⟩ hnh
    subst hr0
    rw [show (if true then some d0 else none) = some d0 from rfl]
    congr 1
    rw [to_tokens_filled_carry_irrelevant dt vt rt true true (some d0) (by decide)]
    exact to_tokens_filled_last_irrelevant dt vt rt false (some d0) none
  | false =>
    rw [show (if false then some d0 else none) = none from rfl]
    congr 1
    exact to_tokens_filled_carry_irrelevant dt vt rt false r0 none (by simp)

-- `to_tokens_filled` collapses to `[]` the moment any one of `d`, `v`, `r` is empty
theorem to_tokens_filled_nil_v (d : DV) (r : D) (v0 r0 : Bool) (last : Option (BitVec 32)) :
    to_tokens_filled d [] r v0 r0 last = [] := by
  cases d <;> rfl

theorem to_tokens_filled_nil_r (d : DV) (v : D) (v0 r0 : Bool) (last : Option (BitVec 32)) :
    to_tokens_filled d v [] v0 r0 last = [] := by
  cases d <;> cases v <;> rfl

theorem to_tokens_filled_nil_d (v r : D) (v0 r0 : Bool) (last : Option (BitVec 32)) :
    to_tokens_filled [] v r v0 r0 last = [] := rfl

theorem to_tokens_filled_eq_nil_iff (d : DV) (v r : D) (v0 r0 : Bool) (last : Option (BitVec 32)) :
    to_tokens_filled d v r v0 r0 last = [] ↔ d = [] ∨ v = [] ∨ r = [] := by
  cases d with
  | nil => simp [to_tokens_filled]
  | cons dh dt =>
    cases v with
    | nil => simp [to_tokens_filled]
    | cons vh vt =>
      cases r with
      | nil => simp [to_tokens_filled]
      | cons rh rt =>
        simp only [to_tokens_filled]
        split_ifs <;> simp

theorem to_tokens_eq_nil_iff (d : DV) (v r : D) (v0 r0 : Bool) :
    to_tokens d v r v0 r0 = [] ↔ d = [] ∨ v = [] ∨ r = [] := by
  cases d with
  | nil => simp [to_tokens]
  | cons dh dt =>
    cases v with
    | nil => simp [to_tokens]
    | cons vh vt =>
      cases r with
      | nil => simp [to_tokens]
      | cons rh rt =>
        simp only [to_tokens]
        split_ifs <;> simp

theorem token_to_stalled_token_eq_nil_of_data_nil (r : D) (c : Nat) :
    token_to_stalled_token ([] : Tok) r c = [] := by
  cases r <;> simp [token_to_stalled_token]

theorem token_to_stalled_token_eq_nil_of_ready_nil (data : Tok) (c : Nat) :
    token_to_stalled_token data ([] : D) c = [] := by
  cases data <;> simp [token_to_stalled_token]

-- `to_tokens_filled`'s value for a single real token (`v = [true]`), against any `r` head
theorem to_tokens_filled_single (d0 : BitVec 32) (dt : DV) (r0 : Bool) (rs : D) :
    to_tokens_filled (d0 :: dt) [true] (r0 :: rs) false false none = [some d0] := by
  simp [to_tokens_filled, to_tokens_filled_nil_v]

theorem getLastD_append_right (A B : Tok) (hB : B ≠ []) (d : Option (BitVec 32)) :
    (A ++ B).getLastD d = B.getLastD d := by
  simp only [List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_eq_some_getLast hB,
    Option.some_or]

theorem getLastD_cons_right (x : Option (BitVec 32)) (B : Tok) (hB : B ≠ []) (d : Option (BitVec 32)) :
    (x :: B).getLastD d = B.getLastD d := by
  rw [show (x :: B : Tok) = [x] ++ B from rfl]
  exact getLastD_append_right [x] B hB d

theorem getLastD_replicate_succ (m : Nat) (x d : Option (BitVec 32)) :
    (List.replicate (m+1) x).getLastD d = x := by
  rw [List.replicate_succ']
  exact List.getLastD_concat

-- the raw (non-`to_tokens_filled`) counterpart: if the "filled" value is `[]`, the raw
-- `token_to_stalled_token (to_tokens ...) ...` term is `[]` too, via the same bottleneck
theorem token_to_stalled_token_eq_nil_of_filled_nil (d : DV) (v r : D)
    (h : to_tokens_filled d v r false false none = []) :
    token_to_stalled_token (to_tokens d v r false false) r = [] := by
  rcases (to_tokens_filled_eq_nil_iff d v r false false none).mp h with hd | hv | hr
  · subst hd
    rw [show to_tokens ([] : DV) v r false false = [] from rfl]
    exact token_to_stalled_token_eq_nil_of_data_nil r 0
  · subst hv
    have : to_tokens d ([] : D) r false false = [] := (to_tokens_eq_nil_iff d [] r false false).mpr (Or.inr (Or.inl rfl))
    rw [this]
    exact token_to_stalled_token_eq_nil_of_data_nil r 0
  · subst hr
    have : to_tokens d v ([] : D) false false = [] := (to_tokens_eq_nil_iff d v [] false false).mpr (Or.inr (Or.inr rfl))
    rw [this]
    simp [token_to_stalled_token]

----------------------------------------------------------------------------
-- the main theorem: under `vr_stable v r` and enough underlying data, the stalled token
-- equals `to_tokens_filled` on its first `min(d,v,r)` elements, with any further elements
-- (only possible when `r` outlasts `d`/`v` mid an unresolved hold) just repeating the last
-- filled value
----------------------------------------------------------------------------

theorem to_tokens_stalled_eq_filled_aux : ∀ n : Nat, ∀ (v r : D) (d : DV),
    v.length = n → v.length ≤ d.length → vr_stable v r →
    ∃ tailLen : Nat, token_to_stalled_token (to_tokens d v r) r
      = to_tokens_filled d v r false false none ++
        List.replicate tailLen ((to_tokens_filled d v r false false none).getLastD none) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v r d hvn hvd hstable
    cases v with
    | nil =>
      have h1 : to_tokens d ([] : D) r = [] := by cases d <;> rfl
      refine ⟨0, ?_⟩
      rw [h1, to_tokens_filled_nil_v d r false false none]
      simp [token_to_stalled_token_eq_nil_of_data_nil]
    | cons v0 vs =>
      cases r with
      | nil =>
        have h1 : to_tokens d (v0 :: vs) ([] : D) = [] := by cases d <;> rfl
        refine ⟨0, ?_⟩
        rw [h1, to_tokens_filled_nil_r d (v0 :: vs) false false none]
        simp [token_to_stalled_token_eq_nil_of_ready_nil]
      | cons r0 rs =>
        cases d with
        | nil =>
          simp only [List.length_cons, List.length_nil] at hvd
          omega
        | cons d0 dt =>
          simp only [List.length_cons] at hvn
          simp only [vr_stable] at hstable
          obtain ⟨_, _, hrest⟩ := hstable
          have hlend : vs.length ≤ dt.length := by
            simp only [List.length_cons] at hvd
            omega
          by_cases hhold : v0 = true ∧ r0 = false
          · obtain ⟨hv0, hr0⟩ := hhold
            subst hv0
            subst hr0
            have heq1 : (false == true) = false := by decide
            simp only [heq1, if_neg (by decide : ¬ (false = true ∧ true = false))] at hrest
            by_cases hvs : vs = []
            · subst hvs
              rw [to_tokens_filled_single]
              rcases hold_single_exact d0 dt (false :: rs) with ⟨hshape, heqtok⟩ | ⟨k, tail, hr, heqtok⟩
              · refine ⟨rs.length, ?_⟩
                rw [heqtok]
                have hlen : (false :: rs : D).length = rs.length + 1 := by simp
                rw [hlen]
                have : rs.length + 1 = 1 + rs.length := by omega
                rw [this, List.replicate_add]
                rfl
              · refine ⟨k, ?_⟩
                rw [heqtok]
                rw [show k + 1 = 1 + k from by omega, List.replicate_add]
                rfl
            · by_cases hrs : rs = []
              · subst hrs
                have htok_eq : to_tokens (d0 :: dt) (true :: vs) (false :: ([] : D))
                    = to_tokens (d0 :: dt) ([true] : D) (false :: ([] : D)) := by
                  show (if (¬ true ∨ (false ∧ ¬ false)) then (none : Option (BitVec 32)) else some d0) ::
                      to_tokens dt vs ([] : D) true false
                    = (if (¬ true ∨ (false ∧ ¬ false)) then (none : Option (BitVec 32)) else some d0) ::
                      to_tokens dt ([] : D) ([] : D) true false
                  congr 1
                  rw [show to_tokens dt vs ([] : D) true false = [] from
                    by cases dt <;> cases vs <;> rfl]
                  rw [show to_tokens dt ([] : D) ([] : D) true false = [] from
                    by cases dt <;> rfl]
                have hfilled_eq : to_tokens_filled (d0 :: dt) (true :: vs) (false :: ([] : D)) false false none
                    = to_tokens_filled (d0 :: dt) ([true] : D) (false :: ([] : D)) false false none := by
                  simp only [to_tokens_filled, to_tokens_filled_nil_r]
                rw [htok_eq, hfilled_eq, to_tokens_filled_single]
                refine ⟨0, ?_⟩
                have := hold_single_exact d0 dt (false :: ([] : D))
                rcases this with ⟨_, heqtok⟩ | ⟨k, tail, hr, heqtok⟩
                · simpa using heqtok
                · exfalso
                  have hc := congrArg List.length hr
                  simp only [List.length_cons, List.length_nil, List.length_append,
                    List.length_replicate] at hc
                  have hk0 : k = 0 := by omega
                  have htail0 : tail.length = 0 := by omega
                  have htailnil : tail = [] := List.length_eq_zero_iff.mp htail0
                  rw [hk0, htailnil] at hr
                  simp at hr
              · obtain hA | ⟨hB1, hB2⟩ | ⟨v', r', hveq, hreq⟩ := hold_run_spec vs rs hvs hrs hrest
                · -- case A: `vs` exhausted entirely within the hold, `rs` possibly longer
                  have hle : hold_run vs rs ≤ vs.length := hold_run_le_left vs rs
                  have heqlen : hold_run vs rs = vs.length := le_antisymm hle hA
                  obtain ⟨hvseq, hrpre⟩ := hold_run_eq_length_forces_prefix vs rs heqlen
                  have hrseq : rs = List.replicate vs.length false ++ rs.drop vs.length := by
                    conv_lhs => rw [← List.take_append_drop vs.length rs]
                    rw [hrpre]
                  have hv_eq : (true :: vs : D) = List.replicate (vs.length + 1) true := by
                    rw [List.replicate_succ]
                    exact congrArg (true :: ·) hvseq
                  have hr_eq : (false :: rs : D)
                      = List.replicate (vs.length + 1) false ++ rs.drop vs.length := by
                    conv_lhs => rw [hrseq]
                    rw [List.replicate_succ, List.cons_append]
                  rw [hv_eq, hr_eq]
                  rw [to_tokens_filled_hold_full vs.length d0 dt (rs.drop vs.length) hlend]
                  rcases hold_full_exact vs.length d0 dt (rs.drop vs.length) hlend with
                      ⟨_, heqtok⟩ | ⟨j, tail, _, heqtok⟩
                  · refine ⟨(rs.drop vs.length).length, ?_⟩
                    rw [heqtok, getLastD_replicate_succ vs.length (some d0) none, List.replicate_add]
                  · refine ⟨j + 1, ?_⟩
                    rw [heqtok, getLastD_replicate_succ vs.length (some d0) none, List.replicate_add]
                · -- case B: `rs` exhausted mid-hold, `vs` continues beyond
                  have hm_le : hold_run vs rs ≤ vs.length := hold_run_le_left vs rs
                  have heqlen : hold_run vs rs = rs.length := by
                    conv_rhs => rw [hB2]
                    rw [List.length_replicate]
                  rw [heqlen] at hB2
                  obtain ⟨_, hvpre⟩ := hold_run_eq_rlength_forces_prefix vs rs heqlen
                  have hvseq : vs = List.replicate rs.length true ++ vs.drop rs.length := by
                    conv_lhs => rw [← List.take_append_drop rs.length vs]
                    rw [hvpre]
                  have hmdt : rs.length ≤ dt.length := by omega
                  have hv_eq : (true :: vs : D)
                      = List.replicate (rs.length + 1) true ++ vs.drop rs.length := by
                    conv_lhs => rw [hvseq]
                    rw [List.replicate_succ, List.cons_append]
                  have hr_eq : (false :: rs : D) = List.replicate (rs.length + 1) false := by
                    conv_lhs => rw [hB2]
                    rw [List.replicate_succ]
                  rw [hv_eq, hr_eq]
                  rw [to_tokens_filled_hold_full_capped rs.length d0 dt (vs.drop rs.length) hmdt]
                  refine ⟨0, ?_⟩
                  simpa using hold_full_capped_exact rs.length d0 dt (vs.drop rs.length) hmdt
                · -- case C: the hold cleanly resolves
                  have hvlen : vs.length = hold_run vs rs + 1 + v'.length := by
                    conv_lhs => rw [hveq]
                    simp only [List.length_append, List.length_replicate, List.length_cons]
                    omega
                  have hdm : hold_run vs rs + 1 ≤ dt.length := by omega
                  have hv_eq : (true :: vs : D)
                      = true :: (List.replicate (hold_run vs rs) true ++ true :: v') :=
                    congrArg (true :: ·) hveq
                  have hr_eq : (false :: rs : D)
                      = false :: (List.replicate (hold_run vs rs) false ++ true :: r') :=
                    congrArg (false :: ·) hreq
                  rw [hv_eq, hr_eq, hold_resolve_exact (hold_run vs rs) d0 dt v' r' hdm,
                    to_tokens_filled_hold_resolve (hold_run vs rs) d0 dt v' r' hdm]
                  have hstable' : vr_stable v' r' := by
                    apply vr_stable_hold_resolve (hold_run vs rs) v' r'
                    rw [← hveq, ← hreq]
                    exact hrest
                  have hdroplen : v'.length ≤ (dt.drop (hold_run vs rs + 1)).length := by
                    rw [List.length_drop]
                    omega
                  have hihlt : v'.length < n := by omega
                  obtain ⟨tailLen', htail'⟩ := ih v'.length hihlt v' r'
                    (dt.drop (hold_run vs rs + 1)) rfl hdroplen hstable'
                  refine ⟨tailLen', ?_⟩
                  have hgetlast : List.getLastD
                        (to_tokens_filled (dt.drop (hold_run vs rs + 1)) v' r' false false none) none
                      = List.getLastD (List.replicate (hold_run vs rs + 2) (some d0) ++
                          to_tokens_filled (dt.drop (hold_run vs rs + 1)) v' r' false false none) none
                      ∨ tailLen' = 0 := by
                    by_cases hinner : to_tokens_filled (dt.drop (hold_run vs rs + 1)) v' r' false false none = []
                    · right
                      have hraw0 := token_to_stalled_token_eq_nil_of_filled_nil
                        (dt.drop (hold_run vs rs + 1)) v' r' hinner
                      rw [hraw0, hinner] at htail'
                      simpa using (congrArg List.length htail').symm
                    · left
                      exact (getLastD_append_right (List.replicate (hold_run vs rs + 2) (some d0))
                        (to_tokens_filled (dt.drop (hold_run vs rs + 1)) v' r' false false none)
                        hinner none).symm
                  rcases hgetlast with heq | htl0
                  · rw [htail', List.append_assoc, heq]
                  · subst htl0
                    simp only [List.replicate_zero, List.append_nil] at htail' ⊢
                    rw [htail']
          · -- non-hold branch: idle or ready-waiting
            have hvrs : vr_stable vs rs := by
              split_ifs at hrest
              all_goals exact vr_stable_weaken vs rs _ _ hrest
            rw [step_token_eq d0 dt v0 r0 vs rs hhold, to_tokens_filled_step_fresh d0 dt v0 r0 vs rs hhold]
            have hihlt : vs.length < n := by omega
            obtain ⟨tailLen, htail⟩ := ih vs.length hihlt vs rs dt rfl hlend hvrs
            refine ⟨tailLen, ?_⟩
            have hgetlast : List.getLastD (to_tokens_filled dt vs rs false false none) none
                = List.getLastD ((if v0 = true then some d0 else none) ::
                    to_tokens_filled dt vs rs false false none) none
                ∨ tailLen = 0 := by
              by_cases hinner : to_tokens_filled dt vs rs false false none = []
              · right
                have hraw0 := token_to_stalled_token_eq_nil_of_filled_nil dt vs rs hinner
                rw [hraw0, hinner] at htail
                simpa using (congrArg List.length htail).symm
              · left
                exact (getLastD_cons_right (if v0 = true then some d0 else none)
                  (to_tokens_filled dt vs rs false false none) hinner none).symm
            rcases hgetlast with heq | htl0
            · rw [htail, List.cons_append, heq]
            · subst htl0
              simp only [List.replicate_zero, List.append_nil] at htail ⊢
              rw [htail]

-- the fully general wrapper: no relationship between `v`'s and `d`'s lengths is needed,
-- mirrors `vr_stable_round_trip_free`'s own wrapper over its `_aux` version
theorem to_tokens_stalled_eq_filled (d : DV) (v r : D) (hstable : vr_stable v r) :
    ∃ tailLen : Nat, token_to_stalled_token (to_tokens d v r) r
      = to_tokens_filled d v r false false none ++
        List.replicate tailLen ((to_tokens_filled d v r false false none).getLastD none) := by
  by_cases hdv : v.length ≤ d.length
  · exact to_tokens_stalled_eq_filled_aux v.length v r d rfl hdv hstable
  · push Not at hdv
    rw [to_tokens_take_v d v r false false (le_of_lt hdv),
        to_tokens_filled_take_v d v r false false none (le_of_lt hdv)]
    have hv'len : (v.take d.length).length ≤ d.length := by
      rw [List.length_take]; exact Nat.min_le_left _ _
    have hv'stable : vr_stable (v.take d.length) r := vr_stable_take_v v r d.length false false hstable
    exact to_tokens_stalled_eq_filled_aux (v.take d.length).length (v.take d.length) r d rfl hv'len hv'stable

----------------------------------------------------------------------------
-- content-correctness of `to_tokens_filled`: under BOTH stability conditions,
-- its output literally matches `d` itself (not just structurally, as `to_tokens_stalled_eq_filled`
-- already shows, but value-for-value) -- this is where `dvr_stable`'s pin check earns its keep
----------------------------------------------------------------------------

theorem to_tokens_filled_token_data_aux (d : DV) (v r : D) (v0 r0 : Bool)
    (last : Option (BitVec 32)) (d0 : BitVec 32)
    (hlast : (v0 && !r0) = true → last = some d0)
    (hdvr : dvr_stable d v r d0 (v0 && !r0) (r0 && !v0))
    (hvr : vr_stable v r (v0 && !r0) (r0 && !v0)) :
    token_data (to_tokens_filled d v r v0 r0 last)
      (d.take (min d.length (min v.length r.length))) := by
  induction d generalizing v r v0 r0 last d0 with
  | nil => simp [to_tokens_filled, token_data]
  | cons dh dt ih =>
    cases v with
    | nil => simp [to_tokens_filled, token_data]
    | cons vh vt =>
      cases r with
      | nil => simp [to_tokens_filled, token_data]
      | cons rh rt =>
        have hlen_eq : min (dh :: dt).length (min (vh :: vt).length (rh :: rt).length)
            = min dt.length (min vt.length rt.length) + 1 := by
          simp only [List.length_cons]; omega
        rw [hlen_eq, List.take_succ_cons]
        simp only [dvr_stable] at hdvr
        simp only [vr_stable] at hvr
        obtain ⟨hpin, -, -, hdvr_rest⟩ := hdvr
        obtain ⟨-, -, hvr_rest⟩ := hvr
        by_cases hvh : vh = true
        · subst hvh
          by_cases hhold : (v0 && !r0) = true
          · -- case2: stall-continuation, emits `last`
            have hd0_eq : dh = d0 := (hpin hhold).symm
            have hlast_eq : last = some dh := by rw [hlast hhold, hd0_eq]
            have hhold' : v0 = true ∧ ¬r0 = true := by
              cases v0 <;> cases r0 <;>
                first | exact absurd hhold (by decide) | exact ⟨rfl, by decide⟩
            simp only [to_tokens_filled]
            rw [if_neg (by decide), if_pos hhold', hlast_eq]
            refine ⟨rfl, ?_⟩
            by_cases hrh : rh = true
            · subst hrh
              simp at hdvr_rest hvr_rest
              exact ih vt rt true true (some dh) dh (fun h => absurd h (by decide)) hdvr_rest hvr_rest
            · have hrh' : rh = false := by cases rh <;> first | rfl | exact absurd rfl hrh
              subst hrh'
              simp at hdvr_rest hvr_rest
              exact ih vt rt true false (some dh) dh (fun _ => rfl) hdvr_rest hvr_rest
          · -- real emission (vh=true, not continuing a hold)
            have hhold' : ¬(v0 = true ∧ ¬r0 = true) := by
              cases v0 <;> cases r0 <;>
                first | exact absurd (by decide) hhold | exact (by decide)
            simp only [to_tokens_filled]
            rw [if_neg (by decide), if_neg hhold']
            refine ⟨rfl, ?_⟩
            by_cases hrh : rh = true
            · subst hrh
              simp at hdvr_rest hvr_rest
              exact ih vt rt true true (some dh) dh (fun h => absurd h (by decide)) hdvr_rest hvr_rest
            · have hrh' : rh = false := by cases rh <;> first | rfl | exact absurd rfl hrh
              subst hrh'
              simp at hdvr_rest hvr_rest
              exact ih vt rt true false (some dh) dh (fun _ => rfl) hdvr_rest hvr_rest
        · -- vh = false: invalid, emits `none` ("don't care" in token_data)
          have hvh' : vh = false := by cases vh <;> first | rfl | exact absurd rfl hvh
          subst hvh'
          simp only [to_tokens_filled]
          rw [if_pos (by decide)]
          simp only [token_data]
          by_cases hrh : rh = true
          · subst hrh
            simp at hdvr_rest hvr_rest
            exact ih vt rt false true last dh (fun h => absurd h (by decide)) hdvr_rest hvr_rest
          · have hrh' : rh = false := by cases rh <;> first | rfl | exact absurd rfl hrh
            subst hrh'
            simp at hdvr_rest hvr_rest
            exact ih vt rt false false last dh (fun h => absurd h (by decide)) hdvr_rest hvr_rest

theorem to_tokens_filled_token_data (d : DV) (v r : D)
    (hdvr : dvr_stable d v r) (hvr : vr_stable v r) :
    token_data (to_tokens_filled d v r false false none)
      (d.take (min d.length (min v.length r.length))) :=
  to_tokens_filled_token_data_aux d v r false false none 0 (by simp) (by simpa using hdvr)
    (by simpa using hvr)

-- `token_data` respects `++`: once the two heads match (same length, pointwise compatible),
-- the tails are an independent sub-obligation
theorem token_data_append (A B : Tok) (C D : DV) (hlen : A.length = C.length)
    (hAC : token_data A C) (hBD : token_data B D) :
    token_data (A ++ B) (C ++ D) := by
  induction A generalizing C with
  | nil =>
    cases C with
    | nil => simpa using hBD
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases C with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      cases x with
      | none =>
        simp only [token_data] at hAC
        simp only [List.cons_append, token_data]
        exact ih ys (by omega) hAC
      | some z =>
        simp only [token_data] at hAC
        simp only [List.cons_append, token_data]
        exact ⟨hAC.1, ih ys (by omega) hAC.2⟩

-- `token_data` holds trivially between two matching replicated runs, for any pair of values
-- (a `some`-run forces equality pointwise, but `replicate` duplicates the same value every time,
-- so it's just the one check `x = x`; a `none`-run never cares what the data side holds)
theorem token_data_replicate (k : Nat) (t : Option (BitVec 32)) (x : BitVec 32)
    (h : t = none ∨ t = some x) :
    token_data (List.replicate k t) (List.replicate k x) := by
  induction k with
  | zero => simp [token_data]
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ]
    rcases h with h | h
    · subst h; simp only [token_data]; exact ih
    · subst h; simp only [token_data]; exact ⟨trivial, ih⟩

-- the last element `token_data`-related lists agree on, if it's a real value at all
theorem token_data_getLastD (A : Tok) (C : DV) (hlen : A.length = C.length)
    (hAC : token_data A C) :
    A.getLastD none = none ∨ A.getLastD none = some (C.getLastD default) := by
  induction A generalizing C with
  | nil => left; rfl
  | cons x xs ih =>
    cases C with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      cases xs with
      | nil =>
        have hys : ys = [] := by
          cases ys with
          | nil => rfl
          | cons _ _ => simp at hlen
        subst hys
        cases x with
        | none => left; rfl
        | some z =>
          simp only [token_data] at hAC
          right
          simp [hAC.1]
      | cons x' xs' =>
        have hys : ys ≠ [] := by
          cases ys with
          | nil => simp at hlen
          | cons _ _ => simp
        have hgetA : (x :: x' :: xs').getLastD none = (x' :: xs').getLastD none :=
          getLastD_cons_right x (x' :: xs') (by simp) none
        have hgetC : (y :: ys).getLastD default = ys.getLastD default := by
          simp only [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hys]
        cases x with
        | none =>
          simp only [token_data] at hAC
          rw [hgetA, hgetC]
          exact ih ys (by omega) hAC
        | some z =>
          simp only [token_data] at hAC
          rw [hgetA, hgetC]
          exact ih ys (by omega) hAC.2

theorem token_data_stalled_token_filled (d : DV) (v r : D)
    (hdvr : dvr_stable d v r) (hvr : vr_stable v r) :
    token_data (token_to_stalled_token (to_tokens d v r) r)
      (d.take (min d.length (min v.length r.length)) ++
        List.replicate ((token_to_stalled_token (to_tokens d v r) r).length
            - min d.length (min v.length r.length))
          ((d.take (min d.length (min v.length r.length))).getLastD default)) := by
  set n := min d.length (min v.length r.length) with hn_def
  set T' := token_to_stalled_token (to_tokens d v r) r with hT'_def
  obtain ⟨tailLen, hT'⟩ := to_tokens_stalled_eq_filled d v r hvr
  have hfilled_data : token_data (to_tokens_filled d v r false false none) (d.take n) :=
    to_tokens_filled_token_data d v r hdvr hvr
  have hfilled_len : (to_tokens_filled d v r false false none).length = n :=
    to_tokens_filled_length d v r false false none
  have hdtake_len : (d.take n).length = n := by
    rw [List.length_take]; omega
  have hkey : ∀ (N TL NT : Nat), NT = N + TL → NT - N = TL := by
    intro N TL NT h; omega
  have htailLen_eq : T'.length - n = tailLen := by
    have hTlen : T'.length = n + tailLen := by
      rw [hT'_def, hT', List.length_append, List.length_replicate, hfilled_len]
    exact hkey n tailLen T'.length hTlen
  rw [htailLen_eq, hT'_def, hT']
  apply token_data_append _ _ _ _ (by rw [hfilled_len, hdtake_len]) hfilled_data
  rcases token_data_getLastD _ _ (by rw [hfilled_len, hdtake_len]) hfilled_data with h | h
  · rw [h]; exact token_data_replicate tailLen none ((d.take n).getLastD default) (Or.inl rfl)
  · rw [h]; exact token_data_replicate tailLen (some ((d.take n).getLastD default))
      ((d.take n).getLastD default) (Or.inr rfl)

def handshake_to_token_m (s : String := "") : StringModule (Named s (DV × D × D)) := -- (d, v, r)
  { inputs := [(↑"di", ⟨ Named s!"{s}.di" DV, λ s tt s' => s.1 <<: tt ∧ s'.1 = tt ∧ s'.2 = s.2 ∧ dvr_stable tt s.2.1 s.2.2⟩),
               (↑"vi", ⟨ Named s!"{s}.vi" D, λ s tt s' => s.2.1 <<: tt ∧ s'.2.1 = tt ∧ s'.1 = s.1 ∧ s'.2.2 = s.2.2 ∧ dvr_stable s.1 tt s.2.2 ∧ vr_stable tt s.2.2⟩)].toAssocList,
    outputs := [(↑"Do", ⟨ Named s!"{s}.Do" Tok, λ s tt s' => s = s' ∧ tt = to_tokens s.1 s.2.1 s.2.2⟩),
                (↑"ri", ⟨ Named s!"{s}.ri" D, λ s tt s' => s = s' ∧ tt = s.2.2 ⟩)].toAssocList
    internals := [λ s s' => s.2.2 <+: s'.2.2 ∧ dvr_stable s'.1 s'.2.1 s'.2.2 ∧ vr_stable s'.2.1 s'.2.2 ∧ s'.1 = s.1 ∧ s'.2.1 = s.2.1]
    init_state := λ s => s = default
  }

def token_to_handshake_m (s : String := "") : StringModule (Named s (Tok × D × DV)) := -- (Di , r, d)
  { inputs := [(↑"Di", ⟨ Named s!"{s}.Di" Tok, λ s tt s' => s.1 <<: tt ∧ s'.1 = tt ∧ s'.2.1 = s.2.1 ∧ s'.2.2 = s.2.2⟩),
               (↑"ro", ⟨ Named s!"{s}.ro" D, λ s tt s' => s.2.1 <<: tt ∧ s'.2.1 = tt ∧ s'.1 = s.1 ∧ s'.2.2 = s.2.2 ∧
                          dvr_stable s.2.2 (token_valid (token_to_stalled_token s.1 tt)) tt ∧
                          vr_stable (token_valid (token_to_stalled_token s.1 tt)) tt⟩)].toAssocList, -- vr_stable of outputed valid and the ready in the input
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
            (↑"vi", ⟨ Named s!"{s}.vi" D, λ s tt s' => s.2.1 <<: tt ∧ s'.2.1 = tt ∧ s'.1 = s.1 ∧ s'.2.2 = s.2.2 ∧ dvr_stable s.1 tt s.2.2 ∧ vr_stable tt s.2.2⟩),
            (↑"ro", ⟨ Named s!"{s}.ro" D, λ s tt s' => s.2.2 <<: tt ∧ s'.2.2 = tt ∧ s'.1 = s.1 ∧ s'.2.1 = s.2.1 ∧ dvr_stable s.1 s.2.1 tt ∧ vr_stable s.2.1 tt⟩)].toAssocList, -- Note : added to match the T2H rule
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

  dvr_stable i_d i_v i_r ∧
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
  s_bv_in = i_v.take minLen ++ List.replicate (s_bv_in.length - minLen) (true) ∧

  -- handshake-level v/r hold-state, independent of how short d currently is
  vr_stable i_v i_r ∧
  -- token-level valid/ready hold-state, independent of how short s_t_do currently is
  vr_stable (token_valid (token_to_stalled_token s_t_Di s_t_ro)) s_t_ro



#eval token_to_stalled_token [some 1, some 2] [true,true]
theorem refines_init : Module.refines_initial wire_top_m h2t_t2h_buf_m φ := by
  intro i hi
  obtain ⟨ d,v,r⟩ := i
  simp [wire_top_m, wire_m] at hi
  refine ⟨ ⟨⟨[], []⟩, ⟨[], []⟩, ⟨[],[],[]⟩, ⟨[],[],[]⟩⟩ ,?_, ?_⟩
  <;> obtain ⟨ rfl, rfl, rfl⟩ := hi
  · simp [h2t_t2h_buf_m, handshake_to_token_m, token_to_handshake_m, buffer_D_m, buffer_DV_m, default]
  · simp only [φ, show (default : DV) = [] from rfl, show (default : D) = [] from rfl,
      dvr_stable, vr_stable, to_tokens, token_to_stalled_token, token_valid, List.nil_prefix, and_true,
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
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := Hφ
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
                   True.intro, h3, h4, h5, h6, h7, h8, h9, h10, h11, heq, h13, h14, h15, h16, h17⟩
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
                trivial, h3, h4, rfl, rfl, h7, h8, ?_, ?_, ?_, rfl, ?_, hd_eq, hv_eq, h16, ?_⟩
              · rw [h8, hd_eq]; exact List.prefix_append _ _
              · rw [h10, hg_eq]
              · rw [hv_eq]; exact List.prefix_append _ _
              · rw [← hg_eq]; exact h13
              · rw [← hg_eq]; exact h17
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
            -- data (d) grew, v/r fixed: h17's token-level invariant for the new, longer Di
            have hgrow5 : vr_stable (token_valid (token_to_stalled_token Di_new s_t_ro)) s_t_ro := by
              rw [hDi_new_def, h7]
              exact vr_stable_round_trip_free mi_v s_h_r mi_d (by rw [h4]; exact h16)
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
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
              · exact h16
              · exact hgrow5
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
            have hdvr : dvr_stable s_h_d v s_h_r 0#32 := by rw [h2, h4]; exact he
            exact ⟨⟨⟨⟨ha', hb, rfl, rfl, hdvr, (by rw [h4]; exact hevr)⟩, rfl⟩, rfl⟩, rfl⟩
          · simp only [φ]
            rw [hminEq] at h5 h6 h14 h15
            rw [htake] at h6 h15
            exact ⟨(show dvr_stable mi_d mi_v mi_r by rw [hb]; exact he),
                   h2, True.intro, h4, h5, h6, h7, h8, h9, h10, h11, heq, h13, h14, h15,
                   (show vr_stable mi_v mi_r by rw [hb]; exact hevr), h17⟩
        · -- to_tokens changed: connect Do->Di to get Di_new, split directly on whether the
          -- stalled token itself changed (not on the length-based "capped" proxy)
          have hvv : i_v <<: mi_v := by rw [hb]; exact ha
          set Di_new := to_tokens mi_d mi_v s_h_r with hDi_new_def
          set minLen_new := min mi_d.length (min mi_v.length mi_r.length) with hminLen_new_def
          have hDi_mono : s_t_Di <+: Di_new := by
            rw [h12, hDi_new_def]
            exact to_tokens_mono mi_d mi_d i_v mi_v s_h_r s_h_r
              (List.prefix_refl _) (strict_prefix_is_prefix _ _ hvv) (List.prefix_refl _)
          by_cases hg_eq : token_to_stalled_token s_t_Di s_t_ro
              = token_to_stalled_token Di_new s_t_ro
          · -- 2.1: stalled token unchanged
            let almost_mid : h2t_t2h_buf_m_t := ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, mi_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩
            let mid1 : h2t_t2h_buf_m_t :=  ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, mi_v, s_h_r ⟩, ⟨ to_tokens s_h_d mi_v s_h_r, s_t_ro, s_t_do ⟩⟩
            let mid2 : h2t_t2h_buf_m_t :=  ⟨⟨ s_bv_in, take (min (length mi_d) (min (length mi_v) (length mi_r))) mi_v ⟩, ⟨ s_bd_in, take (min (length mi_d) (min (length mi_v) (length mi_r))) mi_d ⟩, ⟨ s_h_d, mi_v, s_h_r ⟩, ⟨ to_tokens s_h_d mi_v s_h_r, s_t_ro, s_t_do ⟩⟩
            have hDi_eq2 : to_tokens s_h_d mi_v s_h_r = Di_new := by rw [hDi_new_def, h2]
            -- needs: dvr_stable hold lemma (d constant / v true during hold)
            have hd_eq : s_t_do = mi_d.take minLen_new ++
                List.replicate (s_t_do.length - minLen_new)
                  ((mi_d.take minLen_new).getLastD default) := by
              set minLen_old0 := min mi_d.length (min i_v.length mi_r.length) with hminLen_old0_def
              have hvlen0 : i_v.length ≤ mi_v.length := (strict_prefix_is_prefix _ _ hvv).length_le
              by_cases hbneck : i_v.length ≤ min mi_d.length mi_r.length
              · -- hard case: v was the bottleneck -- not yet closed
                sorry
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
            refine ⟨almost_mid, mid2, ?_⟩
            dsimp [reducePortMapgetIO, almost_mid, mid2]
            refine ⟨?_, ?_, ?_⟩
            · -- init -> almost_mid : "vi" port update
              dsimp [Module.liftL, Module.liftR]
              have ha' : s_h_v <<: v := by rw [h3]; exact ha
              have hdvr : dvr_stable s_h_d v s_h_r 0#32 := by rw [h2, h4]; exact he
              exact ⟨⟨⟨⟨ha', hb, rfl, rfl, hdvr, (by rw [h4]; exact hevr)⟩, rfl⟩, rfl⟩, rfl⟩
            · -- steps :
              -- 1. internal rule that spikes h2t's Do output into t2h.Di (almost_mid -> mid1)
              -- 2. internal rule of valid buffer (mid1 -> ...)
              -- 3. internal rule of data buffer (... -> mid2)
              have hvlen : i_v.length ≤ mi_v.length := (strict_prefix_is_prefix _ _ hvv).length_le
              have hminLen_mono :
                  min mi_d.length (min i_v.length mi_r.length) ≤ minLen_new := by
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
              -- step 1 : almost_mid -> mid1 (Di connect)
              have step_1 : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _ _ List.mem_cons_self ?_ (existSR.done _)
                dsimp [Module.liftL, Module.liftR]
                refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                refine ⟨⟨⟨s_bv_in,s_bv_out⟩,⟨s_bd_in,s_bd_out⟩,⟨s_h_d,mi_v,s_h_r⟩,⟨s_t_Di,s_t_ro,s_t_do⟩⟩, Di_new, ?_, ?_⟩
                · exact ⟨⟨⟨⟨rfl, hDi_eq⟩, rfl⟩, rfl⟩, rfl⟩
                · exact ⟨⟨⟨⟨hstrict, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              -- step 2 : internal rule of valid buffer (releases bv_out up to mi_v.take minLen_new)
              have step_2 : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in, mi_v.take minLen_new ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _
                  (Module.liftL' (fun (s s' : D × D) => s.2 <+: s'.2 ∧ s'.2 <+: s.1 ∧ s'.1 = s.1))
                  ?_ ?_ (existSR.done _)
                · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
                · dsimp [Module.liftL']
                  have hbv_in_pre : mi_v.take minLen_new <+: s_bv_in := by
                    rw [hv_eq]; exact List.prefix_append _ _
                  repeat' first | exact hbv_out_pre | exact hbv_in_pre | rfl | constructor
              -- step 3 : internal rule of data buffer (releases bd_out up to mi_d.take minLen_new)
              have step_3 : existSR h2t_t2h_buf_m.internals
                  (⟨⟨ s_bv_in, mi_v.take minLen_new ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t)
                  (⟨⟨ s_bv_in, mi_v.take minLen_new ⟩, ⟨ s_bd_in, mi_d.take minLen_new ⟩, ⟨ s_h_d , mi_v , s_h_r ⟩, ⟨ Di_new, s_t_ro, s_t_do ⟩⟩ : h2t_t2h_buf_m_t) := by
                refine existSR.step _ _ _
                  (Module.liftR' (Module.liftL' (fun (s s' : DV × DV) => s.2 <+: s'.2 ∧ s'.2 <+: s.1 ∧ s'.1 = s.1)))
                  ?_ ?_ (existSR.done _)
                · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
                · dsimp [Module.liftR', Module.liftL']
                  have hbd_in_pre : mi_d.take minLen_new <+: s_bd_in := by
                    rw [h8, hd_eq]; exact List.prefix_append _ _
                  repeat' first | exact hbd_out_pre | exact hbd_in_pre | rfl | constructor
              rw [hDi_eq2]
              exact existSR_transitive _ _ _ _ step_1 (existSR_transitive _ _ _ _ step_2 step_3)
            · -- final state matches φ
              simp only [φ, hDi_eq2]
              refine ⟨(show dvr_stable mi_d mi_v mi_r by rw [hb]; exact he),
                h2, True.intro, h4, True.intro, True.intro, h7, h8, ?_, ?_, ?_, rfl, ?_, hd_eq, hv_eq,
                (show vr_stable mi_v mi_r by rw [hb]; exact hevr), ?_⟩
              · rw [h8, hd_eq]; exact List.prefix_append _ _
              · rw [h10, hg_eq]
              · rw [hv_eq]; exact List.prefix_append _ _
              · rw [← hg_eq]; exact h13
              · rw [← hg_eq]; exact h17
          · -- 2.2: stalled token changed
            let almost_mid : h2t_t2h_buf_m_t := ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, mi_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩
            let mid : h2t_t2h_buf_m_t :=  ⟨⟨ token_valid (token_to_stalled_token (to_tokens s_h_d mi_v s_h_r) s_t_ro), s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, mi_v, s_h_r ⟩, ⟨ to_tokens s_h_d mi_v s_h_r, s_t_ro, s_t_do_new ⟩⟩
            -- steps :
            -- 1.update tail D (h2t output D + t2h input D)
            -- 2.update bvi valid buffer (T2h output v and buffer input)
            -- 3.update do (T2h output do )
            -- 4. bdi input
            -- 5. each buffer update
            sorry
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
        obtain ⟨ha, hb, hc, hd, he, hevr⟩ := hi
        subst hc; subst hd
        have hrr : i_r <<: mi_r := by rw [hb]; exact ha
        have hrr' : s_h_r <+: mi_r := by rw [h4]; exact strict_prefix_is_prefix _ _ hrr
        have hsync : dvr_stable mi_d mi_v mi_r := by rw [hb]; exact he
        -- r grew: h16's new value (vr_stable mi_v mi_r) is given directly by wire_m's own
        -- "ro" input precondition, no new math needed
        have hsync_vr : vr_stable mi_v mi_r := by rw [hb]; exact hevr
        have hro_grow : s_t_ro <<: v := by rw [h7, h4]; exact ha
        have hprec0 : dvr_stable s_t_do (token_valid (token_to_stalled_token s_t_Di v)) v ∧
            vr_stable (token_valid (token_to_stalled_token s_t_Di v)) v := by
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
                    vr_stable s'.2.1 s'.2.2 ∧ s'.1 = s.1 ∧ s'.2.1 = s.2.1))))
                ?_ ?_ (existSR.done _)
              · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
              · dsimp [Module.liftR', Module.liftL']
                exact ⟨⟨⟨⟨hrr', hsync, hsync_vr, h2.symm, h3.symm⟩, rfl⟩, rfl⟩, rfl⟩
            · -- final state matches φ
              simp only [φ]
              rw [hminEq] at h5 h6 h14 h15
              refine ⟨hsync, trivial, trivial, trivial, h5, h6, trivial, h8, h9, ?_, h11, heq, ?_, h14, h15,
                hsync_vr, ?_⟩
              · rw [← hstall]; exact h10
              · rw [← hstall]; exact h13
              · rw [← hstall]
                have hlen : (token_valid (token_to_stalled_token s_t_Di s_t_ro)).length ≤ s_t_ro.length := by
                  simpa [token_valid] using token_to_stalled_token_length_le s_t_Di s_t_ro 0
                have hprefr : s_t_ro <+: mi_r := by rw [h7]; exact hrr'
                exact vr_stable_extend_r _ s_t_ro mi_r false false hlen hprefr h17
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
            -- r grew (Di fixed): h17's token-level invariant for the new, longer-released stall
            have hr_grow5 : vr_stable (token_valid (token_to_stalled_token s_t_Di mi_r)) mi_r := by
              rw [heq]
              exact vr_stable_round_trip_free mi_v mi_r mi_d hsync_vr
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
                      vr_stable s'.2.1 s'.2.2 ∧ s'.1 = s.1 ∧ s'.2.1 = s.2.1))))
                  ?_ ?_ (existSR.done _)
                · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
                · dsimp [Module.liftR', Module.liftL']
                  exact ⟨⟨⟨⟨hrr', hsync, hsync_vr, h2.symm, h3.symm⟩, rfl⟩, rfl⟩, rfl⟩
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
                hbv_pre_r, heq, hr_grow2, hd_eq_r, hv_eq_r, hsync_vr, hr_grow5⟩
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
          -- r grew past the old bottleneck (Di also recomputed): h17's token-level invariant
          -- TODO: closes via the generalized vr_stable_round_trip (drop length-match) once
          -- that theorem is finished in LICircuits_scratch.lean -- same general theorem as
          -- hgrow5 above, instantiated with (mi_d, mi_v, mi_r)
          have hgrow5 : vr_stable (token_valid (token_to_stalled_token Di_new mi_r)) mi_r := by
            rw [hDi_new_def]
            exact vr_stable_round_trip_free mi_v mi_r mi_d hsync_vr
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
                    vr_stable s'.2.1 s'.2.2 ∧ s'.1 = s.1 ∧ s'.2.1 = s.2.1))))
                ?_ ?_ (existSR.done _)
              · simp [h2t_t2h_buf_m, buffer_DV_m, buffer_D_m, handshake_to_token_m, token_to_handshake_m]
              · dsimp [Module.liftR', Module.liftL']
                exact ⟨⟨⟨⟨hrr', hsync, hsync_vr, h2.symm, h3.symm⟩, rfl⟩, rfl⟩, rfl⟩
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
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
            · exact hsync_vr
            · exact hgrow5
    · exfalso; exact PortMap.getIO_not_contained_false hi HContains
  · -- Output
    intro ident mid_i v hi
    by_cases HContains : wire_top_m.outputs.contains ident
    · obtain ⟨ i_d , i_v , i_r⟩ := init_i
      obtain ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩ := init_s
      simp [wire_top_m] at HContains
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := Hφ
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
          exact ⟨h1, h2, h3, h4, List.prefix_refl _, h6, h7, h8, htake_pre, h10, h11, h12, h13, h14, h15, h16, h17⟩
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
          exact ⟨h1, h2, h3, h4, h5, List.prefix_refl _, h7, h8, h9, h10, htake_pre_v, h12, h13, h14, h15, h16, h17⟩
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
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
    · exfalso; exact PortMap.getIO_not_contained_false hi HContains
  · -- Internal
    intro rule mid_i hr hstep
    simp [wire_top_m, wire_m] at hr

end Graphiti.LICircuits.Wire
