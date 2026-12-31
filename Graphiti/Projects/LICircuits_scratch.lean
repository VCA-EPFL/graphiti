import Graphiti.Projects.CombinationalStream

namespace Graphiti.LICircuits.Scratch

open Graphiti.CombModule

abbrev DV := List (BitVec 32)
abbrev Tok := List (Option (BitVec 32))

def to_tokens (d: DV) (v r: D)
              (v0: Bool:= false) (r0: Bool:= false): Tok :=
  match d, v, r   with
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | dh :: dt, vh :: vt, rh :: rt =>
    (if (¬vh ∨ (v0 ∧ ¬r0)) then none else some dh) :: to_tokens dt vt rt vh rh

def vr_stable (v r: D) (vstay : Bool := false ) (rstay: Bool := false): Prop:=
  match v, r with
  | [], _              => True
  | _, []              => True
  | v0 :: vs, r0 :: rs =>
      (vstay -> v0 = true) ∧  (rstay -> r0 = true) ∧
      (if (r0 == v0) then vr_stable vs rs false false
      else if (r0 = true ∧ v0 = false) then vr_stable vs rs false true
      else vr_stable vs rs true false)

-- strengthened version of `vr_stable`: instead of trivializing to `True` the moment either
-- list runs out, it keeps checking the one-step consequence of `vstay`/`rstay` against
-- whichever list is still nonempty
def vr_stable' (v r: D) (vstay : Bool := false ) (rstay: Bool := false): Prop:=
  match v, r with
  | [], []             => True
  | [], r0 :: rs       => (rstay -> r0 = true)
  | v0 :: vs, []       => (vstay -> v0 = true)
  | v0 :: vs, r0 :: rs =>
      (vstay -> v0 = true) ∧  (rstay -> r0 = true) ∧
      (if (r0 == v0) then vr_stable' vs rs false false
      else if (r0 = true ∧ v0 = false) then vr_stable' vs rs false true
      else vr_stable' vs rs true false)

-- `vr_stable'` implies `vr_stable`: it's a strictly stronger predicate, agreeing everywhere
-- both lists are nonempty and only ever adding extra constraints where one list runs out
theorem vr_stable'_imp_vr_stable (v r : D) (vstay rstay : Bool) :
    vr_stable' v r vstay rstay → vr_stable v r vstay rstay := by
  induction v generalizing r vstay rstay with
  | nil => intro _; simp [vr_stable]
  | cons v0 vs ih =>
    cases r with
    | nil => intro _; simp [vr_stable]
    | cons r0 rs =>
      intro h
      simp only [vr_stable'] at h
      obtain ⟨hv0, hr0, hrest⟩ := h
      simp only [vr_stable]
      refine ⟨hv0, hr0, ?_⟩
      split_ifs at hrest ⊢
      · exact ih rs false false hrest
      · exact ih rs false true hrest
      · exact ih rs true false hrest

def token_to_stalled_token (data : Tok) (ready : D) (c : Nat := 0) : Tok :=
  match data, ready with
  | [], _ => []
  | _, [] => []
  | x :: xs, r :: rs =>
    if (x.isNone && c≠0 ) then token_to_stalled_token  xs (r :: rs) (c-1)      -- skip
    else  x ::
          (if r || x.isNone then token_to_stalled_token xs  rs       (c)       -- advance
          else                   token_to_stalled_token (x :: xs) rs (c+1))    -- stall

def token_valid (s : Tok) : D := s.map Option.isSome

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
------------------------------------------------------------------------------------------ important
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

-- the degenerate case of a hold that consumes `v` and `r` entirely and in lockstep
-- (`hold_run v r = v.length = r.length`): `v` and `r` must be exactly `n` `true`s / `false`s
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
------------------------------------------------------------------------------- important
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

-- the main dichotomy theorem, indexed by `v.length` for strong induction: under `vr_stable`
-- and equal `v`/`r` lengths (with enough data), `to_tokens` followed by `token_to_stalled_token`
-- exactly reconstructs the validity pattern `v`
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

-- the main dichotomy theorem: under `vr_stable v r` with `v` and `r` the same length and
-- enough underlying data, `to_tokens` followed by `token_to_stalled_token` exactly
-- reconstructs the validity pattern `v`
theorem main_dichotomy (v r : D) (d : DV)
    (hvd : v.length ≤ d.length) (hvr : v.length = r.length) (hstable : vr_stable v r) :
    token_valid (token_to_stalled_token (to_tokens d v r) r) = v :=
  main_dichotomy_aux v.length v r d rfl hvd hvr hstable

theorem to_tokens_token_valid_round_trip (d : DV) (v r : D)
    (hd : v.length ≤ d.length) (hvr : v.length = r.length) (hstable : vr_stable v r) :
    v = token_valid (token_to_stalled_token (to_tokens d v r) r) := (main_dichotomy v r d hd hvr hstable).symm

-- the handshake-level hold-state (`vr_stable v r`) survives going through `to_tokens` and back
-- through `token_to_stalled_token`: since the round trip reconstructs `v` exactly (equal lengths,
-- enough data), the resulting token-level valid/ready pair is just `v`/`r` again, so it inherits
-- `vr_stable` for free from the hypothesis.
theorem vr_stable_round_trip (d : DV) (v r : D)
    (hvd : v.length ≤ d.length) (hvr : v.length = r.length) (hstable : vr_stable v r) :
    vr_stable (token_valid (token_to_stalled_token (to_tokens d v r) r)) r := by
  rw [main_dichotomy v r d hvd hvr hstable]
  exact hstable

----------------------------------------------------------------------------
-- round-trip 2: no length hypotheses at all, only agreement on the first
-- `n = min(v.length, d.length, r.length)` elements
----------------------------------------------------------------------------

-- `to_tokens`'s output length is bounded by each of its three input lengths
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

-- `to_tokens` only depends on the first `n` elements of `d, v, r`: truncating all three to
-- length `n` and running gives exactly the first `n` elements of the full run
theorem to_tokens_take (n : Nat) (d : DV) (v r : D) (cv cr : Bool)
    (hd : n ≤ d.length) (hv : n ≤ v.length) (hr : n ≤ r.length) :
    to_tokens (d.take n) (v.take n) (r.take n) cv cr = (to_tokens d v r cv cr).take n := by
  induction n generalizing d v r cv cr with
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
          show (if (¬vh ∨ (cv ∧ ¬cr)) then (none : Option (BitVec 32)) else some d0) ::
              to_tokens (dt.take n) (vt.take n) (rt.take n) vh rh
            = ((if (¬vh ∨ (cv ∧ ¬cr)) then (none : Option (BitVec 32)) else some d0) ::
                to_tokens dt vt rt vh rh).take (n + 1)
          rw [List.take_succ_cons]
          congr 1
          exact ih dt vt rt vh rh (by simpa using hd) (by simpa using hv) (by simpa using hr)

-- truncating both `v` and `r` to a common prefix length preserves `vr_stable`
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

-- every token `token_to_stalled_token` emits consumes exactly one `ready` element (skip consumes
-- none), so truncating `ready` to its first `n` elements gives exactly a prefix of the full run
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

-- `token_valid` (i.e. `List.map Option.isSome`) commutes with `List.take`
theorem token_valid_take (l : Tok) (n : Nat) :
    token_valid (l.take n) = (token_valid l).take n := by
  simp [token_valid, List.map_take]

theorem to_tokens_token_valid_round_trip2 (d : DV) (v r : D)
     (hstable : vr_stable v r) :
    List.take (List.min [v.length,d.length, r.length ] (by simp)) v = List.take (List.min [v.length,d.length, r.length ] (by simp)) (token_valid (token_to_stalled_token (to_tokens d v r) r) ):= by
  have hmin : List.min [v.length, d.length, r.length] (by simp) = min (min v.length d.length) r.length := rfl
  rw [hmin]
  set n := min (min v.length d.length) r.length with hn_def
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

----------------------------------------------------------------------------
-- round-trip 3: drop the length-matching hypothesis entirely (`vr_stable` conclusion only,
-- not exact reconstruction of `v`) — needed when `v`/`r` grow independently
----------------------------------------------------------------------------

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

----------------------------------------------------------------------------
-- `dvr_stable`: 3-way (data, valid, ready) hold invariant, ported over from
-- `LICircuits_wire.lean` so the data VALUE held during a stall can be pinned down here too
----------------------------------------------------------------------------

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

-- strengthened version of `dvr_stable`, mirroring `vr_stable'`: it never trivializes to `True`
-- just because `d` outlasts `v`/`r` (or `v` outlasts `r`, or `r` outlasts `v`) -- whichever of
-- `v`/`r` is still visible keeps constraining `d`'s/the other's hold behaviour, and once `d`
-- itself runs out it falls back to exactly `vr_stable'`
def dvr_stable' (d : DV) (v r: D) (d0 : BitVec 32:= 0) (vstay : Bool := false ) (rstay: Bool := false) : Prop:=
  match d, v, r with
  | [], _, _                     => vr_stable' v r vstay rstay
  | d1 :: ds, [], []             => (vstay -> d0 = d1)
  | d1 :: ds, [], r0 :: rs       => (vstay -> d0 = d1) ∧ (rstay -> r0 = true) ∧
                                    (if (vstay ∧ ¬r0) then dvr_stable' ds v rs d1 true false
                                    else True)
  | d1 :: ds, v0 :: vs, []       => (vstay -> d0 = d1) ∧ (vstay -> v0 = true)
  | d1 :: ds, v0 :: vs, r0 :: rs =>
      (vstay -> d0 = d1) ∧ (vstay -> v0 = true) ∧  (rstay -> r0 = true) ∧
      (if (r0 == v0) then dvr_stable' ds vs rs d1 false false  -- if there were any data it is transfered
      else if (r0 = true ∧ v0 = false) then dvr_stable' ds vs rs d1 false true
      else dvr_stable' ds vs rs d1 true false  -- r0 = false ∧ v0 = true
      )

-- `dvr_stable'` implies `vr_stable'` (dropping the `d`-pinning content entirely): unlike the
-- unprimed `dvr_stable`, this holds unconditionally -- `d` running out early no longer lets
-- the implication collapse vacuously, since the `d = []` case defers to `vr_stable'` itself
theorem dvr_stable'_imp_vr_stable' (d : DV) (v r : D) (d0 : BitVec 32) (vstay rstay : Bool) :
    dvr_stable' d v r d0 vstay rstay → vr_stable' v r vstay rstay := by
  induction d generalizing v r d0 vstay rstay with
  | nil => intro h; exact h
  | cons d1 ds ih =>
    intro h
    cases v with
    | nil =>
      cases r with
      | nil => simp [vr_stable']
      | cons r0 rs =>
        simp only [dvr_stable'] at h
        exact h.2.1
    | cons v0 vs =>
      cases r with
      | nil =>
        simp only [dvr_stable'] at h
        exact h.2
      | cons r0 rs =>
        simp only [dvr_stable'] at h
        obtain ⟨hv0, hr0, hrest⟩ := h.2
        simp only [vr_stable']
        refine ⟨hv0, hr0, ?_⟩
        split_ifs at hrest ⊢
        · exact ih vs rs d1 false false hrest
        · exact ih vs rs d1 false true hrest
        · exact ih vs rs d1 true false hrest

-- `dvr_stable'` implies plain `vr_stable`, by composing the two implications above
theorem dvr_stable'_imp_vr_stable (d : DV) (v r : D) (d0 : BitVec 32) (vstay rstay : Bool) :
    dvr_stable' d v r d0 vstay rstay → vr_stable v r vstay rstay :=
  fun h => vr_stable'_imp_vr_stable v r vstay rstay (dvr_stable'_imp_vr_stable' d v r d0 vstay rstay h)

-- `dvr_stable'` also implies the unprimed `dvr_stable`: it's purely a strengthening, never a
-- different/incomparable predicate -- every place `d`/`v`/`r` runs out early, `dvr_stable`
-- trivializes to `True` anyway, so the implication holds vacuously there, and the recursive
-- (`cons, cons, cons`) case matches term-for-term
theorem dvr_stable'_imp_dvr_stable (d : DV) (v r : D) (d0 : BitVec 32) (vstay rstay : Bool) :
    dvr_stable' d v r d0 vstay rstay → dvr_stable d v r d0 vstay rstay := by
  induction d generalizing v r d0 vstay rstay with
  | nil => intro _; simp [dvr_stable]
  | cons d1 ds ih =>
    intro h
    cases v with
    | nil => simp [dvr_stable]
    | cons v0 vs =>
      cases r with
      | nil => simp [dvr_stable]
      | cons r0 rs =>
        simp only [dvr_stable'] at h
        obtain ⟨hd0, hv0, hr0, hrest⟩ := h
        simp only [dvr_stable]
        refine ⟨hd0, hv0, hr0, ?_⟩
        split_ifs at hrest ⊢
        · exact ih vs rs d1 false false hrest
        · exact ih vs rs d1 false true hrest
        · exact ih vs rs d1 true false hrest

-- `token_data D d`: `D` (a `Tok`) and `d` (a `DV`) have equal length, and wherever `D` carries
-- a real value (`some x`), it agrees with `d`'s value at that position; `none` positions are
-- "don't care" about the real data value. Ported from `LICircuits_wire.lean`.
def token_data (D : Tok) (d : DV) : Prop :=
  match D, d with
  | [], []                 => True
  | [], _ :: _             => False
  | _ :: _, []             => False
  | none :: xs, _ :: ys    => token_data xs ys
  | some x :: xs, y :: ys  => x = y ∧ token_data xs ys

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

-- counterexample witness to the naive claim "S.take n = T" (T := to_tokens d v r,
-- S := token_to_stalled_token T r): `d`'s repeated-hold-value is fixed (1 = 1), satisfying
-- `dvr_stable`, not just `vr_stable` — yet `T` still has an internal `none` at position 1
-- (an unresolved artifact of `to_tokens`'s own recursion mid-hold), which `S` does NOT
-- reproduce there (`S` instead repeats `some 1`, since `token_to_stalled_token` SKIPS an
-- internal `none` from a resolving hold rather than filling it with the held value)
theorem counterexample_dvr_stable_holds :
    dvr_stable ([1, 1, 3, 4] : DV) [true, true, true, true] [false, true, true, true] := by
  simp [dvr_stable]

theorem counterexample_vr_stable_holds :
    vr_stable [true, true, true, true] ([false, true, true, true] : D) := by
  simp [vr_stable]

theorem counterexample_take_n_fails :
    token_to_stalled_token
        (to_tokens ([1, 1, 3, 4] : DV) [true, true, true, true] [false, true, true, true])
        [false, true, true, true]
    ≠ to_tokens ([1, 1, 3, 4] : DV) [true, true, true, true] [false, true, true, true] := by
  native_decide

----------------------------------------------------------------------------
-- exact-value (Tok-level) siblings of the hold_* lemmas: same shapes, but exposing the
-- actual stalled-token VALUE instead of just its `vr_stable` consequence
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

----------------------------------------------------------------------------
-- `to_tokens_filled`: the "stuttering-aware" model of what `token_to_stalled_token
-- (to_tokens d v r) r` actually produces (as opposed to `to_tokens d v r` itself, which has
-- genuine `none`s wherever the stalled token in fact repeats the last real value). A `none`
-- caused by `¬vh` (truly invalid) stays `none`; a `none` caused by a hold-continuation
-- (`v0 ∧ ¬r0`) is replaced by `last`, the most recent real value emitted.
----------------------------------------------------------------------------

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
-- important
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
-- important
theorem token_data_stalled_token_filled (d : DV) (v r : D) (minLen : Nat)
    (hminLen_def : minLen = min d.length (min v.length r.length))
    (hdvr' : dvr_stable' d v r) :
    token_data (token_to_stalled_token (to_tokens d v r) r)
      (d.take minLen ++
        List.replicate ((token_to_stalled_token (to_tokens d v r) r).length - minLen)
          ((d.take minLen).getLastD default)) := by
  have hdvr : dvr_stable d v r := dvr_stable'_imp_dvr_stable d v r 0 false false hdvr'
  have hvr : vr_stable v r := dvr_stable'_imp_vr_stable d v r 0 false false hdvr'
  set T' := token_to_stalled_token (to_tokens d v r) r with hT'_def
  obtain ⟨tailLen, hT'⟩ := to_tokens_stalled_eq_filled d v r hvr
  have hfilled_data : token_data (to_tokens_filled d v r false false none) (d.take minLen) := by
    rw [hminLen_def]; exact to_tokens_filled_token_data d v r hdvr hvr
  have hfilled_len : (to_tokens_filled d v r false false none).length = minLen := by
    rw [hminLen_def]; exact to_tokens_filled_length d v r false false none
  have hdtake_len : (d.take minLen).length = minLen := by
    rw [List.length_take]; omega
  have hkey : ∀ (N TL NT : Nat), NT = N + TL → NT - N = TL := by
    intro N TL NT h; omega
  have htailLen_eq : T'.length - minLen = tailLen := by
    have hTlen : T'.length = minLen + tailLen := by
      rw [hT'_def, hT', List.length_append, List.length_replicate, hfilled_len]
    exact hkey minLen tailLen T'.length hTlen
  rw [htailLen_eq, hT'_def, hT']
  apply token_data_append _ _ _ _ (by rw [hfilled_len, hdtake_len]) hfilled_data
  rcases token_data_getLastD _ _ (by rw [hfilled_len, hdtake_len]) hfilled_data with h | h
  · rw [h]; exact token_data_replicate tailLen none ((d.take minLen).getLastD default) (Or.inl rfl)
  · rw [h]; exact token_data_replicate tailLen (some ((d.take minLen).getLastD default))
      ((d.take minLen).getLastD default) (Or.inr rfl)

-- TODO: t2h's output (do, vo, ro) is itself `dvr_stable'`, given the input triple is.
-- Not reducible to the `dvr_stable'_imp_*` bridge lemmas: `token_data`'s "don't care at
-- `none`" freedom is harmless (`dvr_stable'` only ever constrains `d_out` where `v_out` is
-- true, and `token_data` already pins `d_out` exactly there), but `token_to_stalled_token`'s
-- recursion doesn't consume `d`/`v`/`r` one-for-one with `d_out`/`v_out` (it can skip/stall),
-- so there's no direct induction peeling matching heads off both sides. Needs a genuinely new
-- induction over `to_tokens`/`token_to_stalled_token`'s own recursion, bundling
-- `dvr_stable'`-preservation as an extra conjunct the same way `to_tokens_filled_token_data_aux`
-- bundles `token_data` -- see the "bundle, don't separate" discussion for `to_tokens_stalled_eq_filled`.
theorem t2h_output_dvr_stable'
    (d : DV) (v r : D) (d_out : DV) (v_out : D)
    (hdvr : dvr_stable' d v r)
    (hv_out : v_out = token_valid (token_to_stalled_token (to_tokens d v r) r))
    (hd_out : token_data (token_to_stalled_token (to_tokens d v r) r) d_out) :
    dvr_stable' d_out v_out r := by
  sorry

----------------------------------------------------------------------------
-- plus1_s delay-cut investigation
----------------------------------------------------------------------------

def someCount (l : Tok) : Nat := l.countP (·.isSome)

-- take elements of `l` until we've included `n` `some`s total, stopping
-- right after the `n`-th `some` (no trailing `none`s kept past it)
def takeUpToNthSome : Nat → Tok → Tok
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: (if x.isSome then takeUpToNthSome n xs else takeUpToNthSome (n + 1) xs)

def cutPair (vi vo : Tok) : Tok × Tok :=
  let n := min (someCount vi) (someCount vo)
  (takeUpToNthSome n vi, takeUpToNthSome n vo)

#eval cutPair
  [some (1 : BitVec 32), some 2, none, none, some 3, none]
  [some (2 : BitVec 32), none, none, some 3, none]


end Graphiti.LICircuits.Scratch
