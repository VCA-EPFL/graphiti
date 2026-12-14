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


end Graphiti.LICircuits.Scratch
