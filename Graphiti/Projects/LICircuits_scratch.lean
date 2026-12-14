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
------------------------------------------------------------------------------------------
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
