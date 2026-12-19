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

-- `to_tokens` only depends on the first `n` elements of `d, v, r`: truncating all three to
-- length `n` and running gives exactly the first `n` elements of the full run
-- (ported from LICircuits_scratch.lean)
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

-- if growing `r` (ready) doesn't change the `min(d,v,r)` bottleneck, `to_tokens d v r`
-- itself doesn't change either: it only ever depends on the first `minLen` entries of `r`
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

-- every element `token_to_stalled_token` emits consumes exactly one `ready` element (a
-- `skip` consumes none), so the output can never be longer than `ready`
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

-- credit-conservation: a `skip` always needs banked credit from an earlier `stall`
-- (`#stall ≥ #skip`), so as long as `data` isn't longer than `ready` can cover (given the
-- starting credit `c`), the output is never *shorter* than `data`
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

-- Direction B: if growing `r` (ready) actually changes `to_tokens d v r`, the resulting
-- stalled token must also change -- equivalently, the stalled token staying the same
-- forces `to_tokens` to have stayed the same too.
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
        · sorry -- genuinely grows: needs an internal step + the token_valid/to_tokens monotonicity
                 -- argument that's also unresolved (as a `sorry`) in the real file (see report)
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
        · sorry -- genuinely grows: same unresolved monotonicity gap as the di case
      · -- ro input: needs an internal existSR.step of h2t's own "ri" output rule
        -- (its only way to advance s_h_r) interleaved with t2h's "ro" input step,
        -- so that s_t_ro and s_h_r both land on the new value and φ's h4 is preserved.
        -- The real (unbuffered) file hits the exact same gap at LICircuits.lean:1017/1020
        -- ("we have 1 more rule for ready") and also leaves it as a `sorry` there.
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
        refine ⟨ ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩,
                 ⟨⟨ s_bv_in, s_bv_out ⟩, ⟨ s_bd_in, s_bd_out ⟩, ⟨ s_h_d, s_h_v, s_h_r ⟩, ⟨ s_t_Di, s_t_ro, s_t_do ⟩⟩, ?_⟩
        refine ⟨existSR.done _, ?_, ?_⟩
        · dsimp [reducePortMapgetIO, Module.liftL, Module.liftR]
          rw [hv, h5]
          have h9' : i_d.take (min i_d.length (min i_v.length i_r.length)) <+: s_bd_in := h5 ▸ h9
          and_intros <;> first | rfl | exact h9' | exact List.prefix_refl _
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
          have h11' : i_v.take (min i_d.length (min i_v.length i_r.length)) <+: s_bv_in := h6 ▸ h11
          and_intros <;> first | rfl | exact h11' | exact List.prefix_refl _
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
