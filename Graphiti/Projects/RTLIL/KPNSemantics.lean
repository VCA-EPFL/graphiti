/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Core.Graph.Module
import Graphiti.Core.Trace
import Graphiti.Projects.RTLIL.Cells
import Graphiti.Projects.RTLIL.StreamSemantics

/-!
# Layer 2: Token-per-Cycle KPN Semantics for Single-Clock RTLIL

Lifts the pure RTLIL cell specifications from `Cells.lean` into operational
Graphiti `Module`s (following `Graphiti.Core.Dataflow.Component`), where the
`t`-th token sent on a wire is its value on clock cycle `t`.

- Combinational cells buffer each input in a FIFO queue and emit one output
  token per cycle.
- Synchronous registers preload their cycle-0 output so feedback loops through
  registers execute without deadlock, while unclocked combinational loops
  deadlock automatically.
- Includes Bridge 1: connecting operational `Trace` executions to Layer 1
  (`StreamSemantics`) cycle-indexed signals `Nat → α`.
-/

open Batteries (AssocList)

namespace Graphiti.RTLIL.KPN

/-! ## Generic Cell-to-KPN-Module Liftings (Yosys Port Names) -/

/-- Constant source: emits `v` on `"Y"` any number of times. -/
@[drunfold] def const {Y : Type} (v : Y) : StringModule Unit where
  inputs := ∅
  outputs := [(↑"Y", ⟨Y, fun s tok s' => s' = s ∧ tok = v⟩)].toAssocList
  init_state := fun _ => True

/-- Wire / FIFO identity (`"A"` → `"Y"`). -/
@[drunfold] def wire {A : Type} : StringModule (List A) where
  inputs := [(↑"A", ⟨A, fun q a q' => q' = q.concat a⟩)].toAssocList
  outputs := [(↑"Y", ⟨A, fun q a q' => q = a :: q'⟩)].toAssocList
  init_state := fun q => q = []

/-- 2-way fanout fork (`"A"` → `"Y1"`, `"Y2"`). -/
@[drunfold] def fork2 {A : Type} : StringModule (List A × List A) where
  inputs := [(↑"A", ⟨A, fun (q1, q2) a (q1', q2') =>
                q1' = q1.concat a ∧ q2' = q2.concat a⟩)].toAssocList
  outputs := [(↑"Y1", ⟨A, fun (q1, q2) a (q1', q2') => q1 = a :: q1' ∧ q2' = q2⟩),
              (↑"Y2", ⟨A, fun (q1, q2) a (q1', q2') => q2 = a :: q2' ∧ q1' = q1⟩)].toAssocList
  init_state := fun s => s = ([], [])

/-- Sink (absorbs unused output tokens). -/
@[drunfold] def sink {A : Type} : StringModule Unit where
  inputs := [(↑"A", ⟨A, fun s _ s' => s' = s⟩)].toAssocList
  outputs := ∅
  init_state := fun _ => True

/-- Unary combinational cell (`"A"` → `"Y"`). -/
@[drunfold] def comb1 {A Y : Type} (f : A → Y) : StringModule (List A) where
  inputs := [(↑"A", ⟨A, fun q a q' => q' = q.concat a⟩)].toAssocList
  outputs := [(↑"Y", ⟨Y, fun q y q' => ∃ a, q = a :: q' ∧ y = f a⟩)].toAssocList
  init_state := fun q => q = []

/-- Binary combinational cell (`"A"`, `"B"` → `"Y"`). -/
@[drunfold] def comb2 {A B Y : Type} (f : A → B → Y) : StringModule (List A × List B) where
  inputs := [(↑"A", ⟨A, fun (qa, qb) a (qa', qb') => qa' = qa.concat a ∧ qb' = qb⟩),
             (↑"B", ⟨B, fun (qa, qb) b (qa', qb') => qb' = qb.concat b ∧ qa' = qa⟩)].toAssocList
  outputs := [(↑"Y", ⟨Y, fun (qa, qb) y (qa', qb') =>
                ∃ a b, qa = a :: qa' ∧ qb = b :: qb' ∧ y = f a b⟩)].toAssocList
  init_state := fun s => s = ([], [])

/-- Ternary combinational cell (`"A"`, `"B"`, `"S"` → `"Y"`). -/
@[drunfold] def comb3 {A B C Y : Type} (f : A → B → C → Y) :
    StringModule (List A × List B × List C) where
  inputs := [(↑"A", ⟨A, fun (qa, qb, qc) a (qa', qb', qc') =>
                qa' = qa.concat a ∧ qb' = qb ∧ qc' = qc⟩),
             (↑"B", ⟨B, fun (qa, qb, qc) b (qa', qb', qc') =>
                qa' = qa ∧ qb' = qb.concat b ∧ qc' = qc⟩),
             (↑"S", ⟨C, fun (qa, qb, qc) c (qa', qb', qc') =>
                qa' = qa ∧ qb' = qb ∧ qc' = qc.concat c⟩)].toAssocList
  outputs := [(↑"Y", ⟨Y, fun (qa, qb, qc) y (qa', qb', qc') =>
                ∃ a b c, qa = a :: qa' ∧ qb = b :: qb' ∧ qc = c :: qc' ∧ y = f a b c⟩)].toAssocList
  init_state := fun s => s = ([], [], [])

/-- Internal KPN state of a 1-input Moore register:
    `cur` is the latest computed register state, `outQ` holds ready outputs
    (preloaded with cycle 0), and `inQ` buffers incoming next-cycle inputs. -/
structure Reg1State (S I O : Type) where
  cur  : S
  outQ : List O
  inQ  : List I

/-- 1-input synchronous register (`"D"` → `"Q"`, e.g., `$ff`/`$dff`). -/
@[drunfold] def reg1 {S I O : Type} (spec : RegSpec S I O) : StringModule (Reg1State S I O) where
  inputs := [(↑"D", ⟨I, fun s d s' => s' = { s with inQ := s.inQ.concat d }⟩)].toAssocList
  outputs := [(↑"Q", ⟨O, fun s o s' => ∃ rest, s.outQ = o :: rest ∧ s' = { s with outQ := rest }⟩)].toAssocList
  internals := [fun s s' =>
    ∃ d rest, s.inQ = d :: rest ∧
      let cur' := spec.next s.cur d
      s' = { cur := cur', outQ := s.outQ.concat (spec.out cur'), inQ := rest }]
  init_state := fun s => spec.init s.cur ∧ s.outQ = [spec.out s.cur] ∧ s.inQ = []

/-- Internal KPN state of a 2-input Moore register. -/
structure Reg2State (S I₁ I₂ O : Type) where
  cur  : S
  outQ : List O
  in1Q : List I₁
  in2Q : List I₂

/-- 2-input synchronous register (`"D"`, `p₂` → `"Q"`, e.g., `$dffe`, `$sdff`). -/
@[drunfold] def reg2 {S I₁ I₂ O : Type} (p₂ : String) (spec : RegSpec S (I₁ × I₂) O) :
    StringModule (Reg2State S I₁ I₂ O) where
  inputs := [(↑"D", ⟨I₁, fun s d s' => s' = { s with in1Q := s.in1Q.concat d }⟩),
             (↑p₂,  ⟨I₂, fun s x s' => s' = { s with in2Q := s.in2Q.concat x }⟩)].toAssocList
  outputs := [(↑"Q", ⟨O, fun s o s' => ∃ rest, s.outQ = o :: rest ∧ s' = { s with outQ := rest }⟩)].toAssocList
  internals := [fun s s' =>
    ∃ d x r1 r2, s.in1Q = d :: r1 ∧ s.in2Q = x :: r2 ∧
      let cur' := spec.next s.cur (d, x)
      s' = { cur := cur', outQ := s.outQ.concat (spec.out cur'), in1Q := r1, in2Q := r2 }]
  init_state := fun s =>
    spec.init s.cur ∧ s.outQ = [spec.out s.cur] ∧ s.in1Q = [] ∧ s.in2Q = []

/-- Internal KPN state of a 3-input Moore register (`"D"`, `"EN"`, `"SRST"` → `"Q"`). -/
structure Reg3State (S I₁ I₂ I₃ O : Type) where
  cur  : S
  outQ : List O
  in1Q : List I₁
  in2Q : List I₂
  in3Q : List I₃

/-- 3-input synchronous register (`"D"`, `"EN"`, `"SRST"` → `"Q"`, e.g., `$sdffe`, `$sdffce`). -/
@[drunfold] def reg3 {S I₁ I₂ I₃ O : Type} (spec : RegSpec S (I₁ × I₂ × I₃) O) :
    StringModule (Reg3State S I₁ I₂ I₃ O) where
  inputs := [(↑"D",    ⟨I₁, fun s d s' => s' = { s with in1Q := s.in1Q.concat d }⟩),
             (↑"EN",   ⟨I₂, fun s e s' => s' = { s with in2Q := s.in2Q.concat e }⟩),
             (↑"SRST", ⟨I₃, fun s r s' => s' = { s with in3Q := s.in3Q.concat r }⟩)].toAssocList
  outputs := [(↑"Q", ⟨O, fun s o s' => ∃ rest, s.outQ = o :: rest ∧ s' = { s with outQ := rest }⟩)].toAssocList
  internals := [fun s s' =>
    ∃ d e r r1 r2 r3, s.in1Q = d :: r1 ∧ s.in2Q = e :: r2 ∧ s.in3Q = r :: r3 ∧
      let cur' := spec.next s.cur (d, e, r)
      s' = { cur := cur', outQ := s.outQ.concat (spec.out cur'),
             in1Q := r1, in2Q := r2, in3Q := r3 }]
  init_state := fun s =>
    spec.init s.cur ∧ s.outQ = [spec.out s.cur] ∧ s.in1Q = [] ∧ s.in2Q = [] ∧ s.in3Q = []

/-! ## Concrete Yosys RTLIL Cell Modules (Layer 2) -/

@[drunfold] def not_cell (aSigned : Bool) (wA wY : Nat) := comb1 (evalNot aSigned (wA := wA) wY)
@[drunfold] def add_cell (aS bS : Bool) (wA wB wY : Nat) := comb2 (evalAdd aS bS (wA := wA) (wB := wB) wY)
@[drunfold] def sub_cell (aS bS : Bool) (wA wB wY : Nat) := comb2 (evalSub aS bS (wA := wA) (wB := wB) wY)
@[drunfold] def and_cell (aS bS : Bool) (wA wB wY : Nat) := comb2 (evalAnd aS bS (wA := wA) (wB := wB) wY)
@[drunfold] def mux_cell (w : Nat) := comb3 (evalMux (w := w))
@[drunfold] def ff_cell (w : Nat) (init : BitVec w → Prop := fun _ => True) := reg1 (ffSpec w init)
@[drunfold] def dffe_cell (w : Nat) (enPol : Bool := true) (init : BitVec w → Prop := fun _ => True) :=
  reg2 "EN" (dffeSpec w enPol init)
@[drunfold] def sdff_cell (w : Nat) (srstVal : BitVec w) (srstPol : Bool := true)
    (init : BitVec w → Prop := fun _ => True) :=
  reg2 "SRST" (sdffSpec w srstVal srstPol init)
@[drunfold] def sdffe_cell (w : Nat) (srstVal : BitVec w) (srstPol enPol : Bool := true)
    (init : BitVec w → Prop := fun _ => True) :=
  reg3 (sdffeSpec w srstVal srstPol enPol init)

/-- KPN synchronous-read 1W1R memory cell (bundled input token per cycle, reusing `reg1`
    so Bridge 1 `reg1_init_trace_sound` applies directly). -/
@[drunfold] def ram_sync_rd_cell {aw w : Nat} (spec : MemSpec aw w)
    (transparent : Bool := false) (rdInit : BitVec w → Prop := fun _ => True) :=
  reg1 (ramSyncReadSpec spec transparent rdInit)

/-! ## Bridge 1: Relating Operational KPN Traces to Layer 1 Signals -/

/-- A finite list `l` matches the prefix of a Layer 1 cycle signal `sig : Nat → α`. -/
def PrefixOf {α : Type} (l : List α) (sig : Stream.Signal α) : Prop :=
  ∀ (i : Nat) (hi : i < l.length), l[i] = sig i

/-- Deterministic cycle-by-cycle rollout of a Moore register given an initial state
    and a Layer 1 input signal. -/
def rollout {S I O : Type} (spec : RegSpec S I O) (s₀ : S) (inp : Stream.Signal I) :
    Nat → S
  | 0 => s₀
  | t + 1 => spec.next (rollout spec s₀ inp t) (inp t)

/-- `rollout` satisfies the Layer 1 `Stream.reg1` validity predicate whenever `spec.init s₀`. -/
theorem rollout_syncValid {S I O : Type} (spec : RegSpec S I O) (s₀ : S) (inp : Stream.Signal I)
    (hinit : spec.init s₀) :
    Stream.syncValid (Stream.reg1 spec) (rollout spec s₀ inp, inp) := by
  simp [Stream.syncValid, Stream.reg1, rollout, hinit]

/-- Conversely, every Layer 1 valid state of `Stream.reg1` equals `rollout` from its cycle-0 state. -/
theorem syncValid_eq_rollout {S I O : Type} (spec : RegSpec S I O)
    (st : Stream.Signal S) (inp : Stream.Signal I)
    (hv : Stream.syncValid (Stream.reg1 spec) (st, inp)) (t : Nat) :
    st t = rollout spec (st 0) inp t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hstep : st (t + 1) = spec.next (st t) (inp t) := hv.1.2 t
    simp [rollout, hstep, ih]

/-- Extract the typed input history on port `p` from a Graphiti `Trace`. -/
def traceInputs {A : Type} (p : InternalPort String) (tr : Trace String) (l : List A) : Prop :=
  match tr with
  | [] => l = []
  | .input q ⟨T, v⟩ :: rest =>
    if q = p then ∃ h : T = A, ∃ l', l = h.mp v :: l' ∧ traceInputs p rest l'
    else traceInputs p rest l
  | .output _ _ :: rest => traceInputs p rest l

/-- Extract the typed output history on port `p` from a Graphiti `Trace`. -/
def traceOutputs {A : Type} (p : InternalPort String) (tr : Trace String) (l : List A) : Prop :=
  match tr with
  | [] => l = []
  | .output q ⟨T, v⟩ :: rest =>
    if q = p then ∃ h : T = A, ∃ l', l = h.mp v :: l' ∧ traceOutputs p rest l'
    else traceOutputs p rest l
  | .input _ _ :: rest => traceOutputs p rest l

private theorem single_port_getIO_eq {S : Type _} (name : String) (r : RelIO S) :
    PortMap.getIO [((↑name : InternalPort String), r)].toAssocList ↑name = r := by
  simp [PortMap.getIO, AssocList.find?, -AssocList.find?_eq]

private theorem single_port_getIO_ne {S : Type _} (name : String) (r : RelIO S)
    {p : InternalPort String} (h : p ≠ ↑name) :
    PortMap.getIO [((↑name : InternalPort String), r)].toAssocList p = ⟨PUnit, fun _ _ _ => False⟩ := by
  have hbeq : ((↑name : InternalPort String) == p) = false := beq_false_of_ne (Ne.symm h)
  simp [PortMap.getIO, AssocList.find?, hbeq, -AssocList.find?_eq]

/-- Bridge 1 for unary combinational cells: along any KPN execution of `comb1 f`,
    the emitted output list is the map of a prefix of the input list, hence matches
    the Layer 1 output signal `fun t => f (inp t)`. -/
theorem comb1_trace_sound {A Y : Type} (f : A → Y)
    {tr : Trace String} {st st' : Module.State String (List A)}
    (hstar : @star _ _ (Module.state_transition (comb1 f)) st tr st')
    (hmod : st.module = comb1 f) :
    ∀ {inHist : List A} {yHist : List Y},
      (∀ (i : Nat) (hi : i < yHist.length), ∃ (h' : i < inHist.length), yHist[i] = f inHist[i]) →
      inHist = (List.take yHist.length inHist) ++ st.state →
      yHist.length ≤ inHist.length →
      ∀ {trIn : List A} {trOut : List Y},
        traceInputs ↑"A" tr trIn →
        traceOutputs ↑"Y" tr trOut →
        ∀ (i : Nat) (hi : i < (yHist ++ trOut).length),
          ∃ (h' : i < (inHist ++ trIn).length), (yHist ++ trOut)[i] = f (inHist ++ trIn)[i] := by
  induction hstar with
  | refl s =>
    intro inHist yHist hmatch _ _ trIn trOut hIn hOut
    simp [traceInputs, traceOutputs] at hIn hOut
    subst hIn hOut
    simpa using hmatch
  | step s1 s2 s3 e1 e2 hstep hrest ih =>
    intro inHist yHist hmatch hinv hle trIn trOut hIn hOut
    obtain ⟨s1_st, s1_mod⟩ := s1
    dsimp at hmod hinv
    subst hmod
    have hmod2 : s2.module = comb1 f := Module.step_preserve_mod _ hstep
    cases hstep with
    | @input ident s2' v v' hrule hv' =>
      by_cases hp : ident = ↑"A"
      · subst hp
        have hget : ({ state := s1_st, module := comb1 f } : Module.State String (List A)).module.inputs.getIO ↑"A" =
            ⟨A, fun q a q' => q' = q.concat a⟩ := single_port_getIO_eq "A" _
        revert v hrule hv'
        rw [hget]
        intro v hrule hv'
        dsimp at hrule
        subst hv'
        simp [traceInputs, traceOutputs] at hIn hOut
        obtain ⟨trIn', rfl, hIn'⟩ := hIn
        have hstep_match :
            ∀ (i : Nat) (hi : i < yHist.length),
              ∃ (h' : i < (inHist ++ [v]).length), yHist[i] = f (inHist ++ [v])[i] := by
          intro i hi
          obtain ⟨h', heq⟩ := hmatch i hi
          refine ⟨by grind, ?_⟩
          grind
        have hinv' : inHist ++ [v] = List.take yHist.length (inHist ++ [v]) ++ s2' := by
          rw [hrule, List.concat_eq_append, List.take_append_of_le_length hle]
          rw [← List.append_assoc, ← hinv]
        have := ih hmod2 hstep_match hinv' (by grind) hIn' hOut
        simpa [List.append_assoc] using this
      · exfalso
        have hget : ({ state := s1_st, module := comb1 f } : Module.State String (List A)).module.inputs.getIO ident =
            ⟨PUnit, fun _ _ _ => False⟩ := single_port_getIO_ne "A" _ hp
        clear hv'
        revert v hrule
        rw [hget]
        simp
    | @output ident s2' v v' hrule hv' =>
      by_cases hp : ident = ↑"Y"
      · subst hp
        have hget : ({ state := s1_st, module := comb1 f } : Module.State String (List A)).module.outputs.getIO ↑"Y" =
            ⟨Y, fun q y q' => ∃ a, q = a :: q' ∧ y = f a⟩ := single_port_getIO_eq "Y" _
        revert v hrule hv'
        rw [hget]
        intro v hrule hv'
        dsimp at hrule
        obtain ⟨a, hst1, rfl⟩ := hrule
        subst hv'
        simp [traceInputs, traceOutputs] at hIn hOut
        obtain ⟨trOut', rfl, hOut'⟩ := hOut
        have hlen_lt : yHist.length < inHist.length := by
          have := congrArg List.length hinv
          rw [hst1] at this
          grind
        have h_at : inHist[yHist.length]'hlen_lt = a := by
          have h1 : inHist[yHist.length]'hlen_lt =
              (List.take yHist.length inHist ++ a :: s2')[yHist.length]'(by simp [← hst1, ← hinv, hlen_lt]) := by
            simp [← hst1, ← hinv]
          rw [List.getElem_append_right (by grind)] at h1
          simpa [List.length_take, Nat.min_eq_left hle] using h1
        have hstep_match :
            ∀ (i : Nat) (hi : i < (yHist ++ [f a]).length),
              ∃ (h' : i < inHist.length), (yHist ++ [f a])[i] = f inHist[i] := by
          intro i hi
          by_cases hilt : i < yHist.length
          · obtain ⟨h', heq⟩ := hmatch i hilt
            refine ⟨h', ?_⟩
            grind
          · have hieq : i = yHist.length := by grind
            subst hieq
            refine ⟨hlen_lt, ?_⟩
            grind
        have hinv' : inHist = List.take (yHist ++ [f a]).length inHist ++ s2' := by
          have htake : List.take (yHist.length + 1) inHist = List.take yHist.length inHist ++ [a] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hlen_lt, Option.toList_some, h_at]
          simp [htake, ← List.append_assoc]
          have h2 : inHist = List.take yHist.length inHist ++ (a :: s2') := by simpa [hst1] using hinv
          simpa [List.append_assoc] using h2
        have := ih hmod2 hstep_match hinv' (by grind) hIn hOut'
        simpa [List.append_assoc] using this
      · exfalso
        have hget : ({ state := s1_st, module := comb1 f } : Module.State String (List A)).module.outputs.getIO ident =
            ⟨PUnit, fun _ _ _ => False⟩ := single_port_getIO_ne "Y" _ hp
        clear hv'
        revert v hrule
        rw [hget]
        simp
    | internal hr _ =>
      simp [comb1] at hr

/-- Bridge 1 for Moore registers (`reg1`): along any KPN execution starting from `s₀`,
    every emitted output token `trOut[i]` equals `spec.out (rollout spec s₀ inp i)`
    for any Layer 1 signal `inp` extending the received input tokens `trIn`. -/
theorem reg1_trace_sound {S I O : Type} (spec : RegSpec S I O) (s₀ : S) (inp : Stream.Signal I)
    {tr : Trace String} {st st' : Module.State String (Reg1State S I O)}
    (hstar : @star _ _ (Module.state_transition (reg1 spec)) st tr st')
    (hmod : st.module = reg1 spec) :
    ∀ {k : Nat} {yHist : List O},
      st.state.cur = rollout spec s₀ inp k →
      yHist ++ st.state.outQ = (List.range (k + 1)).map (fun t => spec.out (rollout spec s₀ inp t)) →
      (∀ (j : Nat) (hj : j < st.state.inQ.length), st.state.inQ[j] = inp (k + j)) →
      ∀ {trIn : List I} {trOut : List O},
        traceInputs ↑"D" tr trIn →
        traceOutputs ↑"Q" tr trOut →
        (∀ (j : Nat) (hj : j < trIn.length), trIn[j] = inp (k + st.state.inQ.length + j)) →
        PrefixOf (yHist ++ trOut) (fun t => spec.out (rollout spec s₀ inp t)) := by
  induction hstar with
  | refl s =>
    intro k yHist _ hq _ trIn trOut hIn hOut _
    simp [traceInputs, traceOutputs] at hIn hOut
    subst hIn hOut
    intro i hi
    have hi' : i < (yHist ++ s.state.outQ).length := by grind
    have h1 : (yHist ++ [])[i]'hi = (yHist ++ s.state.outQ)[i]'hi' := by grind
    rw [h1]
    simp [hq]
  | step s1 s2 s3 e1 e2 hstep hrest ih =>
    intro k yHist hcur hq hinq trIn trOut hIn hOut htrin
    obtain ⟨s1_st, s1_mod⟩ := s1
    dsimp at hmod hcur hq hinq htrin
    subst hmod
    have hmod2 : s2.module = reg1 spec := Module.step_preserve_mod _ hstep
    cases hstep with
    | @input ident s2' v v' hrule hv' =>
      by_cases hp : ident = ↑"D"
      · subst hp
        have hget : ({ state := s1_st, module := reg1 spec } : Module.State String (Reg1State S I O)).module.inputs.getIO ↑"D" =
            ⟨I, fun s d s' => s' = { s with inQ := s.inQ.concat d }⟩ := single_port_getIO_eq "D" _
        revert v hrule hv'
        rw [hget]
        intro v hrule hv'
        dsimp at hrule
        subst hv' hrule
        simp [traceInputs, traceOutputs] at hIn hOut
        obtain ⟨trIn', rfl, hIn'⟩ := hIn
        have hinq' : ∀ (j : Nat) (hj : j < (s1_st.inQ.concat v).length),
            (s1_st.inQ.concat v)[j] = inp (k + j) := by
          intro j hj
          simp only [List.concat_eq_append] at hj ⊢
          by_cases hlt : j < s1_st.inQ.length
          · grind
          · have hjeq : j = s1_st.inQ.length := by grind
            subst hjeq
            have h0 := htrin 0 (by simp)
            grind
        have htrin' : ∀ (j : Nat) (hj : j < trIn'.length),
            trIn'[j] = inp (k + (s1_st.inQ.concat v).length + j) := by
          intro j hj
          have h1 := htrin (j + 1) (by grind)
          simp only [List.concat_eq_append, List.length_append, List.length_singleton]
          have heq : k + (s1_st.inQ.length + 1) + j = k + s1_st.inQ.length + (j + 1) := by omega
          grind
        apply ih hmod2 hcur hq hinq' hIn' hOut htrin'
      · exfalso
        have hget : ({ state := s1_st, module := reg1 spec } : Module.State String (Reg1State S I O)).module.inputs.getIO ident =
            ⟨PUnit, fun _ _ _ => False⟩ := single_port_getIO_ne "D" _ hp
        clear hv'
        revert v hrule
        rw [hget]
        simp
    | @output ident s2' v v' hrule hv' =>
      by_cases hp : ident = ↑"Q"
      · subst hp
        have hget : ({ state := s1_st, module := reg1 spec } : Module.State String (Reg1State S I O)).module.outputs.getIO ↑"Q" =
            ⟨O, fun s o s' => ∃ rest, s.outQ = o :: rest ∧ s' = { s with outQ := rest }⟩ := single_port_getIO_eq "Q" _
        revert v hrule hv'
        rw [hget]
        intro v hrule hv'
        dsimp at hrule
        obtain ⟨rest, hout, rfl⟩ := hrule
        subst hv'
        simp [traceInputs, traceOutputs] at hIn hOut
        obtain ⟨trOut', rfl, hOut'⟩ := hOut
        have hq' : (yHist ++ [v]) ++ rest =
            (List.range (k + 1)).map (fun t => spec.out (rollout spec s₀ inp t)) := by
          simpa [List.append_assoc, hout] using hq
        have := ih hmod2 hcur hq' hinq hIn hOut' htrin
        simpa [List.append_assoc] using this
      · exfalso
        have hget : ({ state := s1_st, module := reg1 spec } : Module.State String (Reg1State S I O)).module.outputs.getIO ident =
            ⟨PUnit, fun _ _ _ => False⟩ := single_port_getIO_ne "Q" _ hp
        clear hv'
        revert v hrule
        rw [hget]
        simp
    | @internal r s2' hr hrule =>
      simp [reg1] at hr
      subst hr
      obtain ⟨d, rest, hin1, rfl⟩ := hrule
      dsimp at hin1
      have hd : d = inp k := by
        have h0 := hinq 0 (by rw [hin1]; simp)
        simpa [hin1] using h0
      have hcur' : spec.next s1_st.cur d = rollout spec s₀ inp (k + 1) := by
        simp [rollout, hcur, hd]
      have hq' : yHist ++ (s1_st.outQ ++ [spec.out (spec.next s1_st.cur d)]) =
          (List.range (k + 1 + 1)).map (fun t => spec.out (rollout spec s₀ inp t)) := by
        simp only [← List.append_assoc, hq, List.range_succ, List.map_append,
          List.map_singleton, rollout, hcur, hd]
      have hinq' : ∀ (j : Nat) (hj : j < rest.length), rest[j] = inp (k + 1 + j) := by
        intro j hj
        have hj' := hinq (j + 1) (by rw [hin1]; grind)
        have heq : k + (j + 1) = k + 1 + j := by omega
        grind
      have htrin' : ∀ (j : Nat) (hj : j < trIn.length),
          trIn[j] = inp (k + 1 + rest.length + j) := by
        intro j hj
        have h1 := htrin j hj
        have hlen : s1_st.inQ.length = rest.length + 1 := by rw [hin1]; simp
        have heq : k + 1 + rest.length + j = k + s1_st.inQ.length + j := by omega
        grind
      apply ih hmod2 hcur' hq' hinq' hIn hOut htrin'

/-- Clean specialization of `reg1_trace_sound` starting from any initial state of `reg1 spec`. -/
theorem reg1_init_trace_sound {S I O : Type} (spec : RegSpec S I O) (inp : Stream.Signal I)
    {tr : Trace String} {st st' : Module.State String (Reg1State S I O)}
    (hinit : (Module.state_transition (reg1 spec)).init st)
    (hstar : @star _ _ (Module.state_transition (reg1 spec)) st tr st')
    {trIn : List I} {trOut : List O}
    (hIn : traceInputs ↑"D" tr trIn)
    (hOut : traceOutputs ↑"Q" tr trOut)
    (hInMatch : PrefixOf trIn inp) :
    PrefixOf trOut (fun t => spec.out (rollout spec st.state.cur inp t)) := by
  obtain ⟨⟨_, hout, hin⟩, hmod⟩ := hinit
  have h := reg1_trace_sound spec st.state.cur inp hstar hmod (k := 0) (yHist := [])
    rfl (by simp [hout, rollout]) (by simp [hin]) hIn hOut (by simpa [PrefixOf, hin] using hInMatch)
  simpa using h

private theorem two_port_getIO_first {S : Type _} (n₁ n₂ : String) (r₁ r₂ : RelIO S) :
    PortMap.getIO [((↑n₁ : InternalPort String), r₁), (↑n₂, r₂)].toAssocList ↑n₁ = r₁ := by
  simp [PortMap.getIO, AssocList.find?, -AssocList.find?_eq]

private theorem two_port_getIO_second {S : Type _} {n₁ n₂ : String} (hne : n₁ ≠ n₂) (r₁ r₂ : RelIO S) :
    PortMap.getIO [((↑n₁ : InternalPort String), r₁), (↑n₂, r₂)].toAssocList ↑n₂ = r₂ := by
  have hbeq : ((↑n₁ : InternalPort String) == ↑n₂) = false :=
    beq_false_of_ne (fun h => hne (congrArg InternalPort.name h))
  simp [PortMap.getIO, AssocList.find?, hbeq, -AssocList.find?_eq]

private theorem two_port_getIO_neither {S : Type _} {n₁ n₂ : String} {p : InternalPort String}
    (h1 : p ≠ ↑n₁) (h2 : p ≠ ↑n₂) (r₁ r₂ : RelIO S) :
    PortMap.getIO [((↑n₁ : InternalPort String), r₁), (↑n₂, r₂)].toAssocList p =
      ⟨PUnit, fun _ _ _ => False⟩ := by
  have hb1 : ((↑n₁ : InternalPort String) == p) = false := beq_false_of_ne (Ne.symm h1)
  have hb2 : ((↑n₂ : InternalPort String) == p) = false := beq_false_of_ne (Ne.symm h2)
  simp [PortMap.getIO, AssocList.find?, hb1, hb2, -AssocList.find?_eq]

/-- Bridge 1 for 2-input combinational cells (`comb2`, e.g. `$add`, `$or`, `$and`):
    if received input histories on `"A"` and `"B"` are prefixes of Layer-1 signals `inA`, `inB`,
    then emitted outputs on `"Y"` are a prefix of `fun t => f (inA t) (inB t)`. -/
theorem comb2_trace_sound {A B Y : Type} (f : A → B → Y)
    (inA : Stream.Signal A) (inB : Stream.Signal B)
    {tr : Trace String} {st st' : Module.State String (List A × List B)}
    (hstar : @star _ _ (Module.state_transition (comb2 f)) st tr st')
    (hmod : st.module = comb2 f) :
    ∀ {yHist : List Y},
      PrefixOf yHist (fun t => f (inA t) (inB t)) →
      (∀ (j : Nat) (hj : j < st.state.1.length), st.state.1[j] = inA (yHist.length + j)) →
      (∀ (j : Nat) (hj : j < st.state.2.length), st.state.2[j] = inB (yHist.length + j)) →
      ∀ {trA : List A} {trB : List B} {trOut : List Y},
        traceInputs ↑"A" tr trA →
        traceInputs ↑"B" tr trB →
        traceOutputs ↑"Y" tr trOut →
        (∀ (j : Nat) (hj : j < trA.length), trA[j] = inA (yHist.length + st.state.1.length + j)) →
        (∀ (j : Nat) (hj : j < trB.length), trB[j] = inB (yHist.length + st.state.2.length + j)) →
        PrefixOf (yHist ++ trOut) (fun t => f (inA t) (inB t)) := by
  induction hstar with
  | refl s =>
    intro yHist hy _ _ trA trB trOut hA hB hY _ _
    simp [traceInputs, traceOutputs] at hA hB hY
    subst hA hB hY; simpa using hy
  | step s1 s2 s3 e1 e2 hstep hrest ih =>
    intro yHist hy hqA hqB trA trB trOut hA hB hY htrA htrB
    obtain ⟨⟨qA, qB⟩, s1_mod⟩ := s1
    dsimp at hmod hqA hqB htrA htrB
    subst hmod
    have hmod2 : s2.module = comb2 f := Module.step_preserve_mod _ hstep
    cases hstep with
    | @input ident s2' v v' hrule hv' =>
      by_cases hpA : ident = ↑"A"
      · subst hpA
        have hget : ({ state := (qA, qB), module := comb2 f } : Module.State String (List A × List B)).module.inputs.getIO ↑"A" =
            ⟨A, fun (qa, qb) a (qa', qb') => qa' = qa.concat a ∧ qb' = qb⟩ := two_port_getIO_first "A" "B" _ _
        revert v hrule hv'; rw [hget]; intro v hrule hv'; dsimp at hrule; subst hv'
        obtain ⟨qA', qB'⟩ := s2'
        obtain ⟨rfl, rfl⟩ := hrule
        have hneAB : (↑"A" : InternalPort String) ≠ ↑"B" := by decide
        simp [traceInputs, traceOutputs, hneAB] at hA hB hY
        obtain ⟨trA', rfl, hA'⟩ := hA
        have hqA' : ∀ (j : Nat) (hj : j < (qA.concat v).length), (qA.concat v)[j] = inA (yHist.length + j) := by
          intro j hj; simp only [List.concat_eq_append] at hj ⊢
          by_cases hlt : j < qA.length
          · rw [List.getElem_append_left hlt]; apply hqA j hlt
          · have hjeq : j = qA.length := by simp at hj; omega
            subst hjeq; rw [List.getElem_append_right (Nat.le_refl _)]
            have h0 := htrA 0 (by simp)
            simpa only [Nat.sub_self, List.getElem_singleton, List.getElem_cons_zero, Nat.add_zero] using h0
        have htrA' : ∀ (j : Nat) (hj : j < trA'.length), trA'[j] = inA (yHist.length + (qA.concat v).length + j) := by
          intro j hj
          have h0 := htrA (j + 1) (by simp; omega)
          simp only [List.concat_eq_append, List.length_append, List.length_singleton]
          have heq : yHist.length + (qA.length + 1) + j = yHist.length + qA.length + (j + 1) := by omega
          simpa [heq] using h0
        apply ih hmod2 hy hqA' hqB hA' hB hY htrA' htrB
      · by_cases hpB : ident = ↑"B"
        · subst hpB
          have hget : ({ state := (qA, qB), module := comb2 f } : Module.State String (List A × List B)).module.inputs.getIO ↑"B" =
              ⟨B, fun (qa, qb) b (qa', qb') => qb' = qb.concat b ∧ qa' = qa⟩ :=
            two_port_getIO_second (by decide) _ _
          revert v hrule hv'; rw [hget]; intro v hrule hv'; dsimp at hrule; subst hv'
          obtain ⟨qA', qB'⟩ := s2'
          obtain ⟨rfl, rfl⟩ := hrule
          have hneBA : (↑"B" : InternalPort String) ≠ ↑"A" := by decide
          simp [traceInputs, traceOutputs, hneBA] at hA hB hY
          obtain ⟨trB', rfl, hB'⟩ := hB
          have hqB' : ∀ (j : Nat) (hj : j < (qB.concat v).length), (qB.concat v)[j] = inB (yHist.length + j) := by
            intro j hj; simp only [List.concat_eq_append] at hj ⊢
            by_cases hlt : j < qB.length
            · rw [List.getElem_append_left hlt]; apply hqB j hlt
            · have hjeq : j = qB.length := by simp at hj; omega
              subst hjeq; rw [List.getElem_append_right (Nat.le_refl _)]
              have h0 := htrB 0 (by simp)
              simpa only [Nat.sub_self, List.getElem_singleton, List.getElem_cons_zero, Nat.add_zero] using h0
          have htrB' : ∀ (j : Nat) (hj : j < trB'.length), trB'[j] = inB (yHist.length + (qB.concat v).length + j) := by
            intro j hj
            have h0 := htrB (j + 1) (by simp; omega)
            simp only [List.concat_eq_append, List.length_append, List.length_singleton]
            have heq : yHist.length + (qB.length + 1) + j = yHist.length + qB.length + (j + 1) := by omega
            simpa [heq] using h0
          apply ih hmod2 hy hqA hqB' hA hB' hY htrA htrB'
        · exfalso
          have hget : ({ state := (qA, qB), module := comb2 f } : Module.State String (List A × List B)).module.inputs.getIO ident =
              ⟨PUnit, fun _ _ _ => False⟩ := two_port_getIO_neither hpA hpB _ _
          clear hv'; revert v hrule; rw [hget]; simp
    | @output ident s2' v v' hrule hv' =>
      by_cases hpY : ident = ↑"Y"
      · subst hpY
        have hget : ({ state := (qA, qB), module := comb2 f } : Module.State String (List A × List B)).module.outputs.getIO ↑"Y" =
            ⟨Y, fun (qa, qb) y (qa', qb') => ∃ a b, qa = a :: qa' ∧ qb = b :: qb' ∧ y = f a b⟩ :=
          single_port_getIO_eq "Y" _
        revert v hrule hv'; rw [hget]; intro v hrule hv'; dsimp at hrule; subst hv'
        obtain ⟨a, b, hq1, hq2, rfl⟩ := hrule
        simp [traceInputs, traceOutputs] at hA hB hY
        obtain ⟨trOut', rfl, hY'⟩ := hY
        have ha : a = inA yHist.length := by have h0 := hqA 0 (by rw [hq1]; simp); simpa [hq1] using h0
        have hb : b = inB yHist.length := by have h0 := hqB 0 (by rw [hq2]; simp); simpa [hq2] using h0
        have hy' : PrefixOf (yHist ++ [f a b]) (fun t => f (inA t) (inB t)) := by
          intro i hi
          by_cases hlt : i < yHist.length
          · rw [List.getElem_append_left hlt]; apply hy i hlt
          · have hieq : i = yHist.length := by simp at hi; omega
            subst hieq; rw [List.getElem_append_right (Nat.le_refl _)]; simp [ha, hb]
        have hqA' : ∀ (j : Nat) (hj : j < s2'.1.length), s2'.1[j] = inA ((yHist ++ [f a b]).length + j) := by
          intro j hj
          have hj' := hqA (j + 1) (by rw [hq1]; simp; omega)
          have heq : (yHist ++ [f a b]).length + j = yHist.length + (j + 1) := by simp; omega
          simp only [hq1, List.getElem_cons_succ] at hj'
          rw [heq]; assumption
        have hqB' : ∀ (j : Nat) (hj : j < s2'.2.length), s2'.2[j] = inB ((yHist ++ [f a b]).length + j) := by
          intro j hj
          have hj' := hqB (j + 1) (by rw [hq2]; simp; omega)
          have heq : (yHist ++ [f a b]).length + j = yHist.length + (j + 1) := by simp; omega
          simp only [hq2, List.getElem_cons_succ] at hj'
          rw [heq]; assumption
        have htrA' : ∀ (j : Nat) (hj : j < trA.length), trA[j] = inA ((yHist ++ [f a b]).length + s2'.1.length + j) := by
          intro j hj; have h1 := htrA j hj
          have hlen : qA.length = s2'.1.length + 1 := by rw [hq1]; simp
          have heq : (yHist ++ [f a b]).length + s2'.1.length + j = yHist.length + qA.length + j := by simp; omega
          rw [heq]; assumption
        have htrB' : ∀ (j : Nat) (hj : j < trB.length), trB[j] = inB ((yHist ++ [f a b]).length + s2'.2.length + j) := by
          intro j hj; have h1 := htrB j hj
          have hlen : qB.length = s2'.2.length + 1 := by rw [hq2]; simp
          have heq : (yHist ++ [f a b]).length + s2'.2.length + j = yHist.length + qB.length + j := by simp; omega
          rw [heq]; assumption
        simpa [List.append_assoc] using ih hmod2 hy' hqA' hqB' hA hB hY' htrA' htrB'
      · exfalso
        have hget : ({ state := (qA, qB), module := comb2 f } : Module.State String (List A × List B)).module.outputs.getIO ident =
            ⟨PUnit, fun _ _ _ => False⟩ := single_port_getIO_ne "Y" _ hpY
        clear hv'; revert v hrule; rw [hget]; simp
    | internal hr _ => simp [comb2] at hr

theorem comb2_init_trace_sound {A B Y : Type} (f : A → B → Y)
    (inA : Stream.Signal A) (inB : Stream.Signal B)
    {tr : Trace String} {st st' : Module.State String (List A × List B)}
    (hinit : (Module.state_transition (comb2 f)).init st)
    (hstar : @star _ _ (Module.state_transition (comb2 f)) st tr st')
    {trA : List A} {trB : List B} {trOut : List Y}
    (hA : traceInputs ↑"A" tr trA) (hB : traceInputs ↑"B" tr trB) (hY : traceOutputs ↑"Y" tr trOut)
    (hMatchA : PrefixOf trA inA) (hMatchB : PrefixOf trB inB) :
    PrefixOf trOut (fun t => f (inA t) (inB t)) := by
  obtain ⟨hEq, hmod⟩ := hinit
  have h1 : st.state.1 = [] := congrArg Prod.fst hEq
  have h2 : st.state.2 = [] := congrArg Prod.snd hEq
  have h := comb2_trace_sound f inA inB hstar hmod (yHist := [])
    (by simp [PrefixOf]) (by simp [h1]) (by simp [h2]) hA hB hY
    (by simpa [PrefixOf, h1] using hMatchA) (by simpa [PrefixOf, h2] using hMatchB)
  simpa using h

/-- Bridge 1 for 2-input Moore registers (`reg2`, e.g. `$dffe`, `$sdff`). -/
theorem reg2_trace_sound {S I₁ I₂ O : Type} {p₂ : String} (hne : "D" ≠ p₂)
    (spec : RegSpec S (I₁ × I₂) O) (s₀ : S) (in1 : Stream.Signal I₁) (in2 : Stream.Signal I₂)
    {tr : Trace String} {st st' : Module.State String (Reg2State S I₁ I₂ O)}
    (hstar : @star _ _ (Module.state_transition (reg2 p₂ spec)) st tr st')
    (hmod : st.module = reg2 p₂ spec) :
    ∀ {k : Nat} {yHist : List O},
      st.state.cur = rollout spec s₀ (fun t => (in1 t, in2 t)) k →
      yHist ++ st.state.outQ = (List.range (k + 1)).map (fun t => spec.out (rollout spec s₀ (fun t => (in1 t, in2 t)) t)) →
      (∀ (j : Nat) (hj : j < st.state.in1Q.length), st.state.in1Q[j] = in1 (k + j)) →
      (∀ (j : Nat) (hj : j < st.state.in2Q.length), st.state.in2Q[j] = in2 (k + j)) →
      ∀ {tr1 : List I₁} {tr2 : List I₂} {trOut : List O},
        traceInputs ↑"D" tr tr1 →
        traceInputs ↑p₂ tr tr2 →
        traceOutputs ↑"Q" tr trOut →
        (∀ (j : Nat) (hj : j < tr1.length), tr1[j] = in1 (k + st.state.in1Q.length + j)) →
        (∀ (j : Nat) (hj : j < tr2.length), tr2[j] = in2 (k + st.state.in2Q.length + j)) →
        PrefixOf (yHist ++ trOut) (fun t => spec.out (rollout spec s₀ (fun t => (in1 t, in2 t)) t)) := by
  induction hstar with
  | refl s =>
    intro k yHist _ hq _ _ tr1 tr2 trOut h1 h2 hOut _ _
    simp [traceInputs, traceOutputs] at h1 h2 hOut
    subst h1 h2 hOut
    intro i hi
    have hi' : i < (yHist ++ s.state.outQ).length := by grind
    have h1 : (yHist ++ [])[i]'hi = (yHist ++ s.state.outQ)[i]'hi' := by grind
    rw [h1]; simp [hq]
  | step s1 s2 s3 e1 e2 hstep hrest ih =>
    intro k yHist hcur hq hin1 hin2 tr1 tr2 trOut h1 h2 hOut htr1 htr2
    obtain ⟨s1_st, s1_mod⟩ := s1
    dsimp at hmod hcur hq hin1 hin2 htr1 htr2
    subst hmod
    have hmod2 : s2.module = reg2 p₂ spec := Module.step_preserve_mod _ hstep
    cases hstep with
    | @input ident s2' v v' hrule hv' =>
      by_cases hp1 : ident = ↑"D"
      · subst hp1
        have hget : ({ state := s1_st, module := reg2 p₂ spec } : Module.State String (Reg2State S I₁ I₂ O)).module.inputs.getIO ↑"D" =
            ⟨I₁, fun s d s' => s' = { s with in1Q := s.in1Q.concat d }⟩ := two_port_getIO_first "D" p₂ _ _
        revert v hrule hv'; rw [hget]; intro v hrule hv'; dsimp at hrule; subst hv' hrule
        have hneP : (↑"D" : InternalPort String) ≠ ↑p₂ := fun h => hne (congrArg InternalPort.name h)
        simp [traceInputs, traceOutputs, hneP] at h1 h2 hOut
        obtain ⟨tr1', rfl, h1'⟩ := h1
        have hin1' : ∀ (j : Nat) (hj : j < (s1_st.in1Q.concat v).length), (s1_st.in1Q.concat v)[j] = in1 (k + j) := by
          intro j hj; simp only [List.concat_eq_append] at hj ⊢
          by_cases hlt : j < s1_st.in1Q.length
          · rw [List.getElem_append_left hlt]; apply hin1 j hlt
          · have hjeq : j = s1_st.in1Q.length := by simp at hj; omega
            subst hjeq; rw [List.getElem_append_right (Nat.le_refl _)]
            have h0 := htr1 0 (by simp)
            simpa only [Nat.sub_self, List.getElem_singleton, List.getElem_cons_zero, Nat.add_zero] using h0
        have htr1' : ∀ (j : Nat) (hj : j < tr1'.length), tr1'[j] = in1 (k + (s1_st.in1Q.concat v).length + j) := by
          intro j hj; have h0 := htr1 (j + 1) (by simp; omega)
          simp only [List.concat_eq_append, List.length_append, List.length_singleton]
          have heq : k + (s1_st.in1Q.length + 1) + j = k + s1_st.in1Q.length + (j + 1) := by omega
          simpa [heq] using h0
        apply ih hmod2 hcur hq hin1' hin2 h1' h2 hOut htr1' htr2
      · by_cases hp2 : ident = ↑p₂
        · subst hp2
          have hget : ({ state := s1_st, module := reg2 p₂ spec } : Module.State String (Reg2State S I₁ I₂ O)).module.inputs.getIO ↑p₂ =
              ⟨I₂, fun s x s' => s' = { s with in2Q := s.in2Q.concat x }⟩ := two_port_getIO_second hne _ _
          revert v hrule hv'; rw [hget]; intro v hrule hv'; dsimp at hrule; subst hv' hrule
          have hneP : (↑p₂ : InternalPort String) ≠ ↑"D" := fun h => hne (congrArg InternalPort.name h).symm
          simp [traceInputs, traceOutputs, hneP] at h1 h2 hOut
          obtain ⟨tr2', rfl, h2'⟩ := h2
          have hin2' : ∀ (j : Nat) (hj : j < (s1_st.in2Q.concat v).length), (s1_st.in2Q.concat v)[j] = in2 (k + j) := by
            intro j hj; simp only [List.concat_eq_append] at hj ⊢
            by_cases hlt : j < s1_st.in2Q.length
            · rw [List.getElem_append_left hlt]; apply hin2 j hlt
            · have hjeq : j = s1_st.in2Q.length := by simp at hj; omega
              subst hjeq; rw [List.getElem_append_right (Nat.le_refl _)]
              have h0 := htr2 0 (by simp)
              simpa only [Nat.sub_self, List.getElem_singleton, List.getElem_cons_zero, Nat.add_zero] using h0
          have htr2' : ∀ (j : Nat) (hj : j < tr2'.length), tr2'[j] = in2 (k + (s1_st.in2Q.concat v).length + j) := by
            intro j hj; have h0 := htr2 (j + 1) (by simp; omega)
            simp only [List.concat_eq_append, List.length_append, List.length_singleton]
            have heq : k + (s1_st.in2Q.length + 1) + j = k + s1_st.in2Q.length + (j + 1) := by omega
            simpa [heq] using h0
          apply ih hmod2 hcur hq hin1 hin2' h1 h2' hOut htr1 htr2'
        · exfalso
          have hget : ({ state := s1_st, module := reg2 p₂ spec } : Module.State String (Reg2State S I₁ I₂ O)).module.inputs.getIO ident =
              ⟨PUnit, fun _ _ _ => False⟩ := two_port_getIO_neither hp1 hp2 _ _
          clear hv'; revert v hrule; rw [hget]; simp
    | @output ident s2' v v' hrule hv' =>
      by_cases hp : ident = ↑"Q"
      · subst hp
        have hget : ({ state := s1_st, module := reg2 p₂ spec } : Module.State String (Reg2State S I₁ I₂ O)).module.outputs.getIO ↑"Q" =
            ⟨O, fun s o s' => ∃ rest, s.outQ = o :: rest ∧ s' = { s with outQ := rest }⟩ :=
          single_port_getIO_eq "Q" _
        revert v hrule hv'; rw [hget]; intro v hrule hv'; dsimp at hrule
        obtain ⟨rest, hout, rfl⟩ := hrule; subst hv'
        simp [traceInputs, traceOutputs] at h1 h2 hOut
        obtain ⟨trOut', rfl, hOut'⟩ := hOut
        have hq' : (yHist ++ [v]) ++ rest =
            (List.range (k + 1)).map (fun t => spec.out (rollout spec s₀ (fun t => (in1 t, in2 t)) t)) := by
          simpa [List.append_assoc, hout] using hq
        simpa [List.append_assoc] using ih hmod2 hcur hq' hin1 hin2 h1 h2 hOut' htr1 htr2
      · exfalso
        have hget : ({ state := s1_st, module := reg2 p₂ spec } : Module.State String (Reg2State S I₁ I₂ O)).module.outputs.getIO ident =
            ⟨PUnit, fun _ _ _ => False⟩ := single_port_getIO_ne "Q" _ hp
        clear hv'; revert v hrule; rw [hget]; simp
    | @internal r s2' hr hrule =>
      simp only [reg2, List.mem_singleton] at hr; subst hr
      obtain ⟨d, x, r1, r2, h1q, h2q, rfl⟩ := hrule
      dsimp at h1q h2q
      have hd : d = in1 k := by have h0 := hin1 0 (by rw [h1q]; simp); simpa [h1q] using h0
      have hx : x = in2 k := by have h0 := hin2 0 (by rw [h2q]; simp); simpa [h2q] using h0
      have hcur' : spec.next s1_st.cur (d, x) = rollout spec s₀ (fun t => (in1 t, in2 t)) (k + 1) := by
        simp [rollout, hcur, hd, hx]
      have hq' : yHist ++ s1_st.outQ.concat (spec.out (spec.next s1_st.cur (d, x))) =
          (List.range (k + 1 + 1)).map (fun t => spec.out (rollout spec s₀ (fun t => (in1 t, in2 t)) t)) := by
        simp only [List.concat_eq_append, ← List.append_assoc, hq, List.range_succ, List.map_append,
          List.map_singleton, rollout, hcur, hd, hx]
      have hin1' : ∀ (j : Nat) (hj : j < r1.length), r1[j] = in1 (k + 1 + j) := by
        intro j hj; have hj' := hin1 (j + 1) (by rw [h1q]; simp; omega)
        have heq : k + (j + 1) = k + 1 + j := by omega
        simp only [h1q, List.getElem_cons_succ] at hj'
        rw [← heq]; assumption
      have hin2' : ∀ (j : Nat) (hj : j < r2.length), r2[j] = in2 (k + 1 + j) := by
        intro j hj; have hj' := hin2 (j + 1) (by rw [h2q]; simp; omega)
        have heq : k + (j + 1) = k + 1 + j := by omega
        simp only [h2q, List.getElem_cons_succ] at hj'
        rw [← heq]; assumption
      have htr1' : ∀ (j : Nat) (hj : j < tr1.length), tr1[j] = in1 (k + 1 + r1.length + j) := by
        intro j hj; have h0 := htr1 j hj
        have hlen : s1_st.in1Q.length = r1.length + 1 := by rw [h1q]; simp
        have heq : k + 1 + r1.length + j = k + s1_st.in1Q.length + j := by omega
        rw [heq]; assumption
      have htr2' : ∀ (j : Nat) (hj : j < tr2.length), tr2[j] = in2 (k + 1 + r2.length + j) := by
        intro j hj; have h0 := htr2 j hj
        have hlen : s1_st.in2Q.length = r2.length + 1 := by rw [h2q]; simp
        have heq : k + 1 + r2.length + j = k + s1_st.in2Q.length + j := by omega
        rw [heq]; assumption
      apply ih hmod2 hcur' hq' hin1' hin2' h1 h2 hOut htr1' htr2'

theorem reg2_init_trace_sound {S I₁ I₂ O : Type} {p₂ : String} (hne : "D" ≠ p₂)
    (spec : RegSpec S (I₁ × I₂) O) (in1 : Stream.Signal I₁) (in2 : Stream.Signal I₂)
    {tr : Trace String} {st st' : Module.State String (Reg2State S I₁ I₂ O)}
    (hinit : (Module.state_transition (reg2 p₂ spec)).init st)
    (hstar : @star _ _ (Module.state_transition (reg2 p₂ spec)) st tr st')
    {tr1 : List I₁} {tr2 : List I₂} {trOut : List O}
    (h1 : traceInputs ↑"D" tr tr1) (h2 : traceInputs ↑p₂ tr tr2) (hOut : traceOutputs ↑"Q" tr trOut)
    (hMatch1 : PrefixOf tr1 in1) (hMatch2 : PrefixOf tr2 in2) :
    PrefixOf trOut (fun t => spec.out (rollout spec st.state.cur (fun t => (in1 t, in2 t)) t)) := by
  obtain ⟨⟨_, hout, h1q, h2q⟩, hmod⟩ := hinit
  have h := reg2_trace_sound hne spec st.state.cur in1 in2 hstar hmod (k := 0) (yHist := [])
    rfl (by simp [hout, rollout]) (by simp [h1q]) (by simp [h2q]) h1 h2 hOut
    (by simpa [PrefixOf, h1q] using hMatch1) (by simpa [PrefixOf, h2q] using hMatch2)
  simpa using h

end Graphiti.RTLIL.KPN
