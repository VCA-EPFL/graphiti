/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Core.Graph.ExprHighElaborator
import Graphiti.Core.Graph.ModuleReduction
import Graphiti.Projects.RTLIL.Cells
import Graphiti.Projects.RTLIL.StreamSemantics
import Graphiti.Projects.RTLIL.KPNSemantics
import Graphiti.Projects.RTLIL.TimedBridge

/-!
# RTLIL Semantics Exploration Examples

End-to-end demonstrations of all three intended workflows:
1. **Circuit property verification (Layer 1):** an `n`-bit synchronous counter with
   enable and synchronous reset built with `[graphEnv| ...]`.
2. **RTLIL optimization verification & compositional substitution (Layer 1):**
   - `opt_expr`: `x + 0 ≃_sync x`
   - `share`: `mux(s, a + c, b + c) ≃_sync mux(s, a, b) + c`
   - Compositional substitution inside a sequential circuit via `syncEquiv_connect'`.
3. **Bridges (Layer 2 & Layer 3):**
   - Bridging the counter down to ns-scale timed streams via `static_timing_samples_to_layer1`.
   - Bridging the operational KPN counter traces to Layer 1 via `reg1_init_trace_sound`.
-/

open Batteries (AssocList)

namespace Graphiti.RTLIL.Examples

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream

/-! ## Example 1: Circuit Property Verification (Synchronous Counter)

A `w`-bit counter with active-high enable (`en`) and synchronous reset (`srst`):
```
  en   ──────────────────► EN
  srst ──────────────────► SRST   ┌────────┐      ┌───────┐
                        ┌─► D     │ $sdffe │ Q ──►│ fork2 │ Y1 ──► q
                        │         └────────┘      └───┬───┘
                  ┌─────┴─┐                           │ Y2
       const 1 ──►│ $add  │◄──────────────────────────┘
                  └───────┘
```
-/

/-- RTLIL counter netlist in Graphiti's `graphEnv` syntax. -/
def counter_graph (w : Nat) := [graphEnv|
    en   [type="io"];
    srst [type="io"];
    q    [type="io"];

    reg1 [type="sdffe", typeImp=$(⟨_, sdffe_cell w (0#w) true true (fun v => v = 0#w)⟩)];
    f1   [type="fork2", typeImp=$(⟨_, fork2 (A := BitVec w)⟩)];
    one  [type="const1", typeImp=$(⟨_, const (1#w)⟩)];
    add1 [type="add",   typeImp=$(⟨_, add_cell false false w w w⟩)];

    en   -> reg1 [to="EN"];
    srst -> reg1 [to="SRST"];
    reg1 -> f1   [from="Q", to="A"];
    f1   -> q    [from="Y1"];
    f1   -> add1 [from="Y2", to="A"];
    one  -> add1 [from="Y", to="B"];
    add1 -> reg1 [from="Y", to="D"];
  ]

@[drunfold_defs]
def counter_lowered := (counter_graph 0).1.lower_TR |>.get rfl

def env_counter (w : Nat) := (counter_graph w).2

@[drenv] theorem env_counter_sdffe (w : Nat) :
    AssocList.find? "sdffe" (env_counter w) =
      .some ⟨_, sdffe_cell w (0#w) true true (fun v => v = 0#w)⟩ := rfl
@[drenv] theorem env_counter_fork2 (w : Nat) :
    AssocList.find? "fork2" (env_counter w) = .some ⟨_, fork2 (A := BitVec w)⟩ := rfl
@[drenv] theorem env_counter_const1 (w : Nat) :
    AssocList.find? "const1" (env_counter w) = .some ⟨_, const (1#w)⟩ := rfl
@[drenv] theorem env_counter_add (w : Nat) :
    AssocList.find? "add" (env_counter w) = .some ⟨_, add_cell false false w w w⟩ := rfl

seal env_counter in
@[reducible] def_module counter_module_t (w : Nat) : Type :=
  [T| counter_lowered, (env_counter w).find? ]

seal env_counter in
def_module counter_module (w : Nat) : StringModule (counter_module_t w) :=
  [e| counter_lowered, (env_counter w).find? ]

/-- Cycle-by-cycle recurrence derived from the composed counter module, stated
    purely in terms of its external ports (`en`, `srst`, `q`). -/
theorem counter_recurrence (w : Nat) (s : counter_module_t w)
    (hv : syncValid (counter_module w) s)
    {en srst : BVSignal 1} {q : BVSignal w}
    (hen  : portIn  (counter_module w) s ↑"en"   ⟨_, en⟩)
    (hrst : portIn  (counter_module w) s ↑"srst" ⟨_, srst⟩)
    (hq   : portOut (counter_module w) s ↑"q"    ⟨_, q⟩) :
    q 0 = 0#w ∧
    ∀ t, q (t + 1) =
      if srst t == 1#1 then 0#w
      else if en t == 1#1 then q t + 1#w
      else q t := by
  obtain ⟨hinit, hint⟩ := hv
  dsimp [counter_module, sdffe_cell, reg3, sdffeSpec, fork2, const, add_cell, comb2,
         Module.liftL, Module.liftR] at hinit hint
  obtain ⟨⟨hq0, hstep⟩, _, _, _⟩ := hinit
  have h1 := hint _ (List.mem_cons_self ..)
  have h2 := hint _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := hint _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have h4 := hint _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  simp only [forall_const, not_true_eq_false, false_implies, and_true] at h1 h2 h3 h4
  obtain ⟨_, _, h1'⟩ := h1
  obtain ⟨_, _, h2'⟩ := h2
  obtain ⟨_, _, h3'⟩ := h3
  obtain ⟨_, _, h4'⟩ := h4
  have hg_en : (counter_module w).inputs.getIO ↑"en" =
      ⟨BVSignal 1, fun s tok s' => (s'.1 = s.1 ∧ tok = s.1.2.2.1) ∧ s.2 = s'.2⟩ := by
    simp [counter_module, Module.liftL, PortMap.getIO, AssocList.find?]
  have hg_srst : (counter_module w).inputs.getIO ↑"srst" =
      ⟨BVSignal 1, fun s tok s' => (s'.1 = s.1 ∧ tok = s.1.2.2.2) ∧ s.2 = s'.2⟩ := by
    simp [counter_module, Module.liftL, PortMap.getIO, AssocList.find?]
  have hg_q : (counter_module w).outputs.getIO ↑"q" =
      ⟨BVSignal w, fun s tok s' => (((s'.2.2.2 = s.2.2.2 ∧ tok = s.2.2.2) ∧ s.2.2.1 = s'.2.2.1) ∧
        s.2.1 = s'.2.1) ∧ s.1 = s'.1⟩ := by
    simp [counter_module, Module.liftL, Module.liftR, PortMap.getIO, AssocList.find?]
  rw [portIn_of_getIO_eq hg_en] at hen
  rw [portIn_of_getIO_eq hg_srst] at hrst
  rw [portOut_of_getIO_eq hg_q] at hq
  have hen_eq : en = s.1.2.2.1 := by
    obtain ⟨_, h, _⟩ := hen
    simpa using h.2
  have hrst_eq : srst = s.1.2.2.2 := by
    obtain ⟨_, h, _⟩ := hrst
    simpa using h.2
  have hq_eq : q = s.2.2.2 := by
    obtain ⟨_, h, _⟩ := hq
    simpa using h.1.1.2
  have hq_reg : s.2.2.2 = s.1.1 := by funext t; grind
  have hd_eq : s.1.2.1 = fun t => s.1.1 t + 1#w := by
    funext t
    have h := congrFun h1'.1.1.1.2 t
    have h' := congrFun h1'.2.1.2 t
    have hb := congrFun h2'.1.1.1.1.2 t
    have hb' := congrFun h2'.2.1.1.2 t
    have ha := congrFun h3'.1.1.1.2 t
    have ha' := congrFun h3'.2.1.1.2 t
    have hf := congrFun hq_reg t
    simp only [BitVec.setWidth_eq] at h
    grind
  refine ⟨by grind, fun t => ?_⟩
  have heq := hstep t
  simp only [hen_eq, hrst_eq, hq_eq, hq_reg, hd_eq, beq_true] at heq ⊢
  grind

/-- Free-running counter property: when reset is low and enable is high,
    the `w`-bit counter outputs `BitVec.ofNat w t` at every cycle `t`. -/
theorem counter_free_running (w : Nat) (s : counter_module_t w)
    (hv : syncValid (counter_module w) s)
    {en srst : BVSignal 1} {q : BVSignal w}
    (hen  : portIn  (counter_module w) s ↑"en"   ⟨_, en⟩)
    (hrst : portIn  (counter_module w) s ↑"srst" ⟨_, srst⟩)
    (hq   : portOut (counter_module w) s ↑"q"    ⟨_, q⟩)
    (hen1 : ∀ t, en t = 1#1)
    (hrst0 : ∀ t, srst t = 0#1) :
    ∀ t, q t = BitVec.ofNat w t := by
  obtain ⟨hq0, hrec⟩ := counter_recurrence w s hv hen hrst hq
  intro t
  induction t with
  | zero => simpa using hq0
  | succ t ih =>
    simp [hrec t, hen1 t, hrst0 t, ih, BitVec.ofNat_add]

/-! ## Example 2: RTLIL Optimization Verification & Compositional Substitution -/

/-! ### 2a. `opt_expr`: `x + 0 ≃_sync x` -/

/-- Subcircuit computing `Y = A + 0` (`$add` with `$const 0` tied to port `B`). -/
def add_zero_graph (w : Nat) := [graphEnv|
    A [type="io"];
    Y [type="io"];

    zero [type="const0", typeImp=$(⟨_, const (0#w)⟩)];
    add1 [type="add",    typeImp=$(⟨_, add_cell false false w w w⟩)];

    A    -> add1 [to="A"];
    zero -> add1 [from="Y", to="B"];
    add1 -> Y    [from="Y"];
  ]

@[drunfold_defs]
def add_zero_lowered := (add_zero_graph 0).1.lower_TR |>.get rfl

def env_add_zero (w : Nat) := (add_zero_graph w).2

@[drenv] theorem env_add_zero_const0 (w : Nat) :
    AssocList.find? "const0" (env_add_zero w) = .some ⟨_, const (0#w)⟩ := rfl
@[drenv] theorem env_add_zero_add (w : Nat) :
    AssocList.find? "add" (env_add_zero w) = .some ⟨_, add_cell false false w w w⟩ := rfl

seal env_add_zero in
@[reducible] def_module add_zero_t (w : Nat) : Type :=
  [T| add_zero_lowered, (env_add_zero w).find? ]

seal env_add_zero in
def_module add_zero_module (w : Nat) : StringModule (add_zero_t w) :=
  [e| add_zero_lowered, (env_add_zero w).find? ]

/-- Yosys `opt_expr` rewrite: `A + 0` is whole-signal equivalent to a plain wire. -/
theorem opt_add_zero_equiv (w : Nat) :
    add_zero_module w ≃_sync Stream.wire (A := BitVec w) := by
  have hmi : MatchInterface (add_zero_module w) (Stream.wire (A := BitVec w)) := by
    rw [MatchInterface_simpler_iff]
    intro p
    by_cases hpA : p = ↑"A" <;> by_cases hpY : p = ↑"Y"
    · subst hpA; simp at hpY
    · subst hpA; simp [add_zero_module, wire, Module.liftL, Module.liftR, AssocList.find?]
    · subst hpY; simp [add_zero_module, wire, Module.liftL, Module.liftR, AssocList.find?]
    · have hA : ((↑"A" : InternalPort String) == p) = false := beq_false_of_ne (Ne.symm hpA)
      have hY : ((↑"Y" : InternalPort String) == p) = false := beq_false_of_ne (Ne.symm hpY)
      simp [add_zero_module, wire, Module.liftL, Module.liftR, AssocList.find?, hA, hY]
  refine ⟨⟨hmi, fun ⟨⟨a, b⟩, _⟩ hv => ?_⟩, ⟨MatchInterface_symmetric _ hmi, fun a _ => ?_⟩⟩
  · obtain ⟨_, hint⟩ := hv
    have h1 := hint _ (List.mem_cons_self ..)
    simp only [add_zero_module, Module.liftL, Module.liftR,
      forall_const, not_true_eq_false, false_implies, and_true] at h1
    obtain ⟨_, _, h1'⟩ := h1 trivial
    have hb : b = fun _ => 0#w := by funext t; grind
    refine ⟨a, by simp [syncValid, wire], ?_, ?_⟩
    · intro p v hp
      by_cases hpA : p = ↑"A"
      · subst hpA
        have hg1 : (add_zero_module w).inputs.getIO ↑"A" =
            ⟨Signal (BitVec w), fun s tok s' => (s'.1 = s.1 ∧ tok = s.1.1) ∧ s.2 = s'.2⟩ := by
          simp [add_zero_module, Module.liftL, PortMap.getIO, AssocList.find?]
        have hg2 : (Stream.wire (A := BitVec w)).inputs.getIO ↑"A" =
            ⟨Signal (BitVec w), fun s tok s' => s' = s ∧ tok = s⟩ := by
          simp [wire, PortMap.getIO, AssocList.find?]
        rw [portIn_of_getIO_eq hg1] at hp
        rw [portIn_of_getIO_eq hg2]
        obtain ⟨hT, h, _⟩ := hp
        refine ⟨hT, rfl, h.2⟩
      · have hA : ((↑"A" : InternalPort String) == p) = false := beq_false_of_ne (Ne.symm hpA)
        have hg1 : (add_zero_module w).inputs.getIO p = ⟨PUnit, fun _ _ _ => False⟩ := by
          simp [add_zero_module, PortMap.getIO, AssocList.find?, hA]
        rw [portIn_of_getIO_eq hg1] at hp
        obtain ⟨_, hr⟩ := hp; cases hr
    · intro p v hp
      by_cases hpY : p = ↑"Y"
      · subst hpY
        have hg1 : (add_zero_module w).outputs.getIO ↑"Y" =
            ⟨Signal (BitVec w), fun s tok s' => (s'.1 = s.1 ∧ tok = fun t => s.1.1 t + s.1.2 t) ∧ s.2 = s'.2⟩ := by
          simp [add_zero_module, Module.liftL, PortMap.getIO, AssocList.find?]
        have hg2 : (Stream.wire (A := BitVec w)).outputs.getIO ↑"Y" =
            ⟨Signal (BitVec w), fun s tok s' => s' = s ∧ tok = s⟩ := by
          simp [wire, PortMap.getIO, AssocList.find?]
        rw [portOut_of_getIO_eq hg1] at hp
        rw [portOut_of_getIO_eq hg2]
        obtain ⟨hT, h, _⟩ := hp
        refine ⟨hT, rfl, ?_⟩
        funext t
        simpa [hb] using congrFun h.2 t
      · have hY : ((↑"Y" : InternalPort String) == p) = false := beq_false_of_ne (Ne.symm hpY)
        have hg1 : (add_zero_module w).outputs.getIO p = ⟨PUnit, fun _ _ _ => False⟩ := by
          simp [add_zero_module, PortMap.getIO, AssocList.find?, hY]
        rw [portOut_of_getIO_eq hg1] at hp
        obtain ⟨_, hr⟩ := hp; cases hr
  · refine ⟨((a, fun _ => 0#w), ()), ?_, ?_, ?_⟩
    · refine ⟨by simp [add_zero_module], fun r hr => ?_⟩
      simp only [add_zero_module, List.mem_cons, List.map_nil, List.append_nil,
        List.not_mem_nil, or_false] at hr
      subst hr
      dsimp [Module.liftL, Module.liftR]
      refine ⟨fun _ => ⟨((a, fun _ => 0#w), ()), fun _ => 0#w, by simp; rfl⟩, by simp⟩
    · intro p v hp
      by_cases hpA : p = ↑"A"
      · subst hpA
        have hg1 : (add_zero_module w).inputs.getIO ↑"A" =
            ⟨Signal (BitVec w), fun s tok s' => (s'.1 = s.1 ∧ tok = s.1.1) ∧ s.2 = s'.2⟩ := by
          simp [add_zero_module, Module.liftL, PortMap.getIO, AssocList.find?]
        have hg2 : (Stream.wire (A := BitVec w)).inputs.getIO ↑"A" =
            ⟨Signal (BitVec w), fun s tok s' => s' = s ∧ tok = s⟩ := by
          simp [wire, PortMap.getIO, AssocList.find?]
        rw [portIn_of_getIO_eq hg2] at hp
        rw [portIn_of_getIO_eq hg1]
        obtain ⟨hT, _, hv'⟩ := hp
        refine ⟨hT, ⟨rfl, hv'⟩, rfl⟩
      · have hA : ((↑"A" : InternalPort String) == p) = false := beq_false_of_ne (Ne.symm hpA)
        have hg2 : (Stream.wire (A := BitVec w)).inputs.getIO p = ⟨PUnit, fun _ _ _ => False⟩ := by
          simp [wire, PortMap.getIO, AssocList.find?, hA]
        rw [portIn_of_getIO_eq hg2] at hp
        obtain ⟨_, hr⟩ := hp; cases hr
    · intro p v hp
      by_cases hpY : p = ↑"Y"
      · subst hpY
        have hg1 : (add_zero_module w).outputs.getIO ↑"Y" =
            ⟨Signal (BitVec w), fun s tok s' => (s'.1 = s.1 ∧ tok = fun t => s.1.1 t + s.1.2 t) ∧ s.2 = s'.2⟩ := by
          simp [add_zero_module, Module.liftL, PortMap.getIO, AssocList.find?]
        have hg2 : (Stream.wire (A := BitVec w)).outputs.getIO ↑"Y" =
            ⟨Signal (BitVec w), fun s tok s' => s' = s ∧ tok = s⟩ := by
          simp [wire, PortMap.getIO, AssocList.find?]
        rw [portOut_of_getIO_eq hg2] at hp
        rw [portOut_of_getIO_eq hg1]
        obtain ⟨hT, _, hv'⟩ := hp
        refine ⟨hT, ⟨rfl, ?_⟩, rfl⟩
        funext t
        simpa using congrFun hv' t
      · have hY : ((↑"Y" : InternalPort String) == p) = false := beq_false_of_ne (Ne.symm hpY)
        have hg2 : (Stream.wire (A := BitVec w)).outputs.getIO p = ⟨PUnit, fun _ _ _ => False⟩ := by
          simp [wire, PortMap.getIO, AssocList.find?, hY]
        rw [portOut_of_getIO_eq hg2] at hp
        obtain ⟨_, hr⟩ := hp; cases hr

/-! ### 2b. `share`: `mux(S, A + C, B + C) ≃_sync mux(S, A, B) + C` -/

/-- Unshared circuit: `Y = mux(S, A + C, B + C)` (2 adders + 1 mux). -/
def mux_add_unshared (w : Nat) : StringModule (BVSignal w × BVSignal w × BVSignal w × BVSignal 1) where
  inputs := [(↑"A", ⟨BVSignal w, fun s tok s' => s' = s ∧ tok = s.1⟩),
             (↑"B", ⟨BVSignal w, fun s tok s' => s' = s ∧ tok = s.2.1⟩),
             (↑"C", ⟨BVSignal w, fun s tok s' => s' = s ∧ tok = s.2.2.1⟩),
             (↑"S", ⟨BVSignal 1, fun s tok s' => s' = s ∧ tok = s.2.2.2⟩)].toAssocList
  outputs := [(↑"Y", ⟨BVSignal w, fun s tok s' =>
                s' = s ∧ tok = fun t =>
                  evalMux (evalAdd false false w (s.1 t) (s.2.2.1 t))
                          (evalAdd false false w (s.2.1 t) (s.2.2.1 t))
                          (s.2.2.2 t)⟩)].toAssocList
  init_state := fun _ => True

/-- Shared circuit: `Y = mux(S, A, B) + C` (1 mux + 1 adder). -/
def mux_add_shared (w : Nat) : StringModule (BVSignal w × BVSignal w × BVSignal w × BVSignal 1) where
  inputs := [(↑"A", ⟨BVSignal w, fun s tok s' => s' = s ∧ tok = s.1⟩),
             (↑"B", ⟨BVSignal w, fun s tok s' => s' = s ∧ tok = s.2.1⟩),
             (↑"C", ⟨BVSignal w, fun s tok s' => s' = s ∧ tok = s.2.2.1⟩),
             (↑"S", ⟨BVSignal 1, fun s tok s' => s' = s ∧ tok = s.2.2.2⟩)].toAssocList
  outputs := [(↑"Y", ⟨BVSignal w, fun s tok s' =>
                s' = s ∧ tok = fun t =>
                  evalAdd false false w
                    (evalMux (s.1 t) (s.2.1 t) (s.2.2.2 t))
                    (s.2.2.1 t)⟩)].toAssocList
  init_state := fun _ => True

/-- Resource-sharing optimization soundness: `mux(S, A + C, B + C) ≃_sync mux(S, A, B) + C`. -/
theorem opt_share_mux_add (w : Nat) :
    mux_add_unshared w ≃_sync mux_add_shared w := by
  have hfn : ∀ (a b c : BitVec w) (sel : BitVec 1),
      evalMux (evalAdd false false w a c) (evalAdd false false w b c) sel =
      evalAdd false false w (evalMux a b sel) c := by
    intro a b c sel
    simp [evalMux, evalAdd]
    split <;> rfl
  have hmi : MatchInterface (mux_add_unshared w) (mux_add_shared w) := by
    rw [MatchInterface_simpler_iff]
    intro p
    by_cases hpY : p = ↑"Y"
    · subst hpY; simp [mux_add_unshared, mux_add_shared, AssocList.find?]
    · have hY : ((↑"Y" : InternalPort String) == p) = false := beq_false_of_ne (Ne.symm hpY)
      simp [mux_add_unshared, mux_add_shared, AssocList.find?, hY]
  have hgetU_Y : (mux_add_unshared w).outputs.getIO ↑"Y" =
      ⟨BVSignal w, fun s tok s' => s' = s ∧ tok = fun t =>
        evalMux (evalAdd false false w (s.1 t) (s.2.2.1 t))
                (evalAdd false false w (s.2.1 t) (s.2.2.1 t)) (s.2.2.2 t)⟩ := by
    simp [mux_add_unshared, PortMap.getIO, AssocList.find?]
  have hgetS_Y : (mux_add_shared w).outputs.getIO ↑"Y" =
      ⟨BVSignal w, fun s tok s' => s' = s ∧ tok = fun t =>
        evalAdd false false w (evalMux (s.1 t) (s.2.1 t) (s.2.2.2 t)) (s.2.2.1 t)⟩ := by
    simp [mux_add_shared, PortMap.getIO, AssocList.find?]
  refine ⟨⟨hmi, fun s hv => ⟨s, hv, fun _ _ hp => hp, ?_⟩⟩,
          ⟨MatchInterface_symmetric _ hmi, fun s hv => ⟨s, hv, fun _ _ hp => hp, ?_⟩⟩⟩
  · intro p v hp
    by_cases hpY : p = ↑"Y"
    · subst hpY
      rw [portOut_of_getIO_eq hgetU_Y] at hp
      rw [portOut_of_getIO_eq hgetS_Y]
      obtain ⟨hT, _, hv'⟩ := hp
      refine ⟨hT, rfl, ?_⟩
      funext t
      rw [congrFun hv' t, hfn]
    · have hY : ((↑"Y" : InternalPort String) == p) = false := beq_false_of_ne (Ne.symm hpY)
      have hnone : (mux_add_unshared w).outputs.getIO p = ⟨PUnit, fun _ _ _ => False⟩ := by
        simp [mux_add_unshared, PortMap.getIO, AssocList.find?, hY]
      rw [portOut_of_getIO_eq hnone] at hp
      obtain ⟨_, hr⟩ := hp; cases hr
  · intro p v hp
    by_cases hpY : p = ↑"Y"
    · subst hpY
      rw [portOut_of_getIO_eq hgetS_Y] at hp
      rw [portOut_of_getIO_eq hgetU_Y]
      obtain ⟨hT, _, hv'⟩ := hp
      refine ⟨hT, rfl, ?_⟩
      funext t
      rw [congrFun hv' t, ← hfn]
    · have hY : ((↑"Y" : InternalPort String) == p) = false := beq_false_of_ne (Ne.symm hpY)
      have hnone : (mux_add_shared w).outputs.getIO p = ⟨PUnit, fun _ _ _ => False⟩ := by
        simp [mux_add_shared, PortMap.getIO, AssocList.find?, hY]
      rw [portOut_of_getIO_eq hnone] at hp
      obtain ⟨_, hr⟩ := hp; cases hr

/-! ### 2c. Compositional Substitution into a Sequential Circuit -/

instance statelessIO_add_zero (w : Nat) : StatelessIO (add_zero_module w) where
  inputs_stateless := stateless_of_assoc _ (by simp [add_zero_module, Module.liftL])
  outputs_stateless := stateless_of_assoc _ (by simp [add_zero_module, Module.liftL])

/-- Replacing `A + 0` with a plain wire upstream of a `$ff` register preserves
    whole-signal equivalence automatically via `syncEquiv_product` + `syncEquiv_connect'`. -/
theorem opt_add_zero_before_ff (w : Nat) (init : BitVec w → Prop) :
    ((add_zero_module w).product (ff_cell w init)).connect' ↑"Y" ↑"D" ≃_sync
    ((Stream.wire (A := BitVec w)).product (ff_cell w init)).connect' ↑"Y" ↑"D" := by
  apply syncEquiv_connect'
  apply syncEquiv_product
  · apply opt_add_zero_equiv
  · apply syncEquiv_refl

/-! ## Example 3: Bridging to ns-Scale Timed Streams (Layer 3) & KPN (Layer 2) -/

/-- **Bridge 2 Demo (ns-scale free-running counter):**
    Given an ns-scale `w`-bit adder of delay `dAdd` and an edge-triggered register
    meeting STA setup & hold, sampling the ns-scale waveform at every rising edge
    `clk.edge k` produces `BitVec.ofNat w k` (matching Layer 1). -/
theorem ns_counter_matches_layer1 (w dAdd : Nat)
    (clk : Timed.ClockDomain) (tm : Timed.FFTiming)
    (q : Timed.NsSignal (BitVec w))
    (hReg : Timed.SatisfiesRegTiming clk tm
      (ffSpec w (fun v => v = 0#w))
      (Timed.nsComb2 dAdd (evalAdd false false w) q (Timed.nsConst (1#w))) q)
    (hFirst : dAdd + tm.tSu ≤ clk.firstEdge)
    (hSetup : tm.tCqMax + dAdd + tm.tSu ≤ clk.period)
    (hHold  : tm.tHd ≤ tm.tCqMin + dAdd) :
    ∀ k, q (clk.edge k) = BitVec.ofNat w k := by
  let comb : BitVec w × Unit → BitVec w := fun p => evalAdd false false w p.1 (1#w)
  have hComb : Timed.HasCombDelay dAdd dAdd comb (fun t => (q t, ()))
      (Timed.nsComb2 dAdd (evalAdd false false w) q (Timed.nsConst (1#w))) := by
    intro ⟨vq, _⟩ lo hi hs t ht1 ht2
    unfold Timed.nsComb2 Timed.nsConst comb
    have hge : dAdd ≤ t := by omega
    have hq : q (t - dAdd) = vq := by
      have hp := hs (t - dAdd) (by omega) (by omega)
      grind
    simp [hge, hq]
  have hInp : Timed.SyncInputTiming clk tm.tCqMin tm.tCqMax (fun _ => ()) (fun _ => ()) :=
    ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have ⟨hv, hsample⟩ := Timed.static_timing_samples_to_layer1
    clk tm (ffSpec w (fun v => v = 0#w)) comb
    (fun _ => ()) (fun _ => ()) _ q
    hReg hComb hInp hFirst (by simpa using hSetup) (by simpa using hHold)
  have hst : ∀ k, hReg.st k = BitVec.ofNat w k := by
    intro k
    induction k with
    | zero => simpa using hv.1.1
    | succ k ih =>
      rw [BitVec.ofNat_add]
      simpa [comb, evalAdd, rtlilExt_same, ih] using hv.1.2 k
  intro k
  simp [hsample k, hst k]

/-- **Bridge 1 Demo (Operational KPN register soundness):**
    Any KPN trace of `KPN.ff_cell w (· = 0#w)` fed with `inp t = BitVec.ofNat w (t + 1)`
    emits a prefix of `fun t => BitVec.ofNat w t`. -/
theorem kpn_ff_trace_matches_layer1 (w : Nat)
    {tr : Trace String}
    {st st' : Module.State String (KPN.Reg1State (BitVec w) (BitVec w) (BitVec w))}
    (hinit : (Module.state_transition (KPN.ff_cell w (fun v => v = 0#w))).init st)
    (hstar : @star _ _ (Module.state_transition (KPN.ff_cell w (fun v => v = 0#w))) st tr st')
    {trIn trOut : List (BitVec w)}
    (hIn : KPN.traceInputs ↑"D" tr trIn)
    (hOut : KPN.traceOutputs ↑"Q" tr trOut)
    (hInMatch : KPN.PrefixOf trIn (fun t => BitVec.ofNat w (t + 1))) :
    KPN.PrefixOf trOut (fun t => BitVec.ofNat w t) := by
  have hSound := KPN.reg1_init_trace_sound (ffSpec w (fun v => v = 0#w))
    (fun t => BitVec.ofNat w (t + 1)) hinit hstar hIn hOut hInMatch
  intro i hi
  have hi' := hSound i hi
  have hcur : st.state.cur = 0#w := hinit.1.1
  have hroll : ∀ t, KPN.rollout (ffSpec w (fun v => v = 0#w)) st.state.cur
      (fun k => BitVec.ofNat w (k + 1)) t = BitVec.ofNat w t := by
    intro t
    cases t with
    | zero => simp [KPN.rollout, hcur]
    | succ t => simp [KPN.rollout]
  dsimp
  rw [← hroll i]
  simpa [ffSpec] using hi'

end Graphiti.RTLIL.Examples
