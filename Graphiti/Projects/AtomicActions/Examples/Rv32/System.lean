/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Spec
import Graphiti.Projects.AtomicActions.Check
import Graphiti.Projects.AtomicActions.Traces

/-!
# A processor with its memories

`system P prog data` connects a processor `P` to an instruction memory with contents `prog`,
and to a data memory that starts with `data`.  Only the devices are visible from outside.

- `system_refines`: a better processor gives a better system.
- `valid`: **the early loads of `generalized` cannot be seen**: the system with
  `generalized` implements the system with `simple`.

So a processor only has to implement `generalized`, and nothing is said about memories in
that proof (`system_correct`).
-/

open Batteries (AssocList)

namespace Graphiti.AtomicActions.Rv32

open Module
open RTLIL.GeneralizedRV32ISpec

/-! ## The memory -/

/-- Answers in order.  The answer to a store is any word, and so is the one to a load of an address where there is no memory (`has`).
Addresses with the same `cut` are one place: a memory that repeats has `cut a = a % size`. -/
def memory (Q : Type) [Request Q] (init : Mem) (n : String) (has : Word → Bool := fun _ => true) (cut : Word → Word := id) : Module String (Mem × List Word) :=
  primN [(port n "req", ⟨Q, fun s q s' => ∃ w, (∀ a, Request.loads q = some a → has a = true → w = s.1 (cut a)) ∧
      s' = (Request.write s.1 q cut, s.2 ++ [w])⟩)]
    [(port n "resp", ⟨Word, fun s w s' => s = (s'.1, w :: s'.2)⟩)] (· = (init, []))

/-! ## The system -/

section

variable {S : Type} (P : Module String S) (prog data : Mem)

abbrev SysState (S : Type) := (Mem × List Word) × (Mem × List Word) × S

/-- The processor comes last: the matrix does not depend on it.  `has` are the addresses of the data memory, and `cut` says which of them are one place. -/
def system (has : Word → Bool := fun _ => true) (cut : Word → Word := id) : Design String (SysState S) where
  body := (memory Word prog "imem").product ((memory DMemReq data "dmem" has cut).product P)
  cm := CM.sum (memory Word prog "imem").owns CM.readsBeforeWrite <|
    CM.sum (memory DMemReq data "dmem" has cut).owns CM.readsBeforeWrite CM.readsBeforeWrite
  rules := [[⟨↑"ibus_req", port "imem" "req"⟩], [⟨port "imem" "resp", ↑"ibus_resp"⟩],
    [⟨↑"dbus_req", port "dmem" "req"⟩], [⟨port "dmem" "resp", ↑"dbus_resp"⟩]]
  ins := [(↑"mmio_resp", ⟨[], some ↑"mmio_resp"⟩)]
  outs := [(↑"mmio_req", ⟨[], some ↑"mmio_req"⟩)]
  rules_order := by check_order
  ins_order := by check_order
  outs_order := by check_order

variable {P prog data} {has : Word → Bool} {cut : Word → Word}

/-- **Substitution**: the memories do not care which processor it is. -/
theorem system_refines {I : Type} {P' : Module String I} (h : P' ⊑[CM.readsBeforeWrite] P) :
    (system P' prog data has cut).toModule ⊑[(system P prog data has cut).matrix] (system P prog data has cut).toModule :=
  Design.refines (D := system P prog data has cut)
    (refines_cm_product_spec refines_cm_refl (refines_cm_product_spec refines_cm_refl h))

/-! ## What a system does -/

/-- The steps that nobody sees. -/
inductive SysStep (has : Word → Bool) (cut : Word → Word) (P : Module String S) : SysState S → SysState S → Prop
  | ireq {mi ai d s s' a} (h : P.evStep (.out ↑"ibus_req" ⟨Word, a⟩) s s') :
      SysStep has cut P ((mi, ai), d, s) ((mi, ai ++ [mi a]), d, s')
  | iresp {mi ai d s s' w} (h : P.evStep (.inp ↑"ibus_resp" ⟨Word, w⟩) s s') :
      SysStep has cut P ((mi, w :: ai), d, s) ((mi, ai), d, s')
  | dreq {i md ad s s' q w} (h : P.evStep (.out ↑"dbus_req" ⟨DMemReq, q⟩) s s')
      (hw : ∀ a, Request.loads q = some a → has a = true → w = md (cut a)) :
      SysStep has cut P (i, (md, ad), s) (i, (Request.write md q cut, ad ++ [w]), s')
  | dresp {i md ad s s' w} (h : P.evStep (.inp ↑"dbus_resp" ⟨Word, w⟩) s s') :
      SysStep has cut P (i, (md, w :: ad), s) (i, (md, ad), s')
  | cpu {i d s s' r} (hr : r ∈ P.internals) (h : r s s') : SysStep has cut P (i, d, s) (i, d, s')

theorem system_step {s s' : SysState S} :
    (∃ r ∈ (system P prog data has cut).toModule.internals, r s s') ↔ SysStep has cut P s s' := by
  obtain ⟨⟨mi, ai⟩, ⟨md, ad⟩, s⟩ := s
  obtain ⟨⟨mi', ai'⟩, ⟨md', ad'⟩, s'⟩ := s'
  simp only [Design.toModule, withPorts_internals, system, List.map_cons, List.map_nil,
    fireM_single]
  constructor
  · rintro ⟨r, hr, h⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl) | hr
    all_goals first
      | simp [fire, fireEv, Action.events, exists_vals_succ, Ev.ref, List.perm_pair_iff,
          evStep_product, memory, CM.sum, CM.readsBeforeWrite, PortList.Fires] at h
      | simp [memory, product] at hr
    · obtain ⟨_, _, ⟨⟨h, rfl, rfl⟩, a, ⟨rfl, ⟨⟩⟩, w, hw, rfl, rfl⟩ |
        ⟨⟨a, ⟨rfl, ⟨⟩⟩, w, hw, rfl, rfl⟩, h, rfl, rfl⟩⟩ := h <;>
      · obtain rfl := hw a rfl
        exact .ireq h
    · obtain ⟨_, _, ⟨⟨a, ⟨rfl, ⟨⟩⟩, rfl, rfl⟩, h, rfl, rfl⟩ |
        ⟨⟨h, rfl, rfl⟩, a, ⟨rfl, ⟨⟩⟩, rfl, rfl⟩⟩ := h <;> exact .iresp h
    · obtain ⟨_, _, ⟨⟨h, rfl, rfl⟩, a, ⟨rfl, ⟨⟩⟩, w, hw, rfl, rfl⟩ |
        ⟨a, w, ⟨⟨rfl, ⟨⟩⟩, hw⟩, ⟨h, rfl, rfl⟩, rfl, rfl⟩⟩ := h <;> exact .dreq h hw
    · obtain ⟨_, _, ⟨⟨⟨a, ⟨rfl, ⟨⟩⟩, rfl⟩, rfl, rfl⟩, h, rfl⟩ |
        ⟨⟨h, rfl, rfl⟩, a, ⟨rfl, ⟨⟩⟩, rfl, rfl⟩⟩ := h <;> exact .dresp h
    · obtain ⟨r, hr, rfl⟩ := hr
      obtain ⟨⟨h, ⟨⟩⟩, ⟨⟩⟩ := h
      exact .cpu hr h
  · rintro (h | h | ⟨h, hw⟩ | h | ⟨hr, h⟩)
    · refine ⟨_, List.mem_append_left _ (List.mem_cons_self ..), ?_⟩
      simp [fire, fireEv, Action.events, exists_vals_succ, Ev.ref, List.perm_pair_iff,
        evStep_product, memory, CM.sum, CM.readsBeforeWrite, PortList.Fires]
      grind [loads_word, write_word]
    · refine ⟨_, List.mem_append_left _ (.tail _ (List.mem_cons_self ..)), ?_⟩
      simp [fire, fireEv, Action.events, exists_vals_succ, Ev.ref, List.perm_pair_iff,
        evStep_product, memory, CM.sum, CM.readsBeforeWrite, PortList.Fires]
      grind
    · refine ⟨_, List.mem_append_left _ (.tail _ (.tail _ (List.mem_cons_self ..))), ?_⟩
      simp [fire, fireEv, Action.events, exists_vals_succ, Ev.ref, List.perm_pair_iff,
        evStep_product, memory, CM.sum, CM.readsBeforeWrite, PortList.Fires]
      grind
    · refine ⟨_, List.mem_append_left _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self ..)))), ?_⟩
      simp [fire, fireEv, Action.events, exists_vals_succ, Ev.ref, List.perm_pair_iff,
        evStep_product, memory, CM.sum, CM.readsBeforeWrite, PortList.Fires]
      grind
    · exact ⟨liftR' (liftR' _), List.mem_append_right _ (by simp [memory, product]; exact ⟨_, hr, rfl⟩),
        ⟨h, rfl⟩, rfl⟩

theorem system_inp {q v} {s s' : SysState S} :
    (system P prog data has cut).toModule.evStep (.inp q v) s s' ↔
      q = ↑"mmio_resp" ∧ s'.1 = s.1 ∧ s'.2.1 = s.2.1 ∧
        P.evStep (.inp ↑"mmio_resp" v) s.2.2 s'.2.2 := by
  obtain ⟨i, d, s⟩ := s
  obtain ⟨i', d', s'⟩ := s'
  by_cases h : q = ↑"mmio_resp"
  · subst h
    rw [Design.toModule, evStep_withPorts_leftover_inp (q := ↑"mmio_resp") (by simp [system])]
    simp [system, evStep_product, Ev.ref, memory]
    grind
  · have h' : (system P prog data has cut).ins.lookup q = none := by simp [system, lookup_cons_ite, h]
    simp [Design.toModule, evStep_withPorts_inp_none h', h]

theorem system_out {q v} {s s' : SysState S} :
    (system P prog data has cut).toModule.evStep (.out q v) s s' ↔
      q = ↑"mmio_req" ∧ s'.1 = s.1 ∧ s'.2.1 = s.2.1 ∧
        P.evStep (.out ↑"mmio_req" v) s.2.2 s'.2.2 := by
  obtain ⟨i, d, s⟩ := s
  obtain ⟨i', d', s'⟩ := s'
  by_cases h : q = ↑"mmio_req"
  · subst h
    rw [Design.toModule, evStep_withPorts_leftover_out (q := ↑"mmio_req") (by simp [system])]
    simp [system, evStep_product, Ev.ref, memory]
    grind
  · have h' : (system P prog data has cut).outs.lookup q = none := by simp [system, lookup_cons_ite, h]
    simp [Design.toModule, evStep_withPorts_out_none h', h]

end

/-! ## The load buffer tells the truth

`Settled has b ans m M`: the memory now contains `m`, and `M` once it has run the requests that
are still in the buffer.  Every word that the buffer keeps, now or later, is the one in `M`. -/

section

variable {Q : Type} [Request Q] {has : Word → Bool} {cut : Word → Word} {b b' : LoadBuffer Q} {ans : List Word} {m M : Mem}

/-- The requests `l` are not sent yet, and `due` is what the buffer waits for. -/
def Unsent (has : Word → Bool) (cut : Word → Word) (M : Mem) : Mem → List (Option Word) → List Q → Prop
  | m, [], [] => m = M
  | m, d :: due, q :: l =>
    (∀ a, d = some a → Request.loads q = some a ∧ (has a = true → m (cut a) = M (cut a))) ∧ Unsent has cut M (Request.write m q cut) due l
  | _, _, _ => False

def Settled (has : Word → Bool) (cut : Word → Word) (b : LoadBuffer Q) (ans : List Word) (m M : Mem) : Prop :=
  (∀ x ∈ b.kept, has x.1 = true → x.2 = M (cut x.1)) ∧ ∃ d₁ d₂, b.due = d₁ ++ d₂ ∧
    List.Forall₂ (fun d w => ∀ a, d = some a → has a = true → w = M (cut a)) d₁ ans ∧ Unsent has cut M m d₂ b.out

theorem Unsent.ask {q : Q} {d : Option Word} {M' : Mem} {f : Option Word → Option Word}
    (hf : ∀ x a, f x = some a → x = some a ∧ M' (cut a) = M (cut a)) (hM : M' = Request.write M q cut)
    (hd : ∀ a, d = some a → Request.loads q = some a ∧ M (cut a) = M' (cut a)) {due l}
    (h : Unsent has cut M m due l) : Unsent has cut M' m (due.map f ++ [d]) (l ++ [q]) := by
  induction due generalizing m l with
  | nil => cases l <;> simp_all [Unsent]
  | cons x due ih =>
    cases l with
    | nil => simp [Unsent] at h
    | cons q' l =>
      refine ⟨fun a ha => ?_, ih h.2⟩
      obtain ⟨hx, hMa⟩ := hf x a ha
      grind [h.1 a hx]

/-- A new request.  `f` says which loads are discarded: those that would now be wrong. -/
theorem Settled.ask {q : Q} {d : Option Word} {M' : Mem} {f : Option Word → Option Word}
    {kept : List (Word × Word)} (h : Settled has cut b ans m M)
    (hf : ∀ x a, f x = some a → x = some a ∧ M' (cut a) = M (cut a)) (hM : M' = Request.write M q cut)
    (hd : ∀ a, d = some a → Request.loads q = some a ∧ M (cut a) = M' (cut a))
    (hk : ∀ x ∈ kept, x ∈ b.kept ∧ M' (cut x.1) = M (cut x.1)) :
    Settled has cut ⟨b.out ++ [q], b.due.map f ++ [d], kept⟩ ans m M' := by
  obtain ⟨h₁, d₁, d₂, hdue, h₂, h₃⟩ := h
  refine ⟨by grind, d₁.map f, d₂.map f ++ [d], by simp [hdue], ?_, h₃.ask hf hM hd⟩
  exact List.forall₂_map_left_iff.mpr (h₂.imp fun x w hw a ha => by grind)

theorem Settled.send {q : Q} (h : Settled has cut b ans m M) (hs : b.Send q b') {w : Word}
    (hw : ∀ a, Request.loads q = some a → has a = true → w = m (cut a)) :
    Settled has cut b' (ans ++ [w]) (Request.write m q cut) M := by
  obtain ⟨l, hl, rfl⟩ := hs
  obtain ⟨h₁, d₁, _ | ⟨d, d₂⟩, hdue, h₂, h₃⟩ := h
  · simp [hl, Unsent] at h₃
  · rw [hl] at h₃
    refine ⟨h₁, d₁ ++ [d], d₂, by simp [hdue], ?_, h₃.2⟩
    exact List.rel_append h₂ (.cons (by grind [h₃.1]) .nil)

theorem Settled.answer {w : Word} (h : Settled has cut b (w :: ans) m M) (hs : b.Answer w b') :
    Settled has cut b' ans m M := by
  obtain ⟨d, l, hl, rfl⟩ := hs
  obtain ⟨h₁, _, d₂, hdue, h₂, h₃⟩ := h
  cases h₂ with
  | cons h h₂ =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hl.symm.trans hdue
    refine ⟨?_, _, d₂, rfl, h₂, h₃⟩
    cases d <;> simp <;> grind

theorem Settled.early {q : Q} {a} (h : Settled has cut b ans m M) (hq : Request.loads q = some a) :
    Settled has cut (b.ask q (some a)) ans m M := by
  simpa [LoadBuffer.ask] using h.ask (f := id) (d := some a) (kept := b.kept) (by simp)
    (Request.write_load hq).symm (by grind) (by simp)

end

/-- After a store, the loads that are left are those of other addresses. -/
theorem Settled.store {has : Word → Bool} {cut : Word → Word} {ans : List Word} {m M : Mem} {b : LoadBuffer DMemReq} {q : DMemReq} (h : Settled has cut b ans m M)
    (hq : q.we = true) :
    Settled has cut ((b.forget q.addr cut).ask q none) ans m (Request.write M q cut) := by
  have hM : ∀ a, cut a ≠ cut q.addr → Request.write M q cut (cut a) = M (cut a) := by
    simp +contextual [Request.write, writeWord, hq]
  exact h.ask (by grind) rfl (by simp) (by simp [LoadBuffer.forget]; grind)

/-! ## The generalized specification is valid -/

/-- The two cores are always in the same state.  The memories of `simple` have run all the
requests, and wait for nothing. -/
inductive Same (has : Word → Bool) (cut : Word → Word) : SysState Generalized → SysState MulticycleState → Prop
  | mk {mi ai md ad c ib db Mi Md} (hi : Settled (fun _ => true) id ib ai mi Mi) (hd : Settled has cut db ad md Md) :
      Same has cut ((mi, ai), (md, ad), ⟨c, ib, db⟩) ((Mi, []), (Md, []), c)

variable {dev : Word → Bool} {prog data : Mem} {has : Word → Bool} {cut : Word → Word}

instance : MatchInterface (system (generalized dev cut) prog data has cut).toModule
    (system (simple dev) prog data has cut).toModule := by
  apply MatchInterface_simpler <;> intro p <;> rfl

/-- What the simple system does when the other one takes a step: nothing for an early load,
and a whole transaction when the core takes a word that is kept. -/
theorem same_step {s s' t} (h' : Same has cut s t) (hs : SysStep has cut (generalized dev cut) s s') :
    ∃ t', Relation.ReflTransGen (SysStep has cut (simple dev)) t t' ∧ Same has cut s' t' := by
  cases hs with
  | ireq h =>
    obtain ⟨hi, hd⟩ := h'
    obtain ⟨_, ⟨⟩, b, hb, rfl⟩ := generalized_out.mp h
    exact ⟨_, .refl, .mk (hi.send hb (by simp [Request.loads])) hd⟩
  | iresp h =>
    obtain ⟨hi, hd⟩ := h'
    obtain ⟨_, ⟨⟩, b, hb, rfl⟩ := generalized_inp.mp h
    exact ⟨_, .refl, .mk (hi.answer hb) hd⟩
  | dreq h hw =>
    obtain ⟨hi, hd⟩ := h'
    obtain ⟨_, ⟨⟩, b, hb, rfl⟩ := generalized_out.mp h
    exact ⟨_, .refl, .mk hi (hd.send hb hw)⟩
  | dresp h =>
    obtain ⟨hi, hd⟩ := h'
    obtain ⟨_, ⟨⟩, b, hb, rfl⟩ := generalized_inp.mp h
    exact ⟨_, .refl, .mk hi (hd.answer hb)⟩
  | cpu hr h =>
    obtain ⟨hi, hd⟩ := h'
    simp only [generalized, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨c, hc, rfl⟩ := h
      exact ⟨_, .single (.cpu (by simp [simple]) hc), .mk hi hd⟩
    · obtain ⟨_, ⟨q, a, hq, rfl⟩, rfl⟩ := h
      exact ⟨_, .refl, .mk (hi.early hq) hd⟩
    · obtain ⟨_, ⟨q, a, hq, rfl⟩, rfl⟩ := h
      exact ⟨_, .refl, .mk hi (hd.early hq)⟩
    · obtain ⟨a, w, c, c', h₁, hk, h₂, rfl⟩ := h
      have hw := hi.1 _ hk rfl
      dsimp only at hw
      subst hw
      exact ⟨_, .tail (.single (.ireq (simple_out.mpr ⟨_, rfl, h₁⟩)))
        (.iresp (simple_inp.mpr ⟨_, rfl, h₂⟩)), .mk hi hd⟩
    · obtain ⟨q, w, c, c', h₁, hq, hdev, hk, h₂, rfl⟩ := h
      have hw := hd.1 _ hk
      have hl : Request.loads q = some q.addr := by simp [Request.loads, hq]
      refine ⟨_, .tail (.single (.dreq (simple_out.mpr ⟨_, rfl, hdev, h₁⟩) (w := w) ?_))
        (.dresp (simple_inp.mpr ⟨_, rfl, h₂⟩)), ?_⟩
      · simpa [hl] using hw
      · rw [Request.write_load hl]
        exact .mk hi hd
    · obtain ⟨q, w, c, c', h₁, hq, hdev, h₂, rfl⟩ := h
      refine ⟨_, .tail (.single (.dreq (w := w) (simple_out.mpr ⟨_, rfl, hdev, h₁⟩) ?_))
        (.dresp (simple_inp.mpr ⟨_, rfl, h₂⟩)), .mk hi (hd.store hq)⟩
      simp [Request.loads, hq]

/-- **The extra loads cannot be seen by the devices.** -/
theorem valid {cm : CM String} : (system (generalized dev cut) prog data has cut).toModule ⊑[cm]
    (system (simple dev) prog data has cut).toModule := by
  refine ⟨inferInstance, Same has cut, refines_cm_of_lockstep ?_ ?_, ?_⟩
  · rintro (⟨q, v⟩ | ⟨q, v⟩) _ _ ⟨i, d, s⟩ ⟨hi, hd⟩ he
    · obtain ⟨rfl, rfl, rfl, he⟩ := system_inp.mp he
      obtain ⟨w, rfl, c, hc, rfl⟩ := generalized_inp.mp he
      exact ⟨(_, _, c), system_inp.mpr ⟨rfl, rfl, rfl, simple_inp.mpr ⟨_, rfl, hc⟩⟩, .mk hi hd⟩
    · obtain ⟨rfl, rfl, rfl, he⟩ := system_out.mp he
      obtain ⟨q, rfl, hq, c, hc, rfl⟩ := generalized_out.mp he
      exact ⟨(_, _, c), system_out.mpr ⟨rfl, rfl, rfl, simple_out.mpr ⟨_, rfl, hq, hc⟩⟩, .mk hi hd⟩
  · intro r hr s t s' h hs
    obtain ⟨t', ht, h'⟩ := same_step h (system_step.mp ⟨r, hr, hs⟩)
    refine ⟨t', ?_, h'⟩
    clear h h'
    induction ht using Relation.ReflTransGen.head_induction_on with
    | refl => exact .done _
    | head h _ ih =>
      obtain ⟨r, hr, h⟩ := system_step.mpr h
      exact .step _ _ _ r hr h ih
  · rintro ⟨_, _, _⟩ ⟨rfl, rfl, c, hc, rfl⟩
    have start : ∀ {Q} [Request Q] {has : Word → Bool} {cut : Word → Word} {m : Mem}, Settled has cut ({} : LoadBuffer Q) [] m m :=
      ⟨by simp, [], [], rfl, .nil, rfl⟩
    exact ⟨((prog, []), (data, []), c), ⟨rfl, rfl, hc⟩, .mk start start⟩

/-- A processor that implements `generalized` gives a system that runs one instruction at a
time, as far as the devices can see. -/
theorem system_correct {I : Type} {P : Module String I}
    (h : P ⊑[CM.readsBeforeWrite] generalized dev cut) :
    (system P prog data has cut).toModule ⊑[(system (simple dev) prog data has cut).matrix]
      (system (simple dev) prog data has cut).toModule :=
  have h' := system_refines (prog := prog) (data := data) h
  refines_cm_trans h' valid

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.system_refines
#print axioms Graphiti.AtomicActions.Rv32.valid
