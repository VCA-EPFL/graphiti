/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Flow
import Graphiti.Projects.AtomicActions.Examples.Rv32.System

/-!
# The pipelined processor is correct

`pipeline_refines`: the processor of `Pipeline.lean` implements `generalized`, relative to
every matrix.  Nothing is said about memories in the proof.  With `system_correct`, a system
with this processor implements the one that runs one instruction at a time
(`pipeline_correct`).

**When does an instruction happen?**  When it commits: the spec then takes it from its
buffer, and runs it.  A request to a device happens when it leaves the processor.  A fetch
and an early load of the pipeline are early loads of the spec.  Nobody sees the other rules.
-/

namespace Graphiti.AtomicActions.Rv32

open Module
open RTLIL.GeneralizedRV32ISpec

namespace Pipeline

/-! ## Where the spec is -/

/-- The core of the spec is at the oldest entry of `e`.  The state of `mm` says how far a
request to a device is. -/
inductive At (dev : Word → Bool) (kept : List (Word × Word)) (want : Word) (x : Regs) :
    Client DMemReq Unit Word → List Todo → MulticycleState → Prop
  | idle {pc e} (h : Flow kept x pc e want) : At dev kept want x .idle e ⟨⟨pc, x⟩, .fetch⟩
  | asked {q r e c s next} (hq : dev q.addr = true) (h : multicycleDbusReq c q s)
      (hs : ∀ w, multicycleDbusResp s w ⟨⟨next, writeReg x r.rd (r.value w)⟩, .fetch⟩)
      (hf : ∀ v, Flow kept (writeReg x r.rd v) next e want) :
      At dev kept want x (.asked q ()) (.mem q r :: e) c
  | waiting {q r e s next} (hq : dev q.addr = true)
      (hs : ∀ w, multicycleDbusResp s w ⟨⟨next, writeReg x r.rd (r.value w)⟩, .fetch⟩)
      (hf : ∀ v, Flow kept (writeReg x r.rd v) next e want) :
      At dev kept want x (.waiting ()) (.mem q r :: e) s
  | answered {q r e w next} (hq : dev q.addr = true)
      (hf : ∀ v, Flow kept (writeReg x r.rd v) next e want) :
      At dev kept want x (.answered () w) (.mem q r :: e)
        ⟨⟨next, writeReg x r.rd (r.value w)⟩, .fetch⟩

section

variable {dev : Word → Bool} {kept kept' : List (Word × Word)} {want next : Word} {x : Regs}
  {mm : Client DMemReq Unit Word} {e : List Todo} {t : Todo} {c : MulticycleState}

theorem At.mono (h : At dev kept want x mm e c) (hk : ∀ y ∈ kept, y ∈ kept') :
    At dev kept' want x mm e c := by
  cases h with
  | idle h => exact .idle (h.mono hk)
  | asked hq h hs hf => exact .asked hq h hs fun v => (hf v).mono hk
  | waiting hq hs hf => exact .waiting hq hs fun v => (hf v).mono hk
  | answered hq hf => exact .answered hq fun v => (hf v).mono hk

theorem At.push (h : At dev kept want x mm e c)
    (ht : ∀ x', Upto (e.map Todo.dst) x x' → Leads kept x' want t next) :
    At dev kept next x mm (e ++ [t]) c := by
  cases h with
  | idle h => exact .idle (h.push ht)
  | asked hq h hs hf => exact .asked hq h hs fun v => (hf v).push fun x' hx => ht x' (hx.write (.inr rfl))
  | waiting hq hs hf => exact .waiting hq hs fun v => (hf v).push fun x' hx => ht x' (hx.write (.inr rfl))
  | answered hq hf => exact .answered hq fun v => (hf v).push fun x' hx => ht x' (hx.write (.inr rfl))

end

/-- The registers that the instructions in flight write.  A dropped one writes `x0`. -/
def dsts (e : List Todo) (d : List Token) : List (BitVec 5) := e.map Todo.dst ++ d.map (rd ·.1.2)

/-- The scoreboard has the register that each instruction in flight writes. -/
abbrev Marks (marks regs : List (BitVec 5)) : Prop :=
  List.Forall₂ (fun m r => r = 0#5 ∨ r = m) marks regs

/-- - `hi`, `hd`: what was fetched, and the instructions that have read their registers;
- `hm`: the scoreboard;
- `ha`: what is left to do for those that ran;
- `hl`, `hk`: each early load in `e` has its answer, or waits for one, in order;
- `hp`: no early load went before an older store to its address. -/
inductive Rel (dev : Word → Bool) : State → Generalized → Prop
  | mk {guess want iout idue got ikept dout ddue dgot dkept mm x marks d e c}
      (hi : ∀ y ∈ got, y ∈ ikept) (hd : Ready ikept x (e.map Todo.dst) d)
      (hm : Marks marks (dsts e d)) (ha : At dev ikept want x mm e c)
      (hl : e.filterMap (Todo.loads dev) = dgot.map Prod.fst ++ ddue.filterMap id)
      (hk : ∀ y ∈ dgot, y ∈ dkept) (hp : e.Pairwise (Todo.Passes dev)) :
      Rel dev (st (guess, want) ⟨iout, idue, got⟩ ⟨dout, ddue, dgot⟩ mm (x, marks) d e)
        ⟨c, ⟨iout, idue, ikept⟩, ⟨dout, ddue, dkept⟩⟩

instance {dev : Word → Bool} : MatchInterface (pipeline dev).toModule (generalized dev) := by
  apply MatchInterface_simpler <;> intro p <;> rfl

section

variable {dev : Word → Bool} {s s' : State} {g : Generalized}

/-! ## The ports -/

theorem Rel.inp {q v} (h : Rel dev s g) (hs : (pipeline dev).toModule.evStep (.inp q v) s s') :
    ∃ g', (generalized dev).evStep (.inp q v) g g' ∧ Rel dev s' g' := by
  obtain ⟨hi, hd, hm, ha, hl, hk, hp⟩ := h
  replace hs := pipeline_inp.mp hs
  simp only [PortList.Fires] at hs
  split at hs
  · obtain ⟨w, rfl, a, l, rfl, rfl⟩ := hs
    subst q
    refine ⟨_, generalized_inp.mpr ⟨w, rfl, _, ⟨a, l, rfl, rfl⟩, rfl⟩, .mk ?_ ?_ hm ?_ hl hk hp⟩
    · grind
    · exact hd.mono (by grind)
    · exact ha.mono (by grind)
  split at hs
  · obtain ⟨w, rfl, a, l, rfl, rfl⟩ := hs
    subst q
    refine ⟨_, generalized_inp.mpr ⟨w, rfl, _, ⟨a, l, rfl, rfl⟩, rfl⟩, .mk hi hd hm ha ?_ ?_ hp⟩
    · cases a <;> simp [hl]
    · grind
  split at hs
  · obtain ⟨w, rfl, rfl, rfl⟩ := hs
    subst q
    cases ha with
    | waiting hq hs hf =>
      exact ⟨_, generalized_inp.mpr ⟨w, rfl, _, hs w, rfl⟩, .mk hi hd hm (.answered hq hf) hl hk hp⟩
  · exact hs.elim

theorem Rel.out {q v} (h : Rel dev s g) (hs : (pipeline dev).toModule.evStep (.out q v) s s') :
    ∃ g', (generalized dev).evStep (.out q v) g g' ∧ Rel dev s' g' := by
  obtain ⟨hi, hd, hm, ha, hl, hk, hp⟩ := h
  replace hs := pipeline_out.mp hs
  simp only [PortList.Fires] at hs
  split at hs
  · obtain ⟨a, rfl, _, ⟨l, rfl, rfl⟩, rfl⟩ := hs
    subst q
    exact ⟨_, generalized_out.mpr ⟨a, rfl, _, ⟨l, rfl, rfl⟩, rfl⟩, .mk hi hd hm ha hl hk hp⟩
  split at hs
  · obtain ⟨a, rfl, _, ⟨l, rfl, rfl⟩, rfl⟩ := hs
    subst q
    exact ⟨_, generalized_out.mpr ⟨a, rfl, _, ⟨l, rfl, rfl⟩, rfl⟩, .mk hi hd hm ha hl hk hp⟩
  split at hs
  · obtain ⟨a, rfl, rfl, rfl⟩ := hs
    subst q
    cases ha with
    | asked hq h hs hf =>
      exact ⟨_, generalized_out.mpr ⟨a, rfl, hq, _, h, rfl⟩, .mk hi hd hm (.waiting hq hs hf) hl hk hp⟩
  · exact hs.elim

/-! ## The rules before commit -/

theorem Upto.reads {m : List (BitVec 5)} {x x' : Regs} {r} (h : Upto m x x')
    (hr : ∀ a ∈ m, a = 0#5 ∨ a ≠ r) : readReg x' r = readReg x r := by
  by_cases h0 : r = 0#5
  · simp [h0]
  · exact h r fun hm => by grind

/-- `decode`: the scoreboard says that nobody in flight writes the two registers. -/
theorem Rel.decode {p ib db mm x d e l} {f : Fetched} (h : Rel dev (st p ib db mm x d e) g)
    (hf : ib.kept = f :: l) (hx : ∀ r ∈ x.2, r = 0#5 ∨ r ≠ rs1 f.2 ∧ r ≠ rs2 f.2) :
    Rel dev (st p { ib with kept := l } db mm (x.1, x.2 ++ [rd f.2])
      (d ++ [(f, readReg x.1 (rs1 f.2), readReg x.1 (rs2 f.2))]) e) g := by
  obtain ⟨hi, hd, hm, ha, hl, hk, hp⟩ := h
  obtain rfl : _ = _ := hf
  have hw : ∀ r ∈ dsts e d, r = 0#5 ∨ r ≠ rs1 f.2 ∧ r ≠ rs2 f.2 := by
    generalize dsts e d = l at hm
    clear * - hm hx
    dsimp only at hx
    induction hm with
    | nil => simp
    | cons h _ ih =>
      simp only [List.forall_mem_cons] at hx ⊢
      exact ⟨by grind, ih hx.2⟩
  refine .mk (by grind) (hd.push (by grind) fun x' h' => ?_) ?_ ha hl hk hp
  · rw [token, h'.reads (by grind [dsts]), h'.reads (by grind [dsts])]
  · simpa [dsts, ← List.append_assoc] using List.rel_append hm (.cons (.inr rfl) .nil)

theorem Marks.skip {marks l l' r} (h : Marks marks (l ++ r :: l')) : Marks marks (l ++ 0#5 :: l') := by
  induction l generalizing marks with
  | nil => cases h with | cons _ h => exact .cons (.inl rfl) h
  | cons _ _ ih => cases h with | cons h h' => exact .cons h (ih h')

/-- `drop`: the instruction becomes a write to `x0`. -/
theorem Rel.drop {p ib db mm x d e t v} (h : Rel dev (st p ib db mm x (t :: d) e) g) :
    Rel dev (st p ib db mm x d (e ++ [.write 0#5 v])) g := by
  obtain ⟨hi, hd, hm, ha, hl, hk, hp⟩ := h
  refine .mk hi (hd.2.2.weaken fun y hy r hr => ?_) ?_ (ha.push fun _ _ => .inl ⟨rfl, _, rfl⟩) ?_ hk ?_
  · by_cases h0 : r = 0#5
    · simp [h0]
    · exact hy r (by simp_all [Todo.dst])
  · simpa [dsts, Todo.dst] using Marks.skip hm
  · simp [hl, Todo.loads]
  · simp [List.pairwise_append, hp, Todo.Passes, Todo.loads]

/-- `exec` and `load`: the oldest instruction in `d` runs.  `l` is for the memory. -/
theorem Rel.run {guess want ib db mm x d e t a next guess' c ibuf dbuf out l}
    (h : Rel dev (st (guess, want) ib db mm x (t :: d) e) ⟨c, ibuf, dbuf⟩)
    (ht : Steps t (want, next) a) (hp' : ∀ y ∈ e, y.Passes dev a)
    (hl' : l.filterMap id = (a.loads dev).toList) :
    Rel dev (st (guess', next) ib ⟨out, db.due ++ l, db.kept⟩ mm x d (e ++ [a]))
      ⟨c, ibuf, ⟨out, dbuf.due ++ l, dbuf.kept⟩⟩ := by
  obtain ⟨hi, hd, hm, ha, hl, hk, hp⟩ := h
  obtain ⟨hk', ho, hd⟩ := hd
  have hw : want = t.1.1 := by grind [Steps]
  subst hw
  refine .mk hi ?_ ?_ (ha.push fun x' hx => .inr ⟨t.1.2, hk', ho x' hx ▸ ht⟩) ?_ hk ?_
  · simpa [ht.dst] using hd
  · simpa [dsts, ht.dst] using hm
  · simp only [List.filterMap_append, hl, hl', List.append_assoc]
    cases h : a.loads dev <;> simp [h]
  · simpa [List.pairwise_append, hp] using hp'

/-! ## The rules that commit -/

abbrev Free (dev : Word → Bool) := existSR (generalized dev).internals

/-- The spec takes the next instruction from its buffer. -/
theorem free_fetch {x : Regs} {pc i ib db} (h : (pc, i) ∈ ib.kept) :
    Free dev ⟨⟨⟨pc, x⟩, .fetch⟩, ib, db⟩ ⟨⟨⟨pc, x⟩, .exec i⟩, ib, db⟩ :=
  .step _ _ _ Generalized.fetch (by simp [generalized])
    ⟨pc, i, _, _, ⟨rfl, rfl, rfl⟩, h, ⟨rfl, rfl⟩, rfl⟩ (.done _)

/-- What stays true when the oldest entry leaves. -/
theorem pop {kept} {x : Regs} {t : Todo} {e d m l v} (hd : Ready kept x ((t :: e).map Todo.dst) d)
    (hm : Marks (m :: l) (dsts (t :: e) d)) :
    Ready kept (writeReg x t.dst v) (e.map Todo.dst) d ∧ Marks l (dsts e d) := by
  refine ⟨hd.weaken fun y hy => hy.write (.inr rfl), ?_⟩
  cases hm with | cons _ h => exact h

theorem Rel.retire {p ib db mm x d e r v m l}
    (h : Rel dev (st p ib db mm (x, m :: l) d (.write r v :: e)) g) :
    ∃ g', Free dev g g' ∧ Rel dev (st p ib db mm (writeReg x r v, l) d e) g' := by
  obtain ⟨hi, hd, hm, ha, hl, hk, hp⟩ := h
  obtain ⟨hd', hm'⟩ := pop (v := v) hd hm
  cases ha with
  | idle hf =>
    obtain ⟨next, ⟨rfl, v, ⟨⟩⟩ | ⟨i, hi', ht⟩, hf⟩ := hf
    · refine ⟨_, .done _, .mk hi hd' hm' ?_ hl hk hp.of_cons⟩
      simpa [Todo.dst] using At.idle (hf v)
    · exact ⟨_, existSR_transitive _ _ _ _ (free_fetch hi') (.step _ _ _ Generalized.exec
        (by simp [generalized]) ⟨_, ht.write, rfl⟩ (.done _)), .mk hi hd' hm' (.idle (hf v)) hl hk hp.of_cons⟩

theorem loads_mem {q r} (h : ((Todo.mem q r).loads dev).isSome) :
    q.we = false ∧ dev q.addr = false ∧ (Todo.mem q r).loads dev = some q.addr := by
  grind [Todo.loads]

theorem stores_mem {q r} (h : ((Todo.mem q r).stores dev).isSome) : q.we = true ∧
    dev q.addr = false ∧ (Todo.mem q r).stores dev = some q.addr ∧ (Todo.mem q r).loads dev = none := by
  grind [Todo.loads, Todo.stores]

theorem Rel.loaded {p ib db mm x d e q r m l y k}
    (h : Rel dev (st p ib db mm (x, m :: l) d (.mem q r :: e)) g)
    (hq : ((Todo.mem q r).loads dev).isSome) (hy : db.kept = y :: k) :
    ∃ g', Free dev g g' ∧
      Rel dev (st p ib { db with kept := k } mm (writeReg x r.rd (r.value y.2), l) d e) g' := by
  obtain ⟨hwe, hdev, hq⟩ := loads_mem hq
  obtain ⟨hi, hd, hm, ha, hl, hk, hp⟩ := h
  obtain ⟨hd', hm'⟩ := pop (v := r.value y.2) hd hm
  obtain rfl : _ = _ := hy
  obtain ⟨hya, hl⟩ : q.addr = y.1 ∧ _ := by simpa [hq] using hl
  cases ha with
  | idle hf =>
    obtain ⟨next, ⟨rfl, v, ⟨⟩⟩ | ⟨i, hi', ht⟩, hf⟩ := hf
    obtain ⟨s, h₁, h₂⟩ := ht.mem
    exact ⟨_, existSR_transitive _ _ _ _ (free_fetch hi') (.step _ _ _ (Generalized.load dev)
      (by simp [generalized]) ⟨q, y.2, _, _, h₁, hwe, hdev, hya ▸ hk y (by simp), h₂ _, rfl⟩ (.done _)),
      .mk hi hd' hm' (.idle (hf _)) hl (by grind) hp.of_cons⟩
  | _ => simp_all

/-- Behind a store, no early load of its address is in flight: there is nothing to discard. -/
theorem no_load {s : Todo} {e got a} {due : List (Option Word)} (hp : (s :: e).Pairwise (Todo.Passes dev))
    (hs : s.stores dev = some a) (hl : e.filterMap (Todo.loads dev) = got ++ due.filterMap id) :
    a ∉ got ∧ due.map (fun d => if d = some a then none else d) = due := by
  have h : a ∉ got ++ due.filterMap id := by
    rw [← hl, List.mem_filterMap]
    rintro ⟨t, ht, h⟩
    exact (List.pairwise_cons.mp hp).1 t ht a h hs
  simp only [List.mem_append, List.mem_filterMap, id, not_or] at h
  exact ⟨h.1, (List.map_congr_left (g := id) (by grind)).trans (List.map_id _)⟩

theorem Rel.store {p ib db mm x d e q r m l}
    (h : Rel dev (st p ib db mm (x, m :: l) d (.mem q r :: e)) g)
    (hq : ((Todo.mem q r).stores dev).isSome) :
    ∃ g', Free dev g g' ∧ Rel dev (st p ib (db.ask q (Request.loads q)) mm (x, l) d e) g' := by
  obtain ⟨hwe, hdev, hs, hq⟩ := stores_mem hq
  obtain ⟨hi, hd, hm, ha, hl, hk, hp⟩ := h
  obtain ⟨hd', hm'⟩ := pop (v := r.value 0#32) hd hm
  simp only [List.filterMap_cons, hq] at hl
  obtain ⟨hk', hdue⟩ := no_load hp hs hl
  cases ha with
  | idle hf =>
    obtain ⟨next, ⟨rfl, v, ⟨⟩⟩ | ⟨i, hi', ht⟩, hf⟩ := hf
    obtain ⟨s, h₁, h₂⟩ := ht.mem
    have h0 : r.rd = 0#5 := ht.store hwe
    simp only [Todo.dst, h0, writeReg_zero] at hd' hf
    refine ⟨_, existSR_transitive _ _ _ _ (free_fetch hi') (.step _ _ _ (Generalized.store dev)
      (by simp [generalized]) ⟨q, 0#32, _, _, h₁, hwe, hdev, h₂ _, rfl⟩ (.done _)), ?_⟩
    simp only [LoadBuffer.forget, LoadBuffer.ask, hdue, Request.loads, hwe, ite_true]
    refine .mk hi hd' hm' ?_ (by simp [hl]) (by grind) hp.of_cons
    simpa [h0] using At.idle (dev := dev) (hf 0#32)
  | _ => simp_all

theorem Rel.device {p ib db x d e q r}
    (h : Rel dev (st p ib db .idle x d (.mem q r :: e)) g) (hq : dev q.addr = true) :
    ∃ g', Free dev g g' ∧ Rel dev (st p ib db (.asked q ()) x d (.mem q r :: e)) g' := by
  obtain ⟨hi, hd, hm, ha, hl, hk, hp⟩ := h
  cases ha with
  | idle hf =>
    obtain ⟨next, ⟨rfl, v, ⟨⟩⟩ | ⟨i, hi', ht⟩, hf⟩ := hf
    obtain ⟨s, h₁, h₂⟩ := ht.mem
    exact ⟨_, free_fetch hi', .mk hi hd hm (.asked hq h₁ h₂ hf) hl hk hp⟩

theorem Rel.finish {p ib db x d e q r m l w}
    (h : Rel dev (st p ib db (.answered () w) (x, m :: l) d (.mem q r :: e)) g) :
    Rel dev (st p ib db .idle (writeReg x r.rd (r.value w), l) d e) g := by
  obtain ⟨hi, hd, hm, ha, hl, hk, hp⟩ := h
  obtain ⟨hd', hm'⟩ := pop (v := r.value w) hd hm
  cases ha with
  | answered hq hf => exact .mk hi hd' hm' (.idle (hf _)) (by simpa [Todo.loads, hq] using hl) hk hp.of_cons

/-! ## The refinement -/

theorem Rel.rule {a} (h : Rel dev s g) (hr : a ∈ (pipeline dev).rules)
    (hs : (body dev).fire (bodyCM dev) a s s') : ∃ g', Free dev g g' ∧ Rel dev s' g' := by
  have h' := h
  obtain ⟨hi, hd, hm, ha, hl, hk, hp⟩ := h'
  simp only [pipeline, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl := fetch_fire.mp hs
    exact ⟨_, .step _ _ _ Generalized.earlyFetch (by simp [generalized]) ⟨_, ⟨_, _, rfl, rfl⟩, rfl⟩
      (.done _), .mk hi hd hm ha hl hk hp⟩
  · obtain ⟨f, l, hf, hx, rfl⟩ := decode_fire.mp hs
    exact ⟨_, .done _, h.decode hf hx⟩
  · obtain ⟨t, d', v, rfl, -, rfl⟩ := drop_fire.mp hs
    exact ⟨_, .done _, h.drop⟩
  · obtain ⟨t, d', next, a, rfl, ⟨ht, hn⟩, hp', rfl⟩ := exec_fire.mp hs
    exact ⟨_, .done _, by simpa using h.run (l := []) ht hp' (by simp [hn])⟩
  · obtain ⟨t, d', next, a, q, rfl, ⟨ht, ⟨r, hr⟩, hn⟩, hp', rfl⟩ := load_fire.mp hs
    dsimp only at hr hn ht
    subst hr
    obtain ⟨hwe, -, hq⟩ := loads_mem hn
    have hq' : Request.loads q = some q.addr := by simp [Request.loads, hwe]
    exact ⟨_, .step _ _ _ Generalized.earlyLoad (by simp [generalized]) ⟨_, ⟨q, _, hq', rfl⟩, rfl⟩
      (.done _), by rw [hq']; exact h.run (l := [some q.addr]) ht hp' (by simp [hq])⟩
  · obtain ⟨r, v, e', m, l, rfl, rfl, rfl⟩ := retire_fire.mp hs
    exact h.retire
  · obtain ⟨q, r, e', y, k, m, l, rfl, hq, hy, rfl, rfl⟩ := loaded_fire.mp hs
    exact h.loaded hq hy
  · obtain ⟨q, r, e', m, l, rfl, hq, rfl, rfl⟩ := store_fire.mp hs
    exact h.store hq
  · obtain ⟨q, r, e', rfl, hq, rfl, rfl⟩ := device_fire.mp hs
    exact h.device hq
  · obtain ⟨q, r, e', w, m, l, rfl, rfl, rfl, rfl⟩ := finish_fire.mp hs
    exact ⟨_, .done _, h.finish⟩

/-- **The pipeline implements the generalized specification**, relative to every matrix. -/
theorem pipeline_refines {cm : CM String} : (pipeline dev).toModule ⊑[cm] generalized dev := by
  refine ⟨inferInstance, Rel dev, refines_cm_of_lockstep ?_ ?_, ?_⟩
  · rintro (⟨q, v⟩ | ⟨q, v⟩) _ _ i' h he
    · exact h.inp he
    · exact h.out he
  · intro r hr i s i' h he
    rw [pipeline_internals] at hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact h.rule ha he
  · rintro ⟨p, ib, db, mm, ⟨x, marks⟩, d, e, n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀⟩ h
    obtain ⟨rfl, rfl, rfl, rfl, ⟨hx, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, ⟨⟨⟨0#32, x⟩, .fetch⟩, ⟨rfl, rfl, hx⟩, rfl⟩,
      .mk (by simp) trivial .nil (.idle rfl) rfl (by simp) .nil⟩

/-- **With its memories, the pipelined processor runs one instruction at a time**, as far as
the devices can see. -/
theorem pipeline_correct {prog data : Mem} :
    (system (pipeline dev).toModule prog data).toModule
      ⊑[(system (simple dev) prog data).matrix] (system (simple dev) prog data).toModule :=
  system_correct pipeline_refines

end

end Pipeline

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.Pipeline.pipeline_refines
#print axioms Graphiti.AtomicActions.Rv32.Pipeline.pipeline_correct
