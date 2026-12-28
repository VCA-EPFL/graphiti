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

/-- The core of the spec is at the oldest entry of `e`, which writes the first of `ms`.  The
state of `mm` says how far a request to a device is. -/
inductive At (dev : Word → Bool) (kept : List (Word × Word)) (want : Word) (x : Regs) :
    Client DMemReq Unit Word → List Todo → List Entry → MulticycleState → Prop
  | idle {pc e ms} (h : Flow kept x pc e ms want) : At dev kept want x .idle e ms ⟨⟨pc, x⟩, .fetch⟩
  | asked {q q' r e m ms c s next} (hm : m.2.value = none) (hq : dev q.addr = true)
      (hq' : dev q'.addr = true) (h : multicycleDbusReq c q' s)
      (hs : ∀ w, multicycleDbusResp s w ⟨⟨next, writeReg x m.1 (r.value w)⟩, .fetch⟩)
      (hf : ∀ v, Flow kept (writeReg x m.1 v) next e ms want) :
      At dev kept want x (.asked q' ()) (.mem q r :: e) (m :: ms) c
  | waiting {q r e m ms s next} (hm : m.2.value = none) (hq : dev q.addr = true)
      (hs : ∀ w, multicycleDbusResp s w ⟨⟨next, writeReg x m.1 (r.value w)⟩, .fetch⟩)
      (hf : ∀ v, Flow kept (writeReg x m.1 v) next e ms want) :
      At dev kept want x (.waiting ()) (.mem q r :: e) (m :: ms) s
  | answered {q r e m ms w next} (hm : m.2.value = none) (hq : dev q.addr = true)
      (hf : ∀ v, Flow kept (writeReg x m.1 v) next e ms want) :
      At dev kept want x (.answered () w) (.mem q r :: e) (m :: ms)
        ⟨⟨next, writeReg x m.1 (r.value w)⟩, .fetch⟩

section

variable {dev : Word → Bool} {kept kept' : List (Word × Word)} {want next : Word} {x : Regs}
  {mm : Client DMemReq Unit Word} {e : List Todo} {t : Todo} {m : Entry} {ms : List Entry}
  {c : MulticycleState}

theorem At.mono (h : At dev kept want x mm e ms c) (hk : ∀ y ∈ kept, y ∈ kept') :
    At dev kept' want x mm e ms c := by
  cases h with
  | idle h => exact .idle (h.mono hk)
  | asked hm hq hq' h hs hf => exact .asked hm hq hq' h hs fun v => (hf v).mono hk
  | waiting hm hq hs hf => exact .waiting hm hq hs fun v => (hf v).mono hk
  | answered hm hq hf => exact .answered hm hq fun v => (hf v).mono hk

/-- While the word is not known, any value may be written. -/
theorem after {x' : Regs} {v : Word} (hm : m.2.value = none)
    (h : After (writeReg x m.1 v) (ms.map Entry.write) x') : After x ((m :: ms).map Entry.write) x' :=
  ⟨v, by simpa [Entry.write, hm] using h⟩

theorem At.push (h : At dev kept want x mm e ms c)
    (ht : ∀ x', After x (ms.map Entry.write) x' → Leads kept x' want t m next) :
    At dev kept next x mm (e ++ [t]) (ms ++ [m]) c := by
  cases h with
  | idle h => exact .idle (h.push ht)
  | asked hm hq hq' h hs hf =>
    exact .asked hm hq hq' h hs fun v => (hf v).push fun x' hx => ht x' (after hm hx)
  | waiting hm hq hs hf => exact .waiting hm hq hs fun v => (hf v).push fun x' hx => ht x' (after hm hx)
  | answered hm hq hf => exact .answered hm hq fun v => (hf v).push fun x' hx => ht x' (after hm hx)

end

/-- - `hi`, `hd`: what was fetched, and the instructions that did not run yet;
- `ha`: what is left to do for those that ran;
- `hu`: the spec waits for the same answers, and for those that the pipeline drops;
- `hl`, `hk`: each early load in `e` has its answer, or waits for one, in order;
- `hp`: no early load went before an older store to its address. -/
inductive Rel (dev : Word → Bool) : State → Generalized → Prop
  | mk {want pcs iout idue got ikept dout ddue due dgot dkept mm x ms rs d e c}
      (hi : ∀ y ∈ got, y ∈ ikept) (hd : Ready ikept x (ms.map Entry.write) pcs rs d)
      (ha : At dev ikept want x mm e ms c)
      (hu : List.Forall₂ (fun a b => a = none ∨ a = b) ddue due)
      (hl : e.filterMap (Todo.loads dev) = dgot.map Prod.fst ++ ddue.filterMap id)
      (hk : ∀ y ∈ dgot, y ∈ dkept) (hp : e.Pairwise (Todo.Passes dev)) :
      Rel dev (st (want, pcs) ⟨iout, idue, got⟩ ⟨dout, ddue, dgot⟩ mm (x, ms, rs) d e)
        ⟨c, ⟨iout, idue, ikept⟩, ⟨dout, due, dkept⟩⟩

instance {dev : Word → Bool} : MatchInterface (pipeline dev).toModule (generalized dev) := by
  apply MatchInterface_simpler <;> intro p <;> rfl

section

variable {dev : Word → Bool} {s s' : State} {g : Generalized}

/-! ## The ports -/

theorem Rel.inp {q v} (h : Rel dev s g) (hs : (pipeline dev).toModule.evStep (.inp q v) s s') :
    ∃ g', (generalized dev).evStep (.inp q v) g g' ∧ Rel dev s' g' := by
  obtain ⟨hi, hd, ha, hu, hl, hk, hp⟩ := h
  replace hs := pipeline_inp.mp hs
  simp only [PortList.Fires] at hs
  split at hs
  · obtain ⟨w, rfl, a, l, rfl, rfl⟩ := hs
    subst q
    refine ⟨_, generalized_inp.mpr ⟨w, rfl, _, ⟨a, l, rfl, rfl⟩, rfl⟩, .mk ?_ ?_ ?_ hu hl hk hp⟩
    · grind
    · exact hd.mono (by grind)
    · exact ha.mono (by grind)
  split at hs
  · obtain ⟨w, rfl, a, l, rfl, rfl⟩ := hs
    subst q
    cases hu with | cons hab hu => ?_
    refine ⟨_, generalized_inp.mpr ⟨w, rfl, _, ⟨_, _, rfl, rfl⟩, rfl⟩, .mk hi hd ha hu ?_ ?_ hp⟩
    · cases a <;> simp [hl]
    · grind
  split at hs
  · obtain ⟨w, rfl, rfl, rfl⟩ := hs
    subst q
    cases ha with
    | waiting hm hq hs hf =>
      exact ⟨_, generalized_inp.mpr ⟨w, rfl, _, hs w, rfl⟩, .mk hi hd (.answered hm hq hf) hu hl hk hp⟩
  · exact hs.elim

theorem Rel.out {q v} (h : Rel dev s g) (hs : (pipeline dev).toModule.evStep (.out q v) s s') :
    ∃ g', (generalized dev).evStep (.out q v) g g' ∧ Rel dev s' g' := by
  obtain ⟨hi, hd, ha, hu, hl, hk, hp⟩ := h
  replace hs := pipeline_out.mp hs
  simp only [PortList.Fires] at hs
  split at hs
  · obtain ⟨a, rfl, _, ⟨l, rfl, rfl⟩, rfl⟩ := hs
    subst q
    exact ⟨_, generalized_out.mpr ⟨a, rfl, _, ⟨l, rfl, rfl⟩, rfl⟩, .mk hi hd ha hu hl hk hp⟩
  split at hs
  · obtain ⟨a, rfl, _, ⟨l, rfl, rfl⟩, rfl⟩ := hs
    subst q
    exact ⟨_, generalized_out.mpr ⟨a, rfl, _, ⟨l, rfl, rfl⟩, rfl⟩, .mk hi hd ha hu hl hk hp⟩
  split at hs
  · obtain ⟨a, rfl, rfl, rfl⟩ := hs
    subst q
    cases ha with
    | asked hm hq hq' h hs hf =>
      exact ⟨_, generalized_out.mpr ⟨a, rfl, hq', _, h, rfl⟩, .mk hi hd (.waiting hm hq hs hf) hu hl hk hp⟩
  · exact hs.elim

/-! ## The rules before commit -/

/-- `decode`: the two words are the values of the registers, once the writes in flight are
done. -/
theorem Rel.decode {p ib db mm x d e l q v₁ v₂} {f : Fetched} (h : Rel dev (st p ib db mm x d e) g)
    (hf : ib.kept = f :: l) (hq : Enough f.2 q) (h₁ : x.Reads q.1 v₁) (h₂ : x.Reads q.2.1 v₂) :
    Rel dev (st (p.1, p.2 ++ [f.1]) { ib with kept := l } db mm (x.1, x.2.1, x.2.2 ++ [q.2.2])
      (d ++ [does f.1 v₁ v₂ f.2]) e) g := by
  obtain ⟨hi, hd, ha, hu, hl, hk, hp⟩ := h
  obtain rfl : _ = _ := hf
  obtain ⟨q₁, q₂, q₃⟩ := hq
  refine .mk (by grind) (q₃ ▸ hd.push (hi _ (by simp)) fun x' hx => ?_) ha hu hl hk hp
  replace h₁ := fun r hr => h₁.value (r := r) hr hx
  replace h₂ := fun r hr => h₂.value (r := r) hr hx
  have e₁ : ∀ w, does f.1 v₁ w f.2 = does f.1 (readReg x' (rs1 f.2)) w f.2 := by grind
  have e₂ : ∀ v, does f.1 v v₂ f.2 = does f.1 v (readReg x' (rs2 f.2)) f.2 := by grind
  rw [e₁, e₂]

/-- `lose`: the spec keeps the instruction, and may never run it. -/
theorem Rel.lose {p ib db mm x d e f l} (h : Rel dev (st p ib db mm x d e) g) (hf : ib.kept = f :: l) :
    Rel dev (st p { ib with kept := l } db mm x d e) g := by
  obtain ⟨hi, hd, ha, hu, hl, hk, hp⟩ := h
  obtain rfl : _ = _ := hf
  exact .mk (by grind) hd ha hu hl hk hp

/-- `drop`: the instruction writes nothing. -/
theorem Rel.drop {w pc pcs ib db mm x ms r rs d e t}
    (h : Rel dev (st (w, pc :: pcs) ib db mm (x, ms, r :: rs) (t :: d) e) g) :
    Rel dev (st (w, pcs) ib db mm (x, ms, rs) d e) g := by
  obtain ⟨hi, hd, ha, hu, hl, hk, hp⟩ := h
  refine .mk hi (hd.2.weaken fun y hy => After.append.mpr ⟨y, hy, readReg y r, ?_⟩) ha hu hl hk hp
  exact writeReg_same.symm

/-- `exec` and `load`: the oldest instruction in `d` runs.  `l` and `l'` are for the memory. -/
theorem Rel.run {want pcs ib db mm x ms r rs d e t a next o c ibuf dbuf out l l'}
    (h : Rel dev (st (want, want :: pcs) ib db mm (x, ms, r :: rs) (t :: d) e) ⟨c, ibuf, dbuf⟩)
    (ht : Steps t (next, o) a) (hp' : ∀ y ∈ e, y.Passes dev a)
    (hl' : l.filterMap id = (a.loads dev).toList)
    (hu' : List.Forall₂ (fun a b => a = none ∨ a = b) l l') :
    Rel dev (st (next, pcs) ib ⟨out, db.due ++ l, db.kept⟩ mm (x, ms ++ [(r, o)], rs) d (e ++ [a]))
      ⟨c, ibuf, ⟨out, dbuf.due ++ l', dbuf.kept⟩⟩ := by
  obtain ⟨hi, hd, ha, hu, hl, hk, hp⟩ := h
  obtain ⟨⟨i, hi', hr, ho⟩, hd⟩ := hd
  refine .mk hi (hd.weaken fun y hy => ?_) (ha.push fun x' hx => ⟨i, hi', hr, ho x' hx ▸ ht⟩)
    (List.rel_append hu hu') ?_ hk ?_
  · rw [List.map_append] at hy
    obtain ⟨z, hz, v, hy⟩ := After.append.mp hy
    exact After.append.mpr ⟨z, hz, o.value.getD v, hy⟩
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
theorem Ready.pop {kept} {x : Regs} {m : Entry} {ms pcs rs d} (v : Word)
    (h : Ready kept x ((m :: ms).map Entry.write) pcs rs d) :
    Ready kept (writeReg x m.1 (m.2.value.getD v)) (ms.map Entry.write) pcs rs d :=
  h.weaken fun _ hy => ⟨v, hy⟩

theorem Rel.retire {p ib db mm x d e m ms rs f}
    (h : Rel dev (st p ib db mm (x, m :: ms, rs) d (.done f :: e)) g) :
    ∃ g', Free dev g g' ∧ Rel dev (st p ib db mm (writeReg x m.1 (f m.2.word), ms, rs) d e) g' := by
  obtain ⟨hi, hd, ha, hu, hl, hk, hp⟩ := h
  cases ha with
  | idle hf =>
    obtain ⟨next, ⟨i, hi', hr, ht⟩, hf⟩ := hf
    have same := hr ▸ ht.known
    exact ⟨_, existSR_transitive _ _ _ _ (free_fetch hi') (.step _ _ _ Generalized.exec
      (by simp [generalized]) ⟨_, hr ▸ ht.done, rfl⟩ (.done _)),
      .mk hi (same ▸ hd.pop _) (.idle (same ▸ hf _)) hu hl hk hp.of_cons⟩

theorem early_eq {q} (h : (early dev q).isSome) :
    q.we = false ∧ dev q.addr = false ∧ early dev q = some q.addr := by
  grind [early]

theorem stores_mem {q r} (h : ((Todo.mem q r).stores dev).isSome) : q.we = true ∧
    dev q.addr = false ∧ (Todo.mem q r).stores dev = some q.addr ∧ early dev q = none := by
  grind [early, Todo.stores]

theorem Rel.loaded {p ib db mm x d e q r m ms rs y k}
    (h : Rel dev (st p ib db mm (x, m :: ms, rs) d (.mem q r :: e)) g)
    (hq : (early dev q).isSome) (hy : db.kept = y :: k) :
    ∃ g', Free dev g g' ∧ Rel dev (st p ib { db with kept := k } mm
      (writeReg x m.1 (r.value y.2), ms, rs) d e) g' := by
  obtain ⟨hwe, hdev, hq⟩ := early_eq hq
  obtain ⟨hi, hd, ha, hu, hl, hk, hp⟩ := h
  obtain rfl : _ = _ := hy
  obtain ⟨hya, hl⟩ : q.addr = y.1 ∧ _ := by simpa [Todo.loads, hq] using hl
  cases ha with
  | idle hf =>
    obtain ⟨next, ⟨i, hi', hr, ht⟩, hf⟩ := hf
    obtain ⟨hm, s, h₁, h₂⟩ := ht.mem
    have hd := hd.pop (r.value y.2)
    replace hf := hf (r.value y.2)
    simp only [hm, Option.getD_none] at hd hf
    exact ⟨_, existSR_transitive _ _ _ _ (free_fetch hi') (.step _ _ _ (Generalized.load dev)
      (by simp [generalized]) ⟨_, y.2, _, _, h₁, hwe, hdev, hya ▸ hk y (by simp), hr ▸ h₂ _, rfl⟩
      (.done _)), .mk hi hd (.idle hf) hu hl (by grind) hp.of_cons⟩
  | _ => simp_all

/-- Behind a store, no early load of its address is in flight: there is nothing to discard. -/
theorem no_load {s : Todo} {e got a} {due due' : List (Option Word)}
    (hp : (s :: e).Pairwise (Todo.Passes dev)) (hs : s.stores dev = some a)
    (hu : List.Forall₂ (fun a b => a = none ∨ a = b) due due')
    (hl : e.filterMap (Todo.loads dev) = got ++ due.filterMap id) :
    a ∉ got ∧ List.Forall₂ (fun a b => a = none ∨ a = b) due
      (due'.map fun d => if d = some a then none else d) := by
  have h : a ∉ got ++ due.filterMap id := by
    rw [← hl, List.mem_filterMap]
    rintro ⟨t, ht, h⟩
    exact (List.pairwise_cons.mp hp).1 t ht a h hs
  simp only [List.mem_append, not_or] at h
  refine ⟨h.1, ?_⟩
  replace h := h.2
  clear hl
  induction hu with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (by grind) (ih (by grind))

theorem Rel.store {p ib db mm x d e q r m ms rs v}
    (h : Rel dev (st p ib db mm (x, m :: ms, rs) d (.mem q r :: e)) g)
    (hq : ((Todo.mem q r).stores dev).isSome) :
    ∃ g', Free dev g g' ∧ Rel dev (st p ib (db.ask (r.send q m.2.word) (early dev q)) mm
      (writeReg x m.1 v, ms, rs) d e) g' := by
  obtain ⟨hwe, hdev, hs, hq⟩ := stores_mem hq
  obtain ⟨hi, hd, ha, hu, hl, hk, hp⟩ := h
  simp only [List.filterMap_cons, Todo.loads, hq] at hl
  obtain ⟨hk', hu⟩ := no_load hp hs hu hl
  cases ha with
  | idle hf =>
    obtain ⟨next, ⟨i, hi', hr, ht⟩, hf⟩ := hf
    obtain ⟨hm, s, h₁, h₂⟩ := ht.mem
    have h0 : m.1 = 0#5 := hr.trans (ht.store hwe)
    refine ⟨_, existSR_transitive _ _ _ _ (free_fetch hi') (.step _ _ _ (Generalized.store dev id)
      (by simp [generalized]) ⟨_, 0#32, _, _, h₁, hwe, hdev, hr ▸ h₂ _, rfl⟩ (.done _)), ?_⟩
    simp only [LoadBuffer.forget, Option.map_id_fun, id_eq, LoadBuffer.ask, hq, h0, writeReg_zero, Dest.send_addr]
    refine .mk hi ?_ ?_ (List.rel_append hu (.cons (.inl rfl) .nil)) (by simp [hl]) (by grind) hp.of_cons
    · simpa [h0] using hd.pop v
    · simpa [h0] using At.idle (dev := dev) (hf 0#32)
  | _ => simp_all

theorem Rel.device {p ib db d e q r m ms} {x : Board}
    (h : Rel dev (st p ib db .idle x d (.mem q r :: e)) g) (hq : dev q.addr = true)
    (hx : x.2.1 = m :: ms) :
    ∃ g', Free dev g g' ∧ Rel dev (st p ib db (.asked (r.send q m.2.word) ()) x d (.mem q r :: e)) g' := by
  obtain ⟨hi, hd, ha, hu, hl, hk, hp⟩ := h
  cases ha with
  | idle hf =>
    obtain rfl : _ = _ := hx
    obtain ⟨next, ⟨i, hi', hr, ht⟩, hf⟩ := hf
    obtain ⟨hm, s, h₁, h₂⟩ := ht.mem
    exact ⟨_, free_fetch hi',
      .mk hi hd (.asked hm hq hq h₁ (hr ▸ h₂) (by simpa [hm] using hf)) hu hl hk hp⟩

theorem Rel.finish {p ib db x d e q r m ms rs w}
    (h : Rel dev (st p ib db (.answered () w) (x, m :: ms, rs) d (.mem q r :: e)) g) :
    Rel dev (st p ib db .idle (writeReg x m.1 (r.value w), ms, rs) d e) g := by
  obtain ⟨hi, hd, ha, hu, hl, hk, hp⟩ := h
  cases ha with
  | answered hm hq hf =>
    exact .mk hi (by simpa [hm] using hd.pop (r.value w)) (.idle (hf _)) hu (by simpa [Todo.loads, early, hq] using hl) hk hp.of_cons

/-! ## The refinement -/

theorem no_loads {a : Todo} (h : ∀ q, ¬ Todo.IsLoad a q) : a.loads dev = none := by
  cases a with
  | done => rfl
  | mem q r =>
    have : q.we = true := by simpa using fun hq => h q ⟨hq, q, r, rfl, rfl⟩
    simp [Todo.loads, early, this]

theorem Rel.rule {a} (h : Rel dev s g) (hr : a ∈ (pipeline dev).rules)
    (hs : (body dev).fire (bodyCM dev) a s s') : ∃ g', Free dev g g' ∧ Rel dev s' g' := by
  have h' := h
  obtain ⟨hi, hd, ha, hu, hl, hk, hp⟩ := h'
  simp only [pipeline, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨a, rfl⟩ := fetch_fire.mp hs
    exact ⟨_, .step _ _ _ Generalized.earlyFetch (by simp [generalized]) ⟨_, ⟨_, _, rfl, rfl⟩, rfl⟩
      (.done _), .mk hi hd ha hu hl hk hp⟩
  · obtain ⟨f, l, q, v₁, v₂, hf, hq, h₁, h₂, rfl⟩ := decode_fire.mp hs
    exact ⟨_, .done _, hq.2.2 ▸ h.decode hf hq h₁ h₂⟩
  · obtain ⟨f, l, hf, rfl⟩ := lose_fire.mp hs
    exact ⟨_, .done _, h.lose hf⟩
  · obtain ⟨t, d', pc, l, r, m, rfl, rfl, -, rfl, rfl⟩ := drop_fire.mp hs
    exact ⟨_, .done _, h.drop⟩
  · replace hs := exec_fire.mp hs
    dsimp only at hs
    obtain ⟨t, d', l, r, m, next, o, a, rfl, rfl, rfl, ⟨ht, hn⟩, hp', rfl⟩ := hs
    exact ⟨_, .done _, by simpa using h.run (l := []) (l' := []) ht hp' (by simp [no_loads hn]) .nil⟩
  · replace hs := load_fire.mp hs
    dsimp only at hs
    obtain ⟨t, d', l, r, m, next, o, a, q, rfl, rfl, rfl, ⟨ht, hwe, q', b, hb, hc⟩, hp', rfl⟩ := hs
    dsimp only at ht hwe hb hc
    subst hb
    have he : early dev q = early dev q' := by grind [early, clean]
    exact ⟨_, .step _ _ _ Generalized.earlyLoad (by simp [generalized])
      ⟨_, ⟨q, q.addr, by simp_all [Request.loads], rfl⟩, rfl⟩ (.done _),
      h.run (l := [_]) (l' := [_]) ht hp' (by cases h : early dev q' <;> simp [Todo.loads, he, h])
        (.cons (by grind [early]) .nil)⟩
  · obtain ⟨f, e', m, l, rfl, rfl, rfl⟩ := retire_fire.mp hs
    exact h.retire
  · obtain ⟨q, r, e', y, k, m, l, rfl, hq, hy, rfl, rfl⟩ := loaded_fire.mp hs
    exact h.loaded hq hy
  · obtain ⟨q, r, e', m, l, w, rfl, hq, rfl, rfl⟩ := store_fire.mp hs
    exact h.store hq
  · obtain ⟨q, r, e', m, l, rfl, hq, rfl, hx, rfl⟩ := device_fire.mp hs
    exact h.device hq hx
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
  · rintro ⟨p, ib, db, mm, ⟨x, ms, rs⟩, d, e, n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄⟩ h
    obtain ⟨rfl, rfl, rfl, rfl, ⟨hx, h⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩ := h
    cases h
    exact ⟨_, ⟨⟨⟨0#32, x⟩, .fetch⟩, ⟨rfl, rfl, hx⟩, rfl⟩,
      .mk (by simp) trivial (.idle rfl) .nil rfl (by simp) .nil⟩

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
