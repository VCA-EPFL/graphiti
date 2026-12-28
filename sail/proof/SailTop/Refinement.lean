/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SailTop.Boot

/-!
# Our machine implements the official model

The two machines run in lockstep.  The model runs ahead: as soon as our machine has an instruction, the model runs it up to its
load or store, or up to its end.
-/

namespace Graphiti.AtomicActions.Rv32.SailTop

open Module
open RTLIL.GeneralizedRV32ISpec
open Sail Sail.ConcurrencyInterfaceV1 Sail.ArchSem
open LeanRV32I LeanRV32I.Functions
open Dual (dev)
open Relation (ReflTransGen)

variable {prog : Mem} {cut : Word → Word} {small : Bool}

/-! ## `run` says what the machine does -/

/-- The state of the machine where a computation stops. -/
def Stop.Is (s : Stop Bool) (m : Mem) (t : SailState) : Prop := match s with
  | .done b r => t = .run (.pure b) r m
  | .ask q k r => ∃ o k' a, access o = some a ∧ a.fetch = false ∧ a.req = q ∧ (∀ w, k w = k' (a.answer w)) ∧ t = .run (.impure (.ok o) k') r m
  | .trap => t = .free
  | .stuck => True

theorem run_steps {t : SailM Bool} {r m} : ∃ t', (run prog t r).Is m t' ∧ ReflTransGen (Step prog cut) (.run t r m) t' := by
  induction t generalizing r with
  | pure b => exact ⟨_, rfl, .refl⟩
  | impure o k ih =>
    have go {o k r'} {x : o.ret} (h : Step prog cut (.run (.impure (.ok o) k) r m) (.run (k x) r' m)) (ih : ∃ t', (run prog (k x) r').Is m t' ∧ ReflTransGen (Step prog cut) (.run (k x) r' m) t') :
        ∃ t', (run prog (k x) r').Is m t' ∧ ReflTransGen (Step prog cut) (.run (.impure (.ok o) k) r m) t' :=
      ih.imp fun _ h' => ⟨h'.1, .head h h'.2⟩
    rcases o with e | o
    · exact ⟨_, trivial, .refl⟩
    · cases o with
      | regRead x => exact go .read (ih _)
      | regWrite x v =>
        by_cases h : x = .mcause
        · subst h
          exact ⟨.free, by simp [run, Stop.Is], .single .trap⟩
        · simpa only [run, if_neg h] using go (.write h) (ih _)
      | memRead n s q | memWrite n s q =>
        simp only [run]
        split
        · rename_i a h
          cases hf : a.fetch
          · exact ⟨_, ⟨_, _, a, h, hf, rfl, fun _ => rfl, rfl⟩, .refl⟩
          · exact go (.fetch h hf) (ih _)
        · exact ⟨_, trivial, .refl⟩
      | _ => exact ⟨_, trivial, .refl⟩

/-! ## The relation -/

/-- Our machine waits for a word, and `f w` is its state after the word `w`. -/
def Pending (c : MulticycleState) (f : Word → RV32IState) : Prop := ∀ w c', multicycleDbusResp c w c' → c' = ⟨f w, .fetch⟩

/-- After the instruction, our machine is in the state `st`: the model is at the end of its instruction, or can go there alone. -/
def Ends (small : Bool) (prog : Mem) (st : RV32IState) (m : Mem) (t : SailState) : Prop :=
  ∃ u r b r', t = .run u r m ∧ run prog u r = .done b r' ∧ Good small st r'

/-- The model asks for `q`, and our machine does so now. -/
def AtRequest (small : Bool) (prog : Mem) (c : MulticycleState) (m : Mem) (t : SailState) : Prop :=
  ∃ o k r a, t = .run (.impure (.ok o) k) r m ∧ access o = some a ∧ a.fetch = false ∧ (dev a.req.addr = false → ∃ b, wordAlign b = a.req.addr ∧ may small b (.Load .Data)) ∧
    ∀ q c', multicycleDbusReq c q c' → Shows a.req q ∧ ∃ f, Pending c' f ∧ (a.req.we = true → ∀ w w', f w = f w') ∧
      ∀ w, ∃ b r', run prog (k (a.answer w)) r = .done b r' ∧ Good small (f w) r'

/-- The two machines, side by side. -/
inductive Sim (small : Bool) (prog : Mem) : SysState MulticycleState → SailState → Prop
  | free {s} : Sim small prog s .free
  | fetch {st m t} (h : Ends small prog st m t) : Sim small prog ((prog, []), (m, []), ⟨st, .fetch⟩) t
  | insn {st m t} (h : Ends small prog st m t) : Sim small prog ((prog, [prog st.pc]), (m, []), ⟨st, .waitInsn⟩) t
  | illegal {st m t w} (h : decodeRV32I w = none) : Sim small prog ((prog, []), (m, []), ⟨st, .exec w⟩) t
  | plain {st st' m t w d} (hd : decodeRV32I w = some d) (he : execNonMem st d = some st') (h : Ends small prog st' m t) :
      Sim small prog ((prog, []), (m, []), ⟨st, .exec w⟩) t
  | request {c m t w} (hc : c.phase = .exec w) (hn : ∀ d, decodeRV32I w = some d → execNonMem c.arch d = none) (h : AtRequest small prog c m t) :
      Sim small prog ((prog, []), (m, []), c) t
  | memory {c m w f t} (hp : Pending c f) (hc : c.phase ≠ .waitInsn ∧ c.phase ≠ .fetch ∧ ∀ w, c.phase ≠ .exec w) (h : Ends small prog (f w) m t) : Sim small prog ((prog, []), (m, [w]), c) t
  | device {c m f k r} (hp : Pending c f) (hc : c.phase ≠ .waitInsn ∧ c.phase ≠ .fetch ∧ ∀ w, c.phase ≠ .exec w) (h : ∀ w, ∃ b r', run prog (k w) r = .done b r' ∧ Good small (f w) r') :
      Sim small prog ((prog, []), (m, []), c) (.wait k r m)

/-! ## One instruction, from the start -/

theorem mask_mask {w : Word} {s : BitVec 4} : maskBytes (maskBytes w s) s = maskBytes w s := by
  ext i hi
  simp only [maskBytes, BitVec.getElem_append, BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  grind

theorem same_write {m : Mem} {p q : DMemReq} (h : Shows p q) : Request.write m q cut = Request.write m p cut := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  rw [h₂] at h₄
  simp only [Request.write, h₃]
  split
  · rename_i hw
    funext a
    simp only [writeWord, h₁, h₂, ← h₄ hw, mask_mask]
  · rfl

theorem to_event {st : RV32IState} {m t} (h : Ends small prog st m t) : ∃ r, Good small st r ∧
    ∃ t', (run prog instruction r).Is m t' ∧ ReflTransGen (Step prog cut) t t' := by
  obtain ⟨u, r, b, r', rfl, hr, g⟩ := h
  obtain ⟨t₁, h₁, hs₁⟩ := run_steps (prog := prog) (cut := cut) (t := u) (r := r) (m := m)
  obtain ⟨t', h', hs⟩ := run_steps (prog := prog) (cut := cut) (t := instruction) (r := r') (m := m)
  simp only [hr, Stop.Is] at h₁
  subst h₁
  exact ⟨r', g, t', h', hs₁.trans (.head .next hs)⟩

/-- Our machine gets its instruction: the model runs it. -/
theorem execute_instruction {st : RV32IState} {m t} (h : Ends small prog st m t) :
    ∃ t', ReflTransGen (Step prog cut) t t' ∧ Sim small prog ((prog, []), (m, []), ⟨st, .exec (prog st.pc)⟩) t' := by
  cases hd : decodeRV32I (prog st.pc) with
  | none => exact ⟨t, .refl, .illegal hd⟩
  | some d =>
    obtain ⟨r, g, t', h', hs⟩ := to_event (cut := cut) h
    refine ⟨t', hs, ?_⟩
    have plain {st'} (he : execNonMem st d = some st') : Sim small prog ((prog, []), (m, []), ⟨st, .exec (prog st.pc)⟩) t' := by
      rcases plain_instruction g hd he with ⟨h, -⟩ | ⟨b, r', h, g'⟩ <;> simp only [h, Stop.Is] at h' <;> subst h'
      · exact .free
      · exact .plain hd he ⟨_, _, _, _, rfl, rfl, g'⟩
    cases d with
    | load op rd rs1 imm =>
      rcases load_instruction g hd with ⟨h, -⟩ | ⟨hm, k, r', h, hk⟩ <;> simp only [h, Stop.Is] at h'
      · subst h'
        exact .free
      · obtain ⟨o, k', a, ha, hf, hq, hk', rfl⟩ := h'
        refine .request rfl (by simp [hd, execNonMem]) ⟨o, k', _, a, rfl, ha, hf, fun _ => ⟨_, by rw [hq], hm⟩, fun q c' hc => ?_⟩
        simp only [multicycleDbusReq, MulticyclePhase.exec.injEq, exists_eq_left', hd, Option.some.injEq, RV32IInsn.load.injEq, reduceCtorEq, false_and, exists_false, or_false] at hc
        obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, h₁, h₂, h₃, rfl⟩ := hc
        refine ⟨by simp [Shows, hq, h₁, h₂, h₃], fun w => ⟨st.pc + 4, writeReg st.regs rd (loadExtract op (readReg st.regs rs1 + imm) w)⟩, ?_, by simp [hq], by simpa only [← hk'] using hk⟩
        simp [Pending, multicycleDbusResp]
    | store op rs1 rs2 imm =>
      rcases store_instruction g hd with ⟨h, -⟩ | ⟨hm, k, r', h, hk⟩ <;> simp only [h, Stop.Is] at h'
      · subst h'
        exact .free
      · obtain ⟨o, k', a, ha, hf, hq, hk', rfl⟩ := h'
        refine .request rfl (by simp [hd, execNonMem]) ⟨o, k', _, a, rfl, ha, hf, fun _ => ⟨_, by rw [hq], hm⟩, fun q c' hc => ?_⟩
        simp only [multicycleDbusReq, MulticyclePhase.exec.injEq, exists_eq_left', hd, Option.some.injEq, RV32IInsn.store.injEq, reduceCtorEq, false_and, exists_false, false_or] at hc
        obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, h₁, h₂, h₃, h₄, rfl⟩ := hc
        refine ⟨⟨by simp [hq, h₁], by simp [hq, h₃], by simp [hq, h₄], by simp [hq, h₂]⟩, fun w => ⟨st.pc + 4, st.regs⟩, ?_, by simp, by simpa only [← hk'] using hk⟩
        simp [Pending, multicycleDbusResp]
    | _ => exact plain rfl

/-! ## The simulation -/

variable {has : Word → Bool}

theorem waits_after {c c' : MulticycleState} {q} (h : multicycleDbusReq c q c') : c'.phase ≠ .waitInsn ∧ c'.phase ≠ .fetch ∧ ∀ w, c'.phase ≠ .exec w := by
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩⟩ := h <;> simp

/-- What our machine does at each port, and inside. -/
theorem moves {s s' : MulticycleState} :
    (∀ a, (simple dev).evStep (.out ↑"ibus_req" ⟨Word, a⟩) s s' ↔ multicycleIbusReq s a s') ∧
    (∀ w, (simple dev).evStep (.inp ↑"ibus_resp" ⟨Word, w⟩) s s' ↔ multicycleIbusResp s w s') ∧
    (∀ q, (simple dev).evStep (.out ↑"dbus_req" ⟨DMemReq, q⟩) s s' ↔ dev q.addr = false ∧ multicycleDbusReq s q s') ∧
    (∀ w, (simple dev).evStep (.inp ↑"dbus_resp" ⟨Word, w⟩) s s' ↔ multicycleDbusResp s w s') := by
  simp [simple_out, simple_inp, PortList.Fires]

theorem inner {r} : r ∈ (simple dev).internals ↔ r = multicycleExecNonMem := by simp [simple]


/-- Our machine cannot do this now. -/
macro "impossible" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (exfalso; simp_all [moves, inner, multicycleIbusReq, multicycleIbusResp, multicycleDbusReq, multicycleDbusResp, multicycleExecNonMem, $l,*]; done))

/-- A step that nobody sees. -/
theorem sim_step (hh : ∀ a, may small a (.Load .Data) = true → dev (wordAlign a) = false → has (wordAlign a) = true) {s s' : SysState MulticycleState} {t}
    (h : Sim small prog s t) (hs : SysStep has cut (simple dev) s s') : ∃ t', ReflTransGen (Step prog cut) t t' ∧ Sim small prog s' t' := by
  cases h with
  | free => exact ⟨_, .refl, .free⟩
  | fetch h =>
    cases hs with
    | ireq hp =>
      obtain ⟨_, ⟨⟩, h₁, h₂, h₃⟩ := simple_out.mp hp
      dsimp only at h₂ h₃
      subst h₂ h₃
      exact ⟨_, .refl, .insn h⟩
    | _ => impossible []
  | insn h =>
    cases hs with
    | iresp hp =>
      obtain ⟨_, ⟨⟩, h₁, h₂⟩ := simple_inp.mp hp
      subst h₂
      exact execute_instruction h
    | _ => impossible []
  | illegal h => cases hs <;> impossible [h]
  | plain hd he h =>
    cases hs with
    | cpu hr hp =>
      simp only [simple, List.mem_singleton] at hr
      subst hr
      obtain ⟨_, _, _, ⟨⟩, h₁, h₂, rfl⟩ := hp
      obtain rfl := Option.some.inj (hd.symm.trans h₁)
      obtain rfl := Option.some.inj (he.symm.trans h₂)
      exact ⟨_, .refl, .fetch h⟩
    | dreq hp => 
      obtain ⟨_, ⟨⟩, _, _, ⟨⟩, ⟨_, _, _, _, h₁, _⟩ | ⟨_, _, _, _, h₁, _⟩⟩ := simple_out.mp hp <;>
        simp [Option.some.inj (hd.symm.trans h₁), execNonMem] at he
    | _ => impossible []
  | @request c m t w₀ hc hn h =>
    cases hs with
    | @dreq _ _ _ _ _ q w hp hw =>
      obtain ⟨_, ⟨⟩, hdev, hq⟩ := simple_out.mp hp
      obtain ⟨o, k, r, a, rfl, ha, hfetch, hm, h⟩ := h
      obtain ⟨hs, f, hf', hw', h⟩ := h _ _ hq
      have hdev' : dev a.req.addr = false := by simpa [hs.1] using hdev
      have hf : f w = f (m (cut a.req.addr)) := by
        cases hwe : a.req.we
        · obtain ⟨b, hb, hmb⟩ := hm hdev'
          rw [hw q.addr (by simp [Request.loads, hs.2.2.1, hwe]) (by rw [hs.1, ← hb]; exact hh b hmb (by rw [hb]; exact hdev')), hs.1]
        · exact hw' hwe _ _
      obtain ⟨b, r', hr, g⟩ := h (m (cut a.req.addr))
      exact ⟨_, .single (.data ha hfetch hdev'), .memory hf' (waits_after hq) ⟨_, r, b, r', by rw [same_write hs], hr, hf ▸ g⟩⟩
    | cpu hr hp =>
      obtain ⟨_, _, _, h₁, h₂, h₃, -⟩ := inner.mp hr ▸ hp
      obtain rfl := MulticyclePhase.exec.inj (hc.symm.trans h₁)
      simp [hn _ h₂] at h₃
    | _ => impossible []
  | memory hp hc h =>
    cases hs with
    | dresp hp' =>
      obtain ⟨_, ⟨⟩, h₂⟩ := simple_inp.mp hp'
      obtain rfl := hp _ _ h₂
      exact ⟨_, .refl, .fetch h⟩
    | _ => impossible []
  | device hp hc h => cases hs <;> impossible []

section

variable {data : Mem} {p : InternalPort String} {v : Σ T : Type, T} {t t' : SailState} {stray : Bool}

theorem sail_inp : (sailMachine small cut prog data stray).evStep (.inp p v) t t' ↔ PortList.Fires p v t t' [(↑"mmio_resp", ⟨Word, Answer stray⟩)] :=
  primN_inp (outs := []) (init := fun _ => True)

theorem sail_out : (sailMachine small cut prog data stray).evStep (.out p v) t t' ↔ PortList.Fires p v t t' [(↑"mmio_req", ⟨DMemReq, Ask⟩)] :=
  primN_out (ins := []) (init := fun _ => True)

end

/-- What a device sees: the same thing at the same time. -/
theorem sim_event {data : Mem} {e} {s s' : SysState MulticycleState} {t} (h : Sim small prog s t)
    (hs : (system (simple dev) prog data has cut).toModule.evStep e s s') : ∃ t', (sailMachine small cut prog data).evStep e t t' ∧ Sim small prog s' t' := by
  obtain ⟨i, d, c⟩ := s
  obtain ⟨i', d', c'⟩ := s'
  rcases e with ⟨q, v⟩ | ⟨q, v⟩
  · obtain ⟨rfl, h₁, h₂, h₃⟩ := system_inp.mp hs
    dsimp only at h₁ h₂ h₃
    subst h₁ h₂
    obtain ⟨w, rfl, hr⟩ := simple_inp.mp h₃
    simp only [sail_inp, PortList.Fires, if_true, Sigma.mk.injEq, heq_eq_eq, true_and, exists_eq_left']
    cases h with
    | free => exact ⟨.free, rfl, .free⟩
    | memory hp hc h =>
      obtain ⟨_, _, _, _, rfl, -⟩ := h
      exact ⟨.free, ⟨rfl, rfl⟩, .free⟩
    | device hp hc h =>
      obtain rfl := hp _ _ hr
      obtain ⟨b, r', h, g⟩ := h w
      exact ⟨_, rfl, .fetch ⟨_, _, b, r', rfl, h, g⟩⟩
    | _ => impossible []
  · obtain ⟨rfl, h₁, h₂, h₃⟩ := system_out.mp hs
    dsimp only at h₁ h₂ h₃
    subst h₁ h₂
    obtain ⟨q, rfl, hdev, hr⟩ := simple_out.mp h₃
    simp only [sail_out, PortList.Fires, if_true, Sigma.mk.injEq, heq_eq_eq, true_and, exists_eq_left']
    cases h with
    | free => exact ⟨.free, rfl, .free⟩
    | request hc hn h =>
      obtain ⟨o, k, r, a, rfl, ha, hf, -, h⟩ := h
      obtain ⟨hs, f, hf', -, h⟩ := h _ _ hr
      exact ⟨_, ⟨a, ha, hf, by simpa [hs.1] using hdev, hs, rfl⟩, .device hf' (waits_after hr) h⟩
    | plain hd he h =>
      obtain ⟨_, ⟨⟩, ⟨_, _, _, _, h₁, _⟩ | ⟨_, _, _, _, h₁, _⟩⟩ := hr <;>
        simp [Option.some.inj (hd.symm.trans h₁), execNonMem] at he
    | _ => impossible []

/-! ## The theorem -/

instance {data : Mem} : MatchInterface (system (simple dev) prog data has cut).toModule (sailMachine small cut prog data) := by
  apply MatchInterface_simpler <;> intro p <;> rfl

theorem sim_start {data : Mem} {s} (h : (system (simple dev) prog data has cut).toModule.init_state s) :
    ∃ t, (sailMachine small cut prog data).init_state t ∧ Sim small prog s t := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨pc, regs⟩, ph⟩ := s
  obtain ⟨⟨⟩, ⟨⟩, h₁, h₂, h₃⟩ := h
  dsimp only at h₁ h₂ h₃
  subst h₁ h₂
  obtain ⟨r₀, r, hb, g⟩ := boots small h₃
  exact ⟨_, ⟨r₀, r, hb, rfl⟩, .fetch ⟨_, _, _, _, rfl, rfl, g⟩⟩

theorem existSR_of {t t' : SailState} (h : ReflTransGen (Step prog cut) t t') : existSR [Step prog cut] t t' := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .done _
  | head h _ ih => exact .step _ _ _ _ (by simp) h ih

/-- **Our machine implements the official model**: with its program and its data memory, it shows the devices only what the model can show.

`has` says where the data memory is; it must be at each address that a load or a store of the model can use. -/
theorem simple_sail (small : Bool) {has : Word → Bool} (hh : ∀ a, may small a (.Load .Data) = true → dev (wordAlign a) = false → has (wordAlign a) = true)
    (cut : Word → Word) (prog data : Mem) (cm : CM String) : (system (simple dev) prog data has cut).toModule ⊑[cm] sailMachine small cut prog data :=
  ⟨inferInstance, Sim small prog, refines_cm_of_lockstep (fun _ _ _ _ h hs => sim_event h hs)
    (fun r hr _ _ _ h hs => (sim_step hh h (system_step.mp ⟨r, hr, hs⟩)).imp fun _ h => ⟨existSR_of h.1, h.2⟩), fun _ => sim_start⟩

/-- The same, for the refinement of Graphiti. -/
theorem simple_sail_refines (small : Bool) {has : Word → Bool} (hh : ∀ a, may small a (.Load .Data) = true → dev (wordAlign a) = false → has (wordAlign a) = true)
    (cut : Word → Word) (prog data : Mem) : (system (simple dev) prog data has cut).toModule ⊑ sailMachine small cut prog data :=
  ⟨inferInstance, Sim small prog, refines_φ_of_evStep (fun _ _ _ _ _ h hs => (sim_event h hs).imp fun t h => ⟨t, h.1, .done _, h.2⟩)
    (fun _ _ _ t _ h hs => ⟨t, (sim_event h hs).imp fun _ h => ⟨.done _, h.1, h.2⟩⟩)
    (fun r hr _ _ _ h hs => (sim_step hh h (system_step.mp ⟨r, hr, hs⟩)).imp fun _ h => ⟨existSR_of h.1, h.2⟩), fun _ => sim_start⟩

end Graphiti.AtomicActions.Rv32.SailTop

#print axioms Graphiti.AtomicActions.Rv32.SailTop.simple_sail
#print axioms Graphiti.AtomicActions.Rv32.SailTop.simple_sail_refines
