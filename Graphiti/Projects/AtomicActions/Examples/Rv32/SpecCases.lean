/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Spec

/-!
# What `generalized` allows: four small programs

`a` and `b` are two addresses of the data memory, and the program is at address 0.

| | Program | Early load | |
|---|---|---|---|
| A | `ld a; ld b` | both are sent before an answer | `case_A`: can happen |
| B | `st b; ld a` | `ld a` is sent, and answered, before `st b` | `case_B`: can happen |
| C | `st a; ld a` | `ld a` is sent before `st a` | `case_C`: its answer is never used |
| D | `ld a; st b` | `st b` is sent before the answer of `ld a` | `case_D`: cannot happen |

A and B are runs from the start, with the registers at the end.  C and D hold in every state.
-/

namespace Graphiti.AtomicActions.Rv32

open RTLIL.GeneralizedRV32ISpec
open Module Generalized

/-- A run, and what is seen on the ports. -/
inductive Run {S : Type} (P : Module String S) : S → List (Ev String) → S → Prop
  | nil {s} : Run P s [] s
  | rule {s s' s'' l r} (hr : r ∈ P.internals) (h : r s s') : Run P s' l s'' → Run P s l s''
  | port {s s' s'' l e} (h : P.evStep e s s') : Run P s' l s'' → Run P s (e :: l) s''

abbrev ireq (a : Word) : Ev String := .out ↑"ibus_req" ⟨Word, a⟩
abbrev iresp (w : Word) : Ev String := .inp ↑"ibus_resp" ⟨Word, w⟩
abbrev dreq (q : DMemReq) : Ev String := .out ↑"dbus_req" ⟨DMemReq, q⟩
abbrev dresp (w : Word) : Ev String := .inp ↑"dbus_resp" ⟨Word, w⟩

variable {dev : Word → Bool} {s s' s'' : Generalized}

/-! ## C and D: what cannot happen -/

/-- How many answers of the data memory are in `l`. -/
def answers : List (Ev String) → Nat
  | [] => 0
  | .inp p _ :: l => (if p = ↑"dbus_resp" then 1 else 0) + answers l
  | _ :: l => answers l

/-- No word is kept for `a`, and none of the next `n` answers is for `a`. -/
def Lost (a : Word) (n : Nat) (s : Generalized) : Prop :=
  (∀ w, (a, w) ∉ s.dbuf.kept) ∧ n ≤ s.dbuf.due.length ∧ ∀ d ∈ s.dbuf.due.take n, d ≠ some a

theorem Lost.step {a : Word} {n : Nat} {b b' : LoadBuffer DMemReq} (hs : s.dbuf = b)
    (hs' : s'.dbuf = b') (h : Lost a n s) (hk : ∀ x ∈ b'.kept, x ∈ b.kept)
    (hd : ∃ f : Option Word → Option Word, ∃ l, (∀ d, f d = some a → d = some a) ∧
      b'.due = b.due.map f ++ l) : Lost a n s' := by
  obtain ⟨f, l, hf, hd⟩ := hd
  obtain ⟨h₁, h₂, h₃⟩ := h
  subst hs hs'
  refine ⟨by grind, by grind, ?_⟩
  rw [hd, List.take_append_of_le_length (by simpa using h₂), ← List.map_take]
  grind

theorem Lost.run {a : Word} {n : Nat} {l} (hr : Run (generalized dev) s l s'')
    (h : Lost a (n + answers l) s) : Lost a n s'' := by
  induction hr with
  | nil => exact h
  | rule hr hs _ ih =>
    refine ih ?_
    simp only [generalized, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨c, -, rfl⟩ := hs
      exact h
    · obtain ⟨b, -, rfl⟩ := hs
      exact h
    · obtain ⟨_, ⟨q, x, -, rfl⟩, rfl⟩ := hs
      exact h.step rfl rfl (by simp [LoadBuffer.ask]) ⟨id, [some x], by simp, by simp [LoadBuffer.ask]⟩
    · obtain ⟨_, _, _, _, -, -, -, rfl⟩ := hs
      exact h
    · obtain ⟨_, _, _, _, -, -, -, -, -, rfl⟩ := hs
      exact h
    · obtain ⟨q, _, _, _, -, -, -, -, rfl⟩ := hs
      exact h.step rfl rfl (by simp +contextual [LoadBuffer.ask, LoadBuffer.forget])
        ⟨_, [none], by grind, rfl⟩
  | @port s s' _ _ e he _ ih =>
    refine ih ?_
    rcases e with ⟨p, v⟩ | ⟨p, v⟩
    · replace he := generalized_inp.mp he
      simp only [PortList.Fires] at he
      split at he
      · obtain ⟨w, -, b, -, rfl⟩ := he
        simp_all [answers, Lost]
      split at he
      · obtain ⟨w, -, _, ⟨d, l, hd, rfl⟩, rfl⟩ := he
        obtain ⟨h₁, h₂, h₃⟩ := h
        simp_all [answers, Lost, ← Nat.add_assoc, Nat.add_comm 1]
      split at he
      · obtain ⟨w, -, c, -, rfl⟩ := he
        simp_all [answers, Lost]
      · exact he.elim
    · replace he := generalized_out.mp he
      simp only [PortList.Fires] at he
      split at he
      · obtain ⟨w, -, b, -, rfl⟩ := he
        exact h
      split at he
      · obtain ⟨w, -, _, ⟨l, -, rfl⟩, rfl⟩ := he
        exact h
      split at he
      · obtain ⟨w, -, -, c, -, rfl⟩ := he
        exact h
      · exact he.elim

/-- **C.**  After a store `q`, the memory has to answer every request up to the store before
the core can load that address.  So a load sent before the store is never used. -/
theorem case_C (hs : store dev id s s') : ∃ q, s'.dbuf.out = s.dbuf.out ++ [q] ∧ q.we = true ∧
    ∀ l s'' w, Run (generalized dev) s' l s'' → answers l ≤ s'.dbuf.due.length →
      (q.addr, w) ∉ s''.dbuf.kept := by
  obtain ⟨q, _, _, _, -, hq, -, -, rfl⟩ := hs
  refine ⟨q, rfl, hq, fun l s'' w hr hl => ?_⟩
  refine (Lost.run (n := 0) hr ⟨?_, by simpa using hl, fun d hd => ?_⟩).1 w
  · simp [LoadBuffer.ask, LoadBuffer.forget]
  · have := List.mem_of_mem_take hd
    simp [LoadBuffer.ask, LoadBuffer.forget] at this
    grind

/-- What a core asks for is fixed by its state. -/
theorem req_unique {c c₁ c₂ : MulticycleState} {q₁ q₂ : DMemReq}
    (h₁ : multicycleDbusReq c q₁ c₁) (h₂ : multicycleDbusReq c q₂ c₂) :
    q₁.addr = q₂.addr ∧ q₁.we = q₂.we := by
  obtain ⟨i, hi, h₁⟩ := h₁
  obtain ⟨j, hj, h₂⟩ := h₂
  obtain rfl : i = j := by simpa [hi] using hj
  rcases h₁ with ⟨_, _, _, _, hd, h₁⟩ | ⟨_, _, _, _, hd, h₁⟩ <;>
    rcases h₂ with ⟨_, _, _, _, hd', h₂⟩ | ⟨_, _, _, _, hd', h₂⟩ <;> simp_all

/-- **D.**  A core that is at a load, with no word kept for it, stays there until the memory
answers.  So no later store is sent before. -/
theorem case_D {q : DMemReq} {c l} (hr : Run (generalized dev) s l s'')
    (hc : multicycleDbusReq s.core q c) (hq : q.we = false) (hdev : dev q.addr = false)
    (hk : ∀ w, (q.addr, w) ∉ s.dbuf.kept) (hl : answers l = 0) : s''.core = s.core := by
  have hp : ∃ i, s.core.phase = .exec i := hc.imp fun _ h => h.1
  obtain ⟨i, hp⟩ := hp
  induction hr with
  | nil => rfl
  | rule hr hs _ ih =>
    simp only [generalized, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨_, ⟨j, dec, _, hj, hd, he, -⟩, -⟩ := hs
      obtain ⟨j', hj', ⟨_, _, _, _, hd', -⟩ | ⟨_, _, _, _, hd', -⟩⟩ := hc <;>
        · obtain rfl : j = j' := by simpa [hj] using hj'
          simp_all [execNonMem]
    · obtain ⟨b, -, rfl⟩ := hs
      exact ih hc hk hl hp
    · obtain ⟨_, ⟨q, x, -, rfl⟩, rfl⟩ := hs
      exact ih hc hk hl hp
    · obtain ⟨_, _, _, _, ⟨hf, -⟩, -⟩ := hs
      simp [hp] at hf
    · obtain ⟨q', w, _, _, hr, -, -, hw, -⟩ := hs
      exact (hk w ((req_unique hr hc).1 ▸ hw)).elim
    · obtain ⟨q', w, _, _, hr, hw, -⟩ := hs
      simp [← (req_unique hr hc).2, hw] at hq
  | @port s s' _ _ e he _ ih =>
    rcases e with ⟨p, v⟩ | ⟨p, v⟩
    · replace he := generalized_inp.mp he
      simp only [PortList.Fires] at he
      split at he
      · obtain ⟨w, -, b, -, rfl⟩ := he
        exact ih hc hk (by simp_all [answers]) hp
      split at he
      · simp_all [answers]
      split at he
      · obtain ⟨w, -, c, h | h, -⟩ := he <;> simp_all
      · exact he.elim
    · replace he := generalized_out.mp he
      simp only [PortList.Fires] at he
      split at he
      · obtain ⟨w, -, b, -, rfl⟩ := he
        exact ih hc hk hl hp
      split at he
      · obtain ⟨w, -, _, ⟨l, -, rfl⟩, rfl⟩ := he
        exact ih hc hk hl hp
      split at he
      · obtain ⟨q', -, hd, c, hr, -⟩ := he
        simp [(req_unique hr hc).1, hdev] at hd
      · exact he.elim

/-! ## A and B: what can happen -/

section Steps

variable {c : MulticycleState} {ib : LoadBuffer Word} {db : LoadBuffer DMemReq} {l : List (Ev String)}
  {pc : Word} {regs : Regs} {i w : Word}

theorem Run.earlyFetch (a : Word) (h : Run (generalized dev) ⟨c, ib.ask a (some a), db⟩ l s) :
    Run (generalized dev) ⟨c, ib, db⟩ l s :=
  .rule (r := Generalized.earlyFetch) (by simp [generalized]) ⟨_, ⟨a, a, rfl, rfl⟩, rfl⟩ h

theorem Run.earlyLoad (q : DMemReq) (hq : q.we = false)
    (h : Run (generalized dev) ⟨c, ib, db.ask q (some q.addr)⟩ l s) :
    Run (generalized dev) ⟨c, ib, db⟩ l s :=
  .rule (r := Generalized.earlyLoad) (by simp [generalized])
    ⟨_, ⟨q, _, by simp [Request.loads, hq], rfl⟩, rfl⟩ h

theorem Run.ireq {a : Word} {o d k} (h : Run (generalized dev) ⟨c, ⟨o, d, k⟩, db⟩ l s) :
    Run (generalized dev) ⟨c, ⟨a :: o, d, k⟩, db⟩ (ireq a :: l) s :=
  .port (generalized_out.mpr ⟨_, rfl, _, ⟨_, rfl, rfl⟩, rfl⟩) h

theorem Run.dreq {q : DMemReq} {o d k} (h : Run (generalized dev) ⟨c, ib, ⟨o, d, k⟩⟩ l s) :
    Run (generalized dev) ⟨c, ib, ⟨q :: o, d, k⟩⟩ (dreq q :: l) s :=
  .port (generalized_out.mpr ⟨_, rfl, _, ⟨_, rfl, rfl⟩, rfl⟩) h

theorem Run.iresp {x o d k}
    (h : Run (generalized dev) ⟨c, ⟨o, d, (x.map (·, w)).toList ++ k⟩, db⟩ l s) :
    Run (generalized dev) ⟨c, ⟨o, x :: d, k⟩, db⟩ (iresp w :: l) s :=
  .port (generalized_inp.mpr ⟨_, rfl, _, ⟨_, _, rfl, rfl⟩, rfl⟩) h

theorem Run.dresp {x o d k}
    (h : Run (generalized dev) ⟨c, ib, ⟨o, d, (x.map (·, w)).toList ++ k⟩⟩ l s) :
    Run (generalized dev) ⟨c, ib, ⟨o, x :: d, k⟩⟩ (dresp w :: l) s :=
  .port (generalized_inp.mpr ⟨_, rfl, _, ⟨_, _, rfl, rfl⟩, rfl⟩) h

theorem Run.fetch (hk : (pc, i) ∈ ib.kept)
    (h : Run (generalized dev) ⟨⟨⟨pc, regs⟩, .exec i⟩, ib, db⟩ l s) :
    Run (generalized dev) ⟨⟨⟨pc, regs⟩, .fetch⟩, ib, db⟩ l s :=
  .rule (r := Generalized.fetch) (by simp [generalized])
    ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, hk, ⟨rfl, rfl⟩, rfl⟩ h

theorem Run.load {dec q p} (hd : decodeRV32I i = some dec)
    (ha : act pc (readReg regs (rs1 i)) (readReg regs (rs2 i)) dec = .mem q p) (hq : q.we = false)
    (hdev : dev q.addr = false) (hk : (q.addr, w) ∈ db.kept)
    (h : Run (generalized dev) ⟨⟨⟨p.next, writeReg regs p.rd (p.value w)⟩, .fetch⟩, ib, db⟩ l s) :
    Run (generalized dev) ⟨⟨⟨pc, regs⟩, .exec i⟩, ib, db⟩ l s := by
  obtain ⟨c, h₁, h₂⟩ := mem_spec hd ha
  exact .rule (r := Generalized.load dev) (by simp [generalized])
    ⟨_, _, _, _, h₁, hq, hdev, hk, h₂ w, rfl⟩ h

theorem Run.store {dec q p} (hd : decodeRV32I i = some dec)
    (ha : act pc (readReg regs (rs1 i)) (readReg regs (rs2 i)) dec = .mem q p) (hq : q.we = true)
    (hdev : dev q.addr = false)
    (h : Run (generalized dev) ⟨⟨⟨p.next, writeReg regs p.rd (p.value 0)⟩, .fetch⟩, ib,
      (db.forget q.addr).ask q none⟩ l s) :
    Run (generalized dev) ⟨⟨⟨pc, regs⟩, .exec i⟩, ib, db⟩ l s := by
  obtain ⟨c, h₁, h₂⟩ := mem_spec hd ha
  exact .rule (r := Generalized.store dev id) (by simp [generalized])
    ⟨_, _, _, _, h₁, hq, hdev, h₂ 0, rfl⟩ h

end Steps

/-- The start, with registers `regs`. -/
abbrev start (regs : Regs) : Generalized := { core := ⟨⟨0, regs⟩, .fetch⟩ }

/-- Load the word at `a`. -/
abbrev loadOf (a : Word) : DMemReq := ⟨a, 0, 0xF#4, false⟩

/-! `a` is 256 and `b` is 260. -/

/-- `lw x1, 256(x0)` -/
abbrev ld1a : Word := 0x10002083#32
/-- `lw x2, 260(x0)` -/
abbrev ld2b : Word := 0x10402103#32
/-- `sw x1, 260(x0)` -/
abbrev st1b : Word := 0x10102223#32
/-- `lw x2, 256(x0)` -/
abbrev ld2a : Word := 0x10002103#32

/-- All four compute their address from `x0`. -/
theorem from_x0 : rs1 ld1a = 0#5 ∧ rs1 ld2b = 0#5 ∧ rs1 st1b = 0#5 ∧ rs1 ld2a = 0#5 := by decide

/-- **A.**  Two loads are sent one after the other, before any answer. -/
theorem case_A {regs : Regs} (x y : Word) (ha : dev 256#32 = false) (hb : dev 260#32 = false) :
    ∃ s, Run (generalized dev) (start regs) [ireq 0, ireq 4, iresp ld1a, iresp ld2b,
      dreq (loadOf 256), dreq (loadOf 260), dresp x, dresp y] s ∧
      s.core.arch.pc = 8 ∧ readReg s.core.arch.regs 1 = x ∧ readReg s.core.arch.regs 2 = y := by
  refine ⟨_, .earlyFetch 0 <| .earlyFetch 4 <| .ireq <| .ireq <| .iresp <| .iresp <|
    .earlyLoad (loadOf 256) rfl <| .earlyLoad (loadOf 260) rfl <| .dreq <| .dreq <| .dresp <| .dresp <|
    .fetch (i := ld1a) ?_ <| .load (w := x) (dec := .load .lw 1 0 256) rfl rfl rfl ?_ ?_ <|
    .fetch (i := ld2b) ?_ <| .load (w := y) (dec := .load .lw 2 0 260) rfl rfl rfl ?_ ?_ .nil, ?_⟩
  all_goals simp [from_x0, memReq, wordAlign, loadF3, Pend.value, LoadBuffer.ask, readReg, writeReg,
    ha, hb]

/-- **B.**  A load is sent, and answered, before an older store to another address. -/
theorem case_B {regs : Regs} (x y : Word) (ha : dev 256#32 = false) (hb : dev 260#32 = false) :
    ∃ s q, q.addr = 260 ∧ q.we = true ∧
      Run (generalized dev) (start regs) [ireq 0, ireq 4, iresp st1b, iresp ld2a,
        dreq (loadOf 256), dresp x, dreq q, dresp y] s ∧
      s.core.arch.pc = 8 ∧ readReg s.core.arch.regs 2 = x := by
  refine ⟨_, _, ?_, ?_, .earlyFetch 0 <| .earlyFetch 4 <| .ireq <| .ireq <| .iresp <| .iresp <|
    .earlyLoad (loadOf 256) rfl <| .dreq <| .dresp <|
    .fetch (i := st1b) ?_ <| .store (dec := .store .sw 0 1 260) rfl rfl rfl ?_ <|
    .fetch (i := ld2a) ?_ <| .load (w := x) (dec := .load .lw 2 0 256) rfl rfl rfl ?_ ?_ <|
    .dreq <| .dresp .nil, ?_⟩
  all_goals simp [from_x0, memReq, wordAlign, loadF3, storeF3, Pend.value, LoadBuffer.ask,
    LoadBuffer.forget, readReg, writeReg, ha, hb]

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.case_A
#print axioms Graphiti.AtomicActions.Rv32.case_B
#print axioms Graphiti.AtomicActions.Rv32.case_C
#print axioms Graphiti.AtomicActions.Rv32.case_D
