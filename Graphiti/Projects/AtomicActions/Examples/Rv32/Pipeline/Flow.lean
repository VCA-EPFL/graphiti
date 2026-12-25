/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline

/-!
# The instructions in flight

An instruction of the pipeline runs before the older ones have written, so its result must
not depend on what they write, unless this is known.  This is said directly.
`After x ms x'`: the writes `ms` lead from the registers `x` to `x'`, and a value that is not
known can be **anything**.  `Flow` follows the instructions that ran: after each of them, for
every value that it can write, the next one is still what the instruction at this address
leaves to do.  `Ready` is the same for the instructions that did not run yet.
-/

namespace Graphiti.AtomicActions.Rv32

open Module
open RTLIL.GeneralizedRV32ISpec

namespace Pipeline

/-! ## One instruction -/

/-- `i` at `pc`, with the registers `x`. -/
abbrev token (x : Regs) (pc i : Word) : Token := does pc (readReg x (rs1 i)) (readReg x (rs2 i)) i

def Act.dst : Act → BitVec 5
  | .write _ r _ => r
  | .mem _ p => p.rd

theorem rd_eq {i : Word} : rd i = if (i.extractLsb' 0 7).getLsbD 5 && !(i.extractLsb' 0 7).getLsbD 4 &&
    !(i.extractLsb' 0 7).getLsbD 2 then 0#5 else i.extractLsb' 7 5 := by
  simp [rd, noRd]

theorem act_dst {i pc v w dec} (h : decodeRV32I i = some dec) : Act.dst (act pc v w dec) = rd i := by
  revert h
  rw [rd_eq]
  fun_cases decodeRV32I i <;> rintro ⟨⟩ <;>
    simp_all +zetaDelta [act, Act.dst, -BitVec.extractLsb'_extractLsb'_of_le]

/-- The data of a load does not matter to the spec. -/
theorem req_clean {c s} {q q' : DMemReq} (hq : clean q' = clean q) (h : multicycleDbusReq c q s) :
    multicycleDbusReq c q' s := by
  obtain ⟨a, w, l, b⟩ := q
  obtain ⟨a', w', l', b'⟩ := q'
  unfold multicycleDbusReq at *
  cases b <;> cases b' <;> simp_all [clean]

section

variable {x : Regs} {pc i next : Word} {o : Held} {f : Word → Word} {q : DMemReq} {r : Dest}

theorem Steps.done (h : Steps (token x pc i) (next, o) (.done f)) : multicycleExecNonMem
    ⟨⟨pc, x⟩, .exec i⟩ ⟨⟨next, writeReg x (rd i) (f o.word)⟩, .fetch⟩ := by
  cases hd : decodeRV32I i with
  | none => simp [does, hd, Steps] at h
  | some dec =>
    have e := execNonMem_eq (st := ⟨pc, x⟩) hd
    have := act_dst (pc := pc) (v := readReg x (rs1 i)) (w := readReg x (rs2 i)) hd
    refine ⟨i, dec, _, rfl, hd, e.trans ?_, rfl⟩
    rw [← this]
    simp only [does, hd, Option.map_some] at h
    cases dec <;> simp_all [act, Act.op, Steps, Act.dst] <;> grind [writeReg_zero]

/-- The word that is written at commit is the value that the others have seen. -/
theorem Steps.known (h : Steps (token x pc i) (next, o) (.done f)) :
    writeReg x (rd i) (o.value.getD (f o.word)) = writeReg x (rd i) (f o.word) := by
  cases hd : decodeRV32I i with
  | none => simp [does, hd, Steps] at h
  | some dec =>
    have := act_dst (pc := pc) (v := readReg x (rs1 i)) (w := readReg x (rs2 i)) hd
    simp only [does, hd, Option.map_some] at h
    cases dec <;> simp_all [act, Act.op, Steps, Act.dst, Held.value] <;> grind [writeReg_zero]

theorem Steps.mem (h : Steps (token x pc i) (next, o) (.mem q r)) : o.value = none ∧
    ∃ s, multicycleDbusReq ⟨⟨pc, x⟩, .exec i⟩ (r.send q o.word) s ∧ ∀ w,
      multicycleDbusResp s w ⟨⟨next, writeReg x (rd i) (r.value w)⟩, .fetch⟩ := by
  cases hd : decodeRV32I i with
  | none => simp [does, hd, Steps] at h
  | some dec =>
    have := act_dst (pc := pc) (v := readReg x (rs1 i)) (w := readReg x (rs2 i)) hd
    simp only [does, hd, Option.map_some] at h
    cases ha : act pc (readReg x (rs1 i)) (readReg x (rs2 i)) dec with
    | write => cases dec <;> simp [ha, Act.op, Steps] at h
    | mem q' p =>
      obtain ⟨rfl, hk, hq, rfl⟩ : next = p.next ∧ o.known = false ∧
          clean (r.send q o.word) = clean q' ∧ r = ⟨p.funct3, p.off⟩ := by
        simp only [ha, Act.op_mem, Steps, Todo.mem.injEq] at h
        grind
      obtain ⟨s, h₁, h₂⟩ := mem_spec hd ha
      simp only [ha, Act.dst] at this
      exact ⟨by simp [Held.value, hk], s, req_clean hq h₁, this ▸ h₂⟩

/-- A store writes `x0`. -/
theorem Steps.store (h : Steps (token x pc i) (next, o) (.mem q r)) (hq : q.we = true) :
    rd i = 0#5 := by
  cases hd : decodeRV32I i with
  | none => simp [does, hd, Steps] at h
  | some dec =>
    have := act_dst (pc := pc) (v := readReg x (rs1 i)) (w := readReg x (rs2 i)) hd
    cases dec <;> simp_all [does, act, Steps, Act.op, Act.dst, clean, memReq, Dest.send]

end

/-! ## Writes in flight -/

def After (x : Regs) : List Write → Regs → Prop
  | [], x' => x' = x
  | (r, o) :: ms, x' => ∃ v, After (writeReg x r (o.getD v)) ms x'

section

variable {x x' : Regs} {ms ms' : List Write} {f : BitVec 5 → Option Word} {r : BitVec 5} {v : Word}

theorem After.append : After x (ms ++ ms') x' ↔ ∃ y, After x ms y ∧ After y ms' x' := by
  induction ms generalizing x with
  | nil => simp [After]
  | cons m ms ih => simp [After, ih]; grind

theorem writeReg_same : writeReg x r (readReg x r) = x := by
  funext k
  by_cases h : r = 0#5
  · simp [h]
  by_cases hk : k.val = r.toNat
  · obtain rfl : k = ⟨r.toNat, r.isLt⟩ := Fin.ext hk
    simp [writeReg, readReg, h]
  · simp [writeReg, h, hk]

/-- **Forwarding is right**: if the value of a register is known, it is the value once the
writes are done. -/
theorem After.look (h : After x ms x') (hf : ∀ r v, f r = some v → readReg x r = v)
    (hr : look f ms r = some v) : readReg x' r = v := by
  induction ms generalizing x f with
  | nil => exact h ▸ hf r v hr
  | cons m ms ih =>
    obtain ⟨w, h⟩ := h
    refine ih h (fun a u ha => ?_) hr
    by_cases h' : a = m.1 <;> by_cases h0 : m.1 = 0#5 <;>
      grind [readReg_writeReg_eq, readReg_writeReg_ne, writeReg_zero]

/-- What `rd` answers. -/
theorem _root_.Graphiti.AtomicActions.Rv32.Board.Reads.value {s : Board} {q}
    (h : s.Reads q v) (hq : q = some r) (hx : After s.1 s.writes x') : readReg x' r = v :=
  hx.look (by simp) (h r hq)

end

/-! ## The instructions in flight -/

/-- With the registers `x`, the entry `t` leads from `pc` to `next`: it is what the instruction
at `pc` leaves to do, and `m` is the register and the word that `x` keeps. -/
def Leads (kept : List (Word × Word)) (x : Regs) (pc : Word) (t : Todo) (m : Entry) (next : Word) :
    Prop :=
  ∃ i, (pc, i) ∈ kept ∧ m.1 = rd i ∧ Steps (token x pc i) (next, m.2) t

def Flow (kept : List (Word × Word)) (x : Regs) (pc : Word) : List Todo → List Entry → Word → Prop
  | [], [], want => pc = want
  | t :: es, m :: ms, want => ∃ next, Leads kept x pc t m next ∧
      ∀ v, Flow kept (writeReg x m.1 (m.2.value.getD v)) next es ms want
  | _, _, _ => False

/-- The instructions `d`, at the addresses `pcs`, will write the registers `rs`.  They have
their operands: the writes before them, `ms`, do not change what they do. -/
def Ready (kept : List (Word × Word)) (x : Regs) :
    List Write → List Word → List (BitVec 5) → List Token → Prop
  | _, [], [], [] => True
  | ms, pc :: pcs, r :: rs, t :: d => (∃ i, (pc, i) ∈ kept ∧ r = rd i ∧
      ∀ x', After x ms x' → t = token x' pc i) ∧ Ready kept x (ms ++ [(r, none)]) pcs rs d
  | _, _, _, _ => False

section

variable {kept kept' : List (Word × Word)} {x x' : Regs} {pc want next i : Word} {es : List Todo}
  {t : Todo} {m : Entry} {ms : List Entry} {ws ws' : List Write} {pcs : List Word} {rs : List (BitVec 5)}
  {d : List Token} {f : Token}

theorem Flow.uncons (h : Flow kept x pc (t :: es) ms want) : ∃ m ms' next, ms = m :: ms' ∧
    Leads kept x pc t m next ∧ ∀ v, Flow kept (writeReg x m.1 (m.2.value.getD v)) next es ms' want := by
  cases ms with
  | nil => exact h.elim
  | cons m ms => exact ⟨m, ms, h.choose, rfl, h.choose_spec⟩

theorem Flow.mono (h : Flow kept x pc es ms want) (hk : ∀ y ∈ kept, y ∈ kept') :
    Flow kept' x pc es ms want := by
  induction es generalizing x pc ms with
  | nil => cases ms <;> exact h
  | cons t es ih => cases ms with
    | nil => exact h
    | cons m ms =>
      obtain ⟨next, ⟨i, hi, h₁⟩, h₂⟩ := h
      exact ⟨next, ⟨i, hk _ hi, h₁⟩, fun v => ih (h₂ v)⟩

/-- One more entry. -/
theorem Flow.push (h : Flow kept x pc es ms want)
    (ht : ∀ x', After x (ms.map Entry.write) x' → Leads kept x' want t m next) :
    Flow kept x pc (es ++ [t]) (ms ++ [m]) next := by
  induction es generalizing x pc ms with
  | nil => cases ms <;> simp_all [Flow, After]
  | cons s es ih =>
    cases ms with
    | nil => exact h.elim
    | cons n ms =>
      obtain ⟨next', h₁, h₂⟩ := h
      exact ⟨next', h₁, fun v => ih (h₂ v) fun x' hx => ht x' ⟨v, hx⟩⟩

theorem Ready.mono (h : Ready kept x ws pcs rs d) (hk : ∀ y ∈ kept, y ∈ kept') :
    Ready kept' x ws pcs rs d := by
  induction d generalizing ws pcs rs <;> cases pcs <;> cases rs <;> grind [Ready]

/-- Fewer writes to wait for, or more that are known. -/
theorem Ready.weaken (h : Ready kept x ws pcs rs d) (hm : ∀ y, After x' ws' y → After x ws y) :
    Ready kept x' ws' pcs rs d := by
  induction d generalizing ws ws' pcs rs <;> cases pcs <;> cases rs <;> grind [Ready, After.append]

theorem Ready.push (h : Ready kept x ws pcs rs d) (hi : (pc, i) ∈ kept)
    (ht : ∀ x', After x (ws ++ rs.map (·, none)) x' → f = token x' pc i) :
    Ready kept x ws (pcs ++ [pc]) (rs ++ [rd i]) (d ++ [f]) := by
  induction d generalizing ws pcs rs with
  | nil => cases pcs <;> cases rs <;> simp_all [Ready]; exact ⟨i, hi, rfl, ht⟩
  | cons t d ih => cases pcs <;> cases rs <;> first | exact ⟨h.1, ih h.2 (by simpa using ht)⟩ | exact h.elim

end

end Pipeline

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.Pipeline.After.look
