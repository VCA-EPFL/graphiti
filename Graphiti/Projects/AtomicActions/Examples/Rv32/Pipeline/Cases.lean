/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline
import Graphiti.Projects.AtomicActions.Examples.Rv32.SpecCases

/-!
# The pipeline does run instructions at the same time

`pipeline_refines` would also hold for a processor that does nothing.  Here are six runs of
the pipeline, from the start, with what is seen on the ports and the registers at the end.

| | Program | |
|---|---|---|
| `run_A` | `ld a; ld b` | both loads are sent before an answer |
| `run_B` | `st b; ld a` | the load is sent, and answered, before the store |
| `run_forward` | `addi x1; add x2, x1, x1` | the second runs before the first has written `x1` |
| `run_shift` | `slli x1` | the word is half done after `exec`, and finished at commit |
| `run_jump` | `jal 16; st b` | the store is fetched, and never sent |
| `run_predict` | `jal 16` | a good guess: after 0 the pipeline fetches 16, and drops nothing |

A and B are the cases of `SpecCases.lean` that the spec allows.
-/

namespace Graphiti.AtomicActions.Rv32.Pipeline

open RTLIL.GeneralizedRV32ISpec
open Module

variable {dev : Word → Bool} {w pc i v₁ v₂ next : Word} {pcs : List Word} {ib : LoadBuffer Word}
  {db : LoadBuffer DMemReq} {mm : Client DMemReq Unit Word} {x : Regs} {m : Entry} {ms : List Entry}
  {r : BitVec 5} {rs : List (BitVec 5)} {d : List Token} {e : List Todo} {l : List (Ev String)}
  {s s' s'' : State} {dec : RV32IInsn} {q : DMemReq} {p : Pend} {b : Dest}

abbrev Runs (dev : Word → Bool) := Run (pipeline dev).toModule

/-! ## One lemma for each step -/

theorem Runs.fires {a} (ha : a ∈ (pipeline dev).rules) (h : (body dev).fire (bodyCM dev) a s s')
    (k : Runs dev s' l s'') : Runs dev s l s'' :=
  .rule (by rw [pipeline_internals]; exact List.mem_map_of_mem ha) h k

/-- Fetch any address. -/
theorem Runs.fetch (a : Word)
    (k : Runs dev (st (w, pcs) (ib.ask a (some a)) db mm (x, ms, rs) d e) l s) :
    Runs dev (st (w, pcs) ib db mm (x, ms, rs) d e) l s :=
  .fires (by simp [pipeline]) (fetch_fire.mpr ⟨a, rfl⟩) k

theorem Runs.decode {o u f} (v₁ v₂ : Word) (h₁ : Board.Reads (x, ms, rs) (some (rs1 i)) v₁)
    (h₂ : Board.Reads (x, ms, rs) (some (rs2 i)) v₂)
    (k : Runs dev (st (w, pcs ++ [pc]) ⟨o, u, f⟩ db mm (x, ms, rs ++ [rd i])
      (d ++ [does pc v₁ v₂ i]) e) l s) :
    Runs dev (st (w, pcs) ⟨o, u, (pc, i) :: f⟩ db mm (x, ms, rs) d e) l s :=
  .fires (by simp [pipeline]) (decode_fire.mpr
    ⟨_, _, (some (rs1 i), some (rs2 i), rd i), _, _, rfl, ⟨.inl rfl, .inl rfl, rfl⟩, h₁, h₂, rfl⟩) k

/-- Lose what was fetched. -/
theorem Runs.lose {o u f} {y : Fetched} (k : Runs dev (st (w, pcs) ⟨o, u, f⟩ db mm (x, ms, rs) d e) l s) :
    Runs dev (st (w, pcs) ⟨o, u, y :: f⟩ db mm (x, ms, rs) d e) l s :=
  .fires (by simp [pipeline]) (lose_fire.mpr ⟨_, _, rfl, rfl⟩) k

theorem Runs.drop {t} (hw : pc ≠ w) (k : Runs dev (st (w, pcs) ib db mm (x, ms, rs) d e) l s) :
    Runs dev (st (w, pc :: pcs) ib db mm (x, ms, r :: rs) (t :: d) e) l s :=
  .fires (by simp [pipeline]) (drop_fire.mpr ⟨_, _, _, _, _, _, rfl, rfl, hw, rfl, rfl⟩) k

theorem Runs.exec {v} (hd : decodeRV32I i = some dec) (ha : (act w v₁ v₂ dec).op dec = .write next v)
    (k : Runs dev (st (next, pcs) ib db mm (x, ms ++ [(r, ⟨true, v⟩)], rs) d (e ++ [.done id])) l s) :
    Runs dev (st (w, w :: pcs) ib db mm (x, ms, r :: rs) (does w v₁ v₂ i :: d) e) l s :=
  .fires (by simp [pipeline]) (exec_fire.mpr ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl,
    ⟨by simp [does, hd, ha, Steps], by simp [Todo.IsLoad]⟩,
    by simp [Todo.Passes, Todo.loads], rfl⟩) k

/-- `exec`, when `f` is left to do with the word `b` to get the value. -/
theorem Runs.half {v b f} (hd : decodeRV32I i = some dec) (ha : (act w v₁ v₂ dec).op dec = .write next v)
    (hf : f b = v)
    (k : Runs dev (st (next, pcs) ib db mm (x, ms ++ [(r, ⟨false, b⟩)], rs) d (e ++ [.done f])) l s) :
    Runs dev (st (w, w :: pcs) ib db mm (x, ms, r :: rs) (does w v₁ v₂ i :: d) e) l s :=
  .fires (by simp [pipeline]) (exec_fire.mpr ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl,
    ⟨by simp [does, hd, ha, Steps, hf], by simp [Todo.IsLoad]⟩,
    by simp [Todo.Passes, Todo.loads], rfl⟩) k

theorem op_mem {u : Word} (hd : decodeRV32I i = some dec) (ha : act w v₁ v₂ dec = .mem q p)
    (hu : clean ((Dest.mk p.funct3 p.off).send q u) = clean q) :
    Steps (does w v₁ v₂ i) (p.next, ⟨false, u⟩) (.mem q ⟨p.funct3, p.off⟩) := by
  simp [does, hd, ha, Steps, hu]

/-- `exec`, for a store: `x` keeps the data `u`. -/
theorem Runs.post (u : Word) (hu : ((Dest.mk p.funct3 p.off).send q u) = q) (hd : decodeRV32I i = some dec) (ha : act w v₁ v₂ dec = .mem q p) (hq : q.we = true)
    (k : Runs dev (st (p.next, pcs) ib db mm (x, ms ++ [(r, ⟨false, u⟩)], rs) d
      (e ++ [.mem q ⟨p.funct3, p.off⟩])) l s) :
    Runs dev (st (w, w :: pcs) ib db mm (x, ms, r :: rs) (does w v₁ v₂ i :: d) e) l s :=
  .fires (by simp [pipeline]) (exec_fire.mpr ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl,
    ⟨op_mem hd ha (by rw [hu]), by grind [Todo.IsLoad, clean]⟩, by simp [Todo.Passes, Todo.loads, early, hq], rfl⟩) k

theorem Runs.load (hd : decodeRV32I i = some dec) (ha : act w v₁ v₂ dec = .mem q p) (hq : q.we = false)
    (hdev : dev q.addr = false) (hp : ∀ y ∈ e, y.stores dev ≠ some q.addr)
    (k : Runs dev (st (p.next, pcs) ib (db.ask q (some q.addr)) mm (x, ms ++ [(r, ⟨false, 0#32⟩)], rs) d
      (e ++ [.mem q ⟨p.funct3, p.off⟩])) l s) :
    Runs dev (st (w, w :: pcs) ib db mm (x, ms, r :: rs) (does w v₁ v₂ i :: d) e) l s :=
  .fires (by simp [pipeline]) (load_fire.mpr
    ⟨_, _, _, _, _, p.next, ⟨false, 0#32⟩, .mem q ⟨p.funct3, p.off⟩, q, rfl, rfl, rfl,
    ⟨op_mem hd ha (by simp [clean, Dest.send, hq]), hq, _, _, rfl, rfl⟩, by simpa [Todo.Passes, Todo.loads, early, hq, hdev] using hp, rfl⟩)
    (by simpa [early, hq, hdev] using k)

theorem Runs.retire {h f} (k : Runs dev (st (w, pcs) ib db mm (writeReg x r (f h.word), ms, rs) d e) l s) :
    Runs dev (st (w, pcs) ib db mm (x, (r, h) :: ms, rs) d (.done f :: e)) l s :=
  .fires (by simp [pipeline]) (retire_fire.mpr ⟨_, _, _, _, rfl, rfl, rfl⟩) k

theorem Runs.loaded {a v o u f h} (hq : q.we = false) (hdev : dev q.addr = false)
    (k : Runs dev (st (w, pcs) ib ⟨o, u, f⟩ mm (writeReg x r (b.value v), ms, rs) d e) l s) :
    Runs dev (st (w, pcs) ib ⟨o, u, (a, v) :: f⟩ mm (x, (r, h) :: ms, rs) d (.mem q b :: e)) l s :=
  .fires (by simp [pipeline]) (loaded_fire.mpr
    ⟨_, _, _, _, _, _, _, rfl, by simp [early, hq, hdev], rfl, rfl, rfl⟩) k

theorem Runs.store {h} (hq : q.we = true) (hdev : dev q.addr = false)
    (k : Runs dev (st (w, pcs) ib (db.ask (b.send q h.word) none) mm (x, ms, rs) d e) l s) :
    Runs dev (st (w, pcs) ib db mm (x, (0#5, h) :: ms, rs) d (.mem q b :: e)) l s :=
  .fires (by simp [pipeline]) (store_fire.mpr
    ⟨_, _, _, _, _, 0#32, rfl, by simp [Todo.stores, hq, hdev], rfl, rfl⟩)
    (by simpa [early, hq] using k)

theorem Runs.ireq {a o u f} (k : Runs dev (st (w, pcs) ⟨o, u, f⟩ db mm (x, ms, rs) d e) l s) :
    Runs dev (st (w, pcs) ⟨a :: o, u, f⟩ db mm (x, ms, rs) d e) (ireq a :: l) s :=
  .port (pipeline_out.mpr ⟨_, rfl, _, ⟨_, rfl, rfl⟩, rfl⟩) k

theorem Runs.dreq {o u f} (k : Runs dev (st (w, pcs) ib ⟨o, u, f⟩ mm (x, ms, rs) d e) l s) :
    Runs dev (st (w, pcs) ib ⟨q :: o, u, f⟩ mm (x, ms, rs) d e) (dreq q :: l) s :=
  .port (pipeline_out.mpr ⟨_, rfl, _, ⟨_, rfl, rfl⟩, rfl⟩) k

theorem Runs.iresp {a v o u f}
    (k : Runs dev (st (w, pcs) ⟨o, u, f ++ (a.map (·, v)).toList⟩ db mm (x, ms, rs) d e) l s) :
    Runs dev (st (w, pcs) ⟨o, a :: u, f⟩ db mm (x, ms, rs) d e) (iresp v :: l) s :=
  .port (pipeline_inp.mpr ⟨_, rfl, _, _, rfl, rfl⟩) k

theorem Runs.dresp {a v o u f}
    (k : Runs dev (st (w, pcs) ib ⟨o, u, f ++ (a.map (·, v)).toList⟩ mm (x, ms, rs) d e) l s) :
    Runs dev (st (w, pcs) ib ⟨o, a :: u, f⟩ mm (x, ms, rs) d e) (dresp v :: l) s :=
  .port (pipeline_inp.mpr ⟨_, rfl, _, _, rfl, rfl⟩) k

/-! ## Six runs -/

/-- The start, with registers `x`. -/
abbrev init (x : Regs) : State := st (0, []) {} {} .idle (x, [], []) [] []

/-- The registers of a state. -/
abbrev regs (s : State) : Regs := s.2.2.2.2.1.1

theorem fields : rd ld1a = 1#5 ∧ rd ld2a = 2#5 ∧ rd ld2b = 2#5 ∧ rd st1b = 0#5 ∧
    rs1 ld1a = 0#5 ∧ rs2 ld1a = 0#5 ∧ rs1 ld2b = 0#5 ∧ rs2 ld2b = 4#5 ∧ rs1 st1b = 0#5 ∧
    rs2 st1b = 1#5 ∧ rs1 ld2a = 0#5 ∧ rs2 ld2a = 0#5 := by decide

/-- **A.**  Two loads are sent one after the other, before any answer. -/
theorem run_A (a b : Word) (ha : dev 256#32 = false) (hb : dev 260#32 = false) :
    ∃ q q' s, q.addr = 256 ∧ q'.addr = 260 ∧
      Runs dev (init x) [ireq 0, ireq 4, iresp ld1a, iresp ld2b, dreq q, dreq q', dresp a, dresp b] s ∧
      readReg (regs s) 1 = a ∧ readReg (regs s) 2 = b := by
  refine ⟨_, _, _, ?_, ?_, .fetch 0 <| .fetch 4 <| .ireq <| .ireq <| .iresp <| .iresp <|
    .decode 0 0 ?_ ?_ <| .decode 0 (readReg x 4) ?_ ?_ <|
    .load (dec := .load .lw 1 0 256) rfl rfl rfl ?_ ?_ <|
    .load (dec := .load .lw 2 0 260) rfl rfl rfl ?_ ?_ <|
    .dreq <| .dreq <| .dresp <| .dresp <| .loaded rfl ?_ <| .loaded rfl ?_ <| .nil, ?_⟩
  all_goals simp [fields, Board.Reads, Board.writes, look, memReq, wordAlign, loadF3, Todo.stores,
    Dest.value, Pend.value, readReg, writeReg, regs, ha, hb]

/-- **B.**  A load is sent, and answered, before an older store to another address. -/
theorem run_B (a : Word) (ha : dev 256#32 = false) (hb : dev 260#32 = false) :
    ∃ q q' s, q.addr = 256 ∧ q.we = false ∧ q'.addr = 260 ∧ q'.we = true ∧
      Runs dev (init x) [ireq 0, ireq 4, iresp st1b, iresp ld2a, dreq q, dresp a, dreq q'] s ∧
      readReg (regs s) 2 = a := by
  refine ⟨_, _, _, ?_, ?_, ?_, ?_, .fetch 0 <| .fetch 4 <| .ireq <| .ireq <| .iresp <| .iresp <|
    .decode 0 (readReg x 1) ?_ ?_ <| .decode 0 0 ?_ ?_ <|
    .post (readReg x 1) ?_ (dec := .store .sw 0 1 260) rfl rfl rfl <|
    .load (dec := .load .lw 2 0 256) rfl rfl rfl ?_ ?_ <| .dreq <| .dresp <|
    .store rfl ?_ <| .dreq <| .loaded rfl ?_ <| .nil, ?_⟩
  all_goals simp [fields, Board.Reads, Board.writes, look, memReq, wordAlign, loadF3, storeF3,
    Todo.stores, Dest.send, shift, Dest.value, Pend.value, readReg, writeReg, regs, ha, hb]

/-- `addi x1, x0, 5` -/
abbrev five : Word := 0x00500093#32

/-- `add x2, x1, x1` -/
abbrev double : Word := 0x00108133#32

theorem fields' : rd five = 1#5 ∧ rs1 five = 0#5 ∧ rs2 five = 5#5 ∧ rd double = 2#5 ∧
    rs1 double = 1#5 ∧ rs2 double = 1#5 := by decide

/-- **Forwarding.**  Both instructions run before one of them writes its register. -/
theorem run_forward : ∃ x', Runs dev (init x) [ireq 0, ireq 4, iresp five, iresp double]
      (st (8, []) {} {} .idle (x, [(1, ⟨true, 5⟩), (2, ⟨true, 10⟩)], []) [] [.done id, .done id]) ∧
    Runs dev (st (8, []) {} {} .idle (x, [(1, ⟨true, 5⟩), (2, ⟨true, 10⟩)], []) [] [.done id, .done id]) []
      (st (8, []) {} {} .idle (x', [], []) [] []) ∧ readReg x' 2 = 10 := by
  refine ⟨_, .fetch 0 <| .fetch 4 <| .ireq <| .ireq <| .iresp <| .iresp <|
    .decode 0 (readReg x 5) ?_ ?_ <| .exec (dec := .opImm .add 1 0 5) rfl rfl <|
    .decode 5 5 ?_ ?_ <| .exec (dec := .opReg .add 2 1 1) rfl rfl <| .nil,
    .retire <| .retire .nil, ?_⟩
  all_goals simp [fields', Board.Reads, Board.writes, Entry.write, Held.value, look, readReg, writeReg,
    execAluOp]

/-- `slli x1, x5, 3` -/
abbrev shl : Word := 0x00329093#32

theorem shift_fields : rd shl = 1#5 ∧ rs1 shl = 5#5 ∧ rs2 shl = 3#5 := by decide

/-- **Two stages.**  After `exec`, `x` keeps the word to shift, and no other instruction may use
it; the shift is done at commit. -/
theorem run_shift : ∃ s, Runs dev (init x) [ireq 0, iresp shl] s ∧
    readReg (regs s) 1 = readReg x 5 <<< 3 := by
  refine ⟨_, .fetch 0 <| .ireq <| .iresp <| .decode (readReg x 5) (readReg x 3) ?_ ?_ <|
    .half (b := readReg x 5) (f := (· <<< 3)) (dec := .opImm .sll 1 5 3) rfl rfl ?_ <| .retire .nil, ?_⟩
  all_goals simp [shift_fields, Board.Reads, Board.writes, look, readReg, writeReg, regs, execAluOp]

/-- `jal x1, 16` -/
abbrev jump : Word := 0x010000EF#32

theorem jump_fields : rd jump = 1#5 ∧ rs1 jump = 0#5 ∧ rs2 jump = 16#5 := by decide

/-- **The wrong path.**  `st b`, after the jump, is fetched and decoded.  It is not sent, and
the next instruction is the one at 16.  `ld1a`, fetched after it, is lost without decoding. -/
theorem run_jump : Runs dev (init x) [ireq 0, ireq 4, ireq 8, iresp jump, iresp st1b, iresp ld1a, ireq 16]
    (st (16, []) ⟨[], [some 16], []⟩ {} .idle (writeReg x 1 4, [], []) [] []) := by
  refine .fetch 0 <| .fetch 4 <| .fetch 8 <| .ireq <| .ireq <| .ireq <| .iresp <| .iresp <| .iresp <|
    .decode 0 (readReg x 16) ?_ ?_ <| .exec (dec := .jal 1 16) rfl rfl <| .fetch 16 <| .ireq <|
    .decode 0 4 ?_ ?_ <| .drop ?_ <| .lose <| .retire .nil
  all_goals simp [fields, jump_fields, Entry.write, Held.value, Board.Reads, Board.writes, look, readReg]

/-- **A good guess.**  The instruction at 16 is fetched before the jump is known. -/
theorem run_predict : Runs dev (init x) [ireq 0, ireq 16, iresp jump]
    (st (16, []) ⟨[], [some 16], []⟩ {} .idle (writeReg x 1 4, [], []) [] []) := by
  refine .fetch 0 <| .fetch 16 <| .ireq <| .ireq <| .iresp <|
    .decode 0 (readReg x 16) ?_ ?_ <| .exec (dec := .jal 1 16) rfl rfl <| .retire .nil
  all_goals simp [jump_fields, Board.Reads, Board.writes, look, readReg]

end Graphiti.AtomicActions.Rv32.Pipeline

#print axioms Graphiti.AtomicActions.Rv32.Pipeline.run_A
#print axioms Graphiti.AtomicActions.Rv32.Pipeline.run_B
#print axioms Graphiti.AtomicActions.Rv32.Pipeline.run_forward
#print axioms Graphiti.AtomicActions.Rv32.Pipeline.run_shift
#print axioms Graphiti.AtomicActions.Rv32.Pipeline.run_jump
#print axioms Graphiti.AtomicActions.Rv32.Pipeline.run_predict
