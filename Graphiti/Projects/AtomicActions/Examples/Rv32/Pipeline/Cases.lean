/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline
import Graphiti.Projects.AtomicActions.Examples.Rv32.SpecCases

/-!
# The pipeline does run instructions at the same time

`pipeline_refines` would also hold for a processor that does nothing.  Here are three runs of
the pipeline, from the start, with what is seen on the ports and the registers at the end.

| | Program | |
|---|---|---|
| `run_A` | `ld a; ld b` | both loads are sent before an answer |
| `run_B` | `st b; ld a` | the load is sent, and answered, before the store |
| `run_jump` | `jal 16; st b` | the store is fetched, and never sent |

A and B are the cases of `SpecCases.lean` that the spec allows.
-/

namespace Graphiti.AtomicActions.Rv32.Pipeline

open RTLIL.GeneralizedRV32ISpec
open Module

variable {dev : Word → Bool} {g w pc i v₁ v₂ : Word} {ib : LoadBuffer Word} {db : LoadBuffer DMemReq}
  {mm : Client DMemReq Unit Word} {x : Regs} {marks : List (BitVec 5)} {d : List Token} {e : List Todo}
  {l : List (Ev String)} {s s' s'' : State} {dec : RV32IInsn} {q : DMemReq} {p : Pend}

abbrev Runs (dev : Word → Bool) := Run (pipeline dev).toModule

/-! ## One lemma for each step -/

theorem Runs.fires {a} (ha : a ∈ (pipeline dev).rules) (h : (body dev).fire (bodyCM dev) a s s')
    (k : Runs dev s' l s'') : Runs dev s l s'' :=
  .rule (by rw [pipeline_internals]; exact List.mem_map_of_mem ha) h k

theorem Runs.fetch (k : Runs dev (st (g + 4#32, w) (ib.ask g (some g)) db mm (x, marks) d e) l s) :
    Runs dev (st (g, w) ib db mm (x, marks) d e) l s :=
  .fires (by simp [pipeline]) (fetch_fire.mpr rfl) k

theorem Runs.decode {o u f}
    (hx : ∀ r ∈ marks, r = 0#5 ∨ r ≠ rs1 i ∧ r ≠ rs2 i)
    (k : Runs dev (st (g, w) ⟨o, u, f⟩ db mm (x, marks ++ [rd i])
      (d ++ [((pc, i), readReg x (rs1 i), readReg x (rs2 i))]) e) l s) :
    Runs dev (st (g, w) ⟨o, u, (pc, i) :: f⟩ db mm (x, marks) d e) l s :=
  .fires (by simp [pipeline]) (decode_fire.mpr ⟨_, _, rfl, hx, rfl⟩) k

theorem Runs.drop (hw : pc ≠ w)
    (k : Runs dev (st (g, w) ib db mm (x, marks) d (e ++ [.write 0#5 0#32])) l s) :
    Runs dev (st (g, w) ib db mm (x, marks) (((pc, i), v₁, v₂) :: d) e) l s :=
  .fires (by simp [pipeline]) (drop_fire.mpr ⟨_, _, _, rfl, hw, rfl⟩) k

theorem Runs.exec {next r v} (hd : decodeRV32I i = some dec) (ha : act w v₁ v₂ dec = .write next r v)
    (k : Runs dev (st (if next = w + 4#32 then g else next, next) ib db mm (x, marks) d
      (e ++ [.write r v])) l s) :
    Runs dev (st (g, w) ib db mm (x, marks) (((w, i), v₁, v₂) :: d) e) l s :=
  .fires (by simp [pipeline]) (exec_fire.mpr ⟨_, _, _, _, rfl,
    ⟨⟨dec, hd, by simp [ha, Act.next], by simp [ha, Act.Leaves]⟩, rfl⟩,
    by simp [Todo.Passes, Todo.loads], rfl⟩) k

/-- `exec`, for a store. -/
theorem Runs.post (hd : decodeRV32I i = some dec) (ha : act w v₁ v₂ dec = .mem q p) (hq : q.we = true)
    (k : Runs dev (st (if p.next = w + 4#32 then g else p.next, p.next) ib db mm (x, marks) d
      (e ++ [.mem q ⟨p.rd, p.funct3, p.off⟩])) l s) :
    Runs dev (st (g, w) ib db mm (x, marks) (((w, i), v₁, v₂) :: d) e) l s :=
  .fires (by simp [pipeline]) (exec_fire.mpr ⟨_, _, _, _, rfl,
    ⟨⟨dec, hd, by simp [ha, Act.next], by simp [ha, Act.Leaves]⟩, by simp [Todo.loads, hq]⟩,
    by simp [Todo.Passes, Todo.loads, hq], rfl⟩) k

theorem Runs.load (hd : decodeRV32I i = some dec) (ha : act w v₁ v₂ dec = .mem q p) (hq : q.we = false)
    (hdev : dev q.addr = false) (hp : ∀ y ∈ e, y.stores dev ≠ some q.addr)
    (k : Runs dev (st (if p.next = w + 4#32 then g else p.next, p.next) ib (db.ask q (some q.addr)) mm
      (x, marks) d (e ++ [.mem q ⟨p.rd, p.funct3, p.off⟩])) l s) :
    Runs dev (st (g, w) ib db mm (x, marks) (((w, i), v₁, v₂) :: d) e) l s :=
  .fires (by simp [pipeline]) (load_fire.mpr ⟨_, _, p.next, .mem q ⟨p.rd, p.funct3, p.off⟩, q, rfl,
    ⟨⟨dec, hd, by simp [ha, Act.next], by simp [ha, Act.Leaves]⟩, ⟨_, rfl⟩, by simp [Todo.loads, hq, hdev]⟩,
    by simpa [Todo.Passes, Todo.loads, hq, hdev] using hp, rfl⟩) (by simpa [Request.loads, hq] using k)

theorem Runs.retire {r v m} (k : Runs dev (st (g, w) ib db mm (writeReg x r v, marks) d e) l s) :
    Runs dev (st (g, w) ib db mm (x, m :: marks) d (.write r v :: e)) l s :=
  .fires (by simp [pipeline]) (retire_fire.mpr ⟨_, _, _, _, _, rfl, rfl, rfl⟩) k

theorem Runs.loaded {r m a v o u f} (hq : q.we = false) (hdev : dev q.addr = false)
    (k : Runs dev (st (g, w) ib ⟨o, u, f⟩ mm (writeReg x r.rd (r.value v), marks) d e) l s) :
    Runs dev (st (g, w) ib ⟨o, u, (a, v) :: f⟩ mm (x, m :: marks) d (.mem q r :: e)) l s :=
  .fires (by simp [pipeline]) (loaded_fire.mpr
    ⟨_, _, _, _, _, _, _, rfl, by simp [Todo.loads, hq, hdev], rfl, rfl, rfl⟩) k

theorem Runs.store {r m} (hq : q.we = true) (hdev : dev q.addr = false)
    (k : Runs dev (st (g, w) ib (db.ask q none) mm (x, marks) d e) l s) :
    Runs dev (st (g, w) ib db mm (x, m :: marks) d (.mem q r :: e)) l s :=
  .fires (by simp [pipeline]) (store_fire.mpr
    ⟨_, _, _, _, _, rfl, by simp [Todo.stores, hq, hdev], rfl, rfl⟩) (by simpa [Request.loads, hq] using k)

theorem Runs.ireq {a o u f} (k : Runs dev (st (g, w) ⟨o, u, f⟩ db mm (x, marks) d e) l s) :
    Runs dev (st (g, w) ⟨a :: o, u, f⟩ db mm (x, marks) d e) (ireq a :: l) s :=
  .port (pipeline_out.mpr ⟨_, rfl, _, ⟨_, rfl, rfl⟩, rfl⟩) k

theorem Runs.dreq {o u f} (k : Runs dev (st (g, w) ib ⟨o, u, f⟩ mm (x, marks) d e) l s) :
    Runs dev (st (g, w) ib ⟨q :: o, u, f⟩ mm (x, marks) d e) (dreq q :: l) s :=
  .port (pipeline_out.mpr ⟨_, rfl, _, ⟨_, rfl, rfl⟩, rfl⟩) k

theorem Runs.iresp {a v o u f}
    (k : Runs dev (st (g, w) ⟨o, u, f ++ (a.map (·, v)).toList⟩ db mm (x, marks) d e) l s) :
    Runs dev (st (g, w) ⟨o, a :: u, f⟩ db mm (x, marks) d e) (iresp v :: l) s :=
  .port (pipeline_inp.mpr ⟨_, rfl, _, _, rfl, rfl⟩) k

theorem Runs.dresp {a v o u f}
    (k : Runs dev (st (g, w) ib ⟨o, u, f ++ (a.map (·, v)).toList⟩ mm (x, marks) d e) l s) :
    Runs dev (st (g, w) ib ⟨o, a :: u, f⟩ mm (x, marks) d e) (dresp v :: l) s :=
  .port (pipeline_inp.mpr ⟨_, rfl, _, _, rfl, rfl⟩) k

/-! ## Three runs -/

/-- The start, with registers `x`. -/
abbrev init (x : Regs) : State := st (0, 0) {} {} .idle (x, []) [] []

/-- The registers of a state. -/
abbrev regs (s : State) : Regs := s.2.2.2.2.1.1

theorem fields : rd ld1a = 1#5 ∧ rs2 ld2b = 4#5 ∧ rd st1b = 0#5 := by decide

/-- **A.**  Two loads are sent one after the other, before any answer. -/
theorem run_A (a b : Word) (ha : dev 256#32 = false) (hb : dev 260#32 = false) :
    ∃ q q' s, q.addr = 256 ∧ q'.addr = 260 ∧
      Runs dev (init x) [ireq 0, ireq 4, iresp ld1a, iresp ld2b, dreq q, dreq q', dresp a, dresp b] s ∧
      readReg (regs s) 1 = a ∧ readReg (regs s) 2 = b := by
  refine ⟨_, _, _, ?_, ?_, .fetch <| .fetch <| .ireq <| .ireq <| .iresp <| .iresp <|
    .decode ?_ <| .decode ?_ <|
    .load (dec := .load .lw 1 0 256) rfl rfl rfl ?_ ?_ <|
    .load (dec := .load .lw 2 0 260) rfl rfl rfl ?_ ?_ <|
    .dreq <| .dreq <| .dresp <| .dresp <| .loaded rfl ?_ <| .loaded rfl ?_ <| .nil, ?_⟩
  all_goals simp [from_x0, fields, memReq, wordAlign, loadF3, Todo.stores, Dest.value, Pend.value, readReg,
    writeReg, regs, ha, hb]

/-- **B.**  A load is sent, and answered, before an older store to another address. -/
theorem run_B (a : Word) (ha : dev 256#32 = false) (hb : dev 260#32 = false) :
    ∃ q q' s, q.addr = 256 ∧ q.we = false ∧ q'.addr = 260 ∧ q'.we = true ∧
      Runs dev (init x) [ireq 0, ireq 4, iresp st1b, iresp ld2a, dreq q, dresp a, dreq q'] s ∧
      readReg (regs s) 2 = a := by
  refine ⟨_, _, _, ?_, ?_, ?_, ?_, .fetch <| .fetch <| .ireq <| .ireq <| .iresp <| .iresp <|
    .decode ?_ <| .decode ?_ <| .post (dec := .store .sw 0 1 260) rfl rfl rfl <|
    .load (dec := .load .lw 2 0 256) rfl rfl rfl ?_ ?_ <| .dreq <| .dresp <|
    .store rfl ?_ <| .dreq <| .loaded rfl ?_ <| .nil, ?_⟩
  all_goals simp [from_x0, fields, memReq, wordAlign, loadF3, storeF3, Todo.stores, Dest.value, Pend.value,
    readReg, writeReg, regs, ha, hb]

/-- `jal x1, 16` -/
abbrev jump : Word := 0x010000EF#32

/-- **The wrong path.**  `st b`, after the jump, is fetched and decoded.  It is not sent, and
the next instruction is the one at 16. -/
theorem run_jump : Runs dev (init x) [ireq 0, ireq 4, iresp jump, iresp st1b, ireq 16]
    (st (20, 16) ⟨[], [some 16], []⟩ {} .idle (writeReg x 1 4, []) [] []) := by
  refine .fetch <| .fetch <| .ireq <| .ireq <| .iresp <| .iresp <|
    .decode ?_ <| .exec (dec := .jal 1 16) rfl rfl <| .fetch <| .ireq <| .retire <|
    .decode ?_ <| .drop ?_ <| .retire ?_
  · simp
  · simp
  · decide
  · simpa using Run.nil

end Graphiti.AtomicActions.Rv32.Pipeline

#print axioms Graphiti.AtomicActions.Rv32.Pipeline.run_A
#print axioms Graphiti.AtomicActions.Rv32.Pipeline.run_B
#print axioms Graphiti.AtomicActions.Rv32.Pipeline.run_jump
