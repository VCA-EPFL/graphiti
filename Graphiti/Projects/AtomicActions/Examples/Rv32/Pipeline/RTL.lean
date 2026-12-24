/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Checks
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Correct

/-!
# Example: the pipelined RV32I processor as a netlist

In each cycle, the calls that the wires show are those of the rules that fire (`cycle`).  So
the netlist implements the design (`rtl_sound`), and the design implements the generalized
specification (`rtl_correct`).  The devices are at the addresses from `0x80000000` on.
-/

namespace Graphiti.AtomicActions.Rv32.Pipeline

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open Datapath hiding cells rd loaded

/-! ## A cycle -/

/-- An instruction with the words that it read. -/
def tokOf (b : BitVec 128) : Token :=
  ((b.extractLsb' 0 32, b.extractLsb' 32 32), (b.extractLsb' 64 32, b.extractLsb' 96 32))

abbrev ibPins := Loader.pins "ib" (id : Word → Word) Loader.fetchedOf
abbrev dbPins := Loader.pins (m := 0) "db" reqOf (id : Word → Word)
abbrev mmPins := Client.pins "mm" reqOf (fun _ : BitVec 1 => ()) (id : Word → Word)
abbrev dPins := Queue.pins "d" tokOf

/-- What the parts offer in a cycle, and what they are asked for. -/
def offers (env : NetEnv) (t : Nat) : List Offer :=
  (((((Board.pins.offers (uX.view Board.pins env t) ++
    PcUnit.pins.offers (uP.view PcUnit.pins env t)) ++ ibPins.offers (uIb.view ibPins env t)) ++
    dbPins.offers (uDb.view dbPins env t)) ++ mmPins.offers (uMm.view mmPins env t)) ++
    dPins.offers (uD.view dPins env t)) ++ Todos.pins.offers (uE.view Todos.pins env t)

/-- The nets in `control` are the right ones. -/
theorem nets {env t} : control.Nets env t (offers env t) := by
  have one : evalBitsW env t 1 [.one] = 1#1 := rfl
  simp only [Schedule.Nets, control, List.map, one]
  rfl

/-- Each part follows its spec, so together they follow `parts`. -/
theorem inside : Inside rtl parts partsCM ((((((Board.pins.refs ++ PcUnit.pins.refs) ++
    ibPins.refs) ++ dbPins.refs) ++ mmPins.refs) ++ dPins.refs) ++ Todos.pins.refs)
    fun env t => (offers env t).flatMap Offer.shown := by
  simp only [offers, List.flatMap_append, Pinout.offers_shown]
  exact .and (.and (.and (.and (.and (.and
    (Instance.inside fits_x rfl Board.pins_fit fun _ => Board.rtl_tracks)
    (Instance.inside fits_p rfl PcUnit.pins_fit fun _ => PcUnit.rtl_tracks) (by check_order))
    (Instance.inside fits_ib rfl Loader.pins_fit fun _ => Loader.rtl_tracks Loader.reads_ib
      (by decide) (by decide) (by decide)) (by check_order))
    (Instance.inside fits_db rfl Loader.pins_fit fun _ => Loader.rtl_tracks Loader.reads_db
      (by decide) (by decide) (by decide)) (by check_order))
    (Instance.inside fits_mm rfl Client.pins_fit fun _ => Client.rtl_tracks) (by check_order))
    (Instance.inside fits_d rfl Queue.pins_fit fun _ => Queue.rtl_tracks) (by check_order))
    (Instance.inside fits_e rfl Todos.pins_fit fun _ => Todos.rtl_tracks) (by check_order)

/-! ## The bits between the stages -/

section Bits

variable {env : NetEnv} {t : Nat}

theorem ask_eq : reqOf (evalBitsW env t 69 askBits) =
    ⟨evalBitsW env t 32 reqAddr, evalBitsW env t 32 (bus 32 reqData),
      evalBitsW env t 4 (bus 4 reqSel), evalBitsW env t 1 [.net isStore] = 1#1⟩ := by
  simp only [reqOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rfl

theorem req_eq {k : Nat} : reqOf (evalBitsW env t 69 (bus 69 k)) =
    ⟨evalBitsW env t 32 (bus 32 k), evalBitsW env t 32 (bus 32 (k + 32)),
      evalBitsW env t 4 (bus 4 (k + 64)), evalBitsW env t 1 (bus 1 (k + 68)) = 1#1⟩ := by
  have h := fun i n (h : i + n ≤ 69) => bus_part (env := env) (t := t) (lo := k) i h
  simp only [reqOf, ← h 0 32 (by omega), ← h 32 32 (by omega), ← h 64 4 (by omega),
    ← h 68 1 (by omega), Nat.add_zero]

theorem tok_eq {f v v' w : Nat} : tokOf (evalBitsW env t 128 (bus 32 f ++ (bus 32 v ++
    (bus 32 v' ++ bus 32 w)))) = ((evalBitsW env t 32 (bus 32 f), evalBitsW env t 32 (bus 32 v)),
      (evalBitsW env t 32 (bus 32 v'), evalBitsW env t 32 (bus 32 w))) := by
  simp only [tokOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rfl

/-- What `ib.recv` shows. -/
theorem fetched_eq {k : Nat} : Loader.fetchedOf (evalBitsW env t 64 (bus 64 k)) =
    (evalBitsW env t 32 (bus 32 k), evalBitsW env t 32 (bus 32 (k + 32))) := by
  have h := fun i (h : i + 32 ≤ 64) => bus_part (env := env) (t := t) (lo := k) (n := 32) i h
  simp only [Loader.fetchedOf, ← h 0 (by omega), ← h 32 (by omega), Nat.add_zero]

/-- What `d.enq` gets. -/
theorem issued_eq {k v w : Nat} :
    tokOf (evalBitsW env t 128 (bus 64 k ++ (bus 32 v ++ bus 32 w))) =
      (Loader.fetchedOf (evalBitsW env t 64 (bus 64 k)),
        (evalBitsW env t 32 (bus 32 v), evalBitsW env t 32 (bus 32 w))) := by
  simp only [tokOf, Loader.fetchedOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rfl

theorem bit_eq {w : Nat} {x : BitVec w} {k : Nat} :
    x.getLsbD k = decide (x.extractLsb' k 1 = 1#1) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← ofBool_eq_one]
  constructor <;> intro h <;> rw [← h] <;> apply BitVec.eq_of_getLsbD_eq <;> simp

theorem todo_eq {l : List Bit} : todoOf (evalBitsW env t 80 l) =
    if evalBitsW env t 1 (l.take 1) = 1#1 then
      .mem (reqOf (evalBitsW env t 69 ((l.drop 1).take 69))) ⟨evalBitsW env t 5 ((l.drop 70).take 5),
        evalBitsW env t 3 ((l.drop 75).take 3), evalBitsW env t 2 ((l.drop 78).take 2)⟩
    else .write (evalBitsW env t 5 ((l.drop 70).take 5)) (evalBitsW env t 32 ((l.drop 33).take 32)) := by
  simp only [todoOf, bit_eq, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff, List.drop_zero,
    decide_eq_true_eq]

/-- The oldest thing to do. -/
theorem top_eq : todoOf (evalBitsW env t 80 topBits) =
    if evalBitsW env t 1 [.net top] = 1#1 then
      .mem (reqOf (evalBitsW env t 69 (bus 69 (top + 1)))) ⟨evalBitsW env t 5 (bus 5 (todo + 32)),
        evalBitsW env t 3 (bus 3 (todo + 37)), evalBitsW env t 2 (bus 2 (todo + 40))⟩
    else .write (evalBitsW env t 5 (bus 5 (todo + 32))) (evalBitsW env t 32 (bus 32 (top + 33))) :=
  todo_eq

/-- The new thing to do. -/
theorem new_eq : todoOf (evalBitsW env t 80 newBits) =
    if evalBitsW env t 1 [.net 7412] = 1#1 then
      .mem ⟨evalBitsW env t 32 reqAddr, evalBitsW env t 32 (bus 32 7500),
        evalBitsW env t 4 (bus 4 reqSel), evalBitsW env t 1 [.net isStore] = 1#1⟩
        ⟨evalBitsW env t 5 (bus 5 7440), evalBitsW env t 3 (bus 3 (insn + 12)),
          evalBitsW env t 2 (bus 2 addr)⟩
    else .write (evalBitsW env t 5 (bus 5 7440)) (evalBitsW env t 32 (bus 32 7500)) := by
  refine todo_eq.trans ?_
  simp only [reqOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rfl

theorem mmio_ask : mmio (evalBitsW env t 32 reqAddr) =
    decide (evalBitsW env t 1 [.net (addr + 31)] = 1#1) := by
  simp only [mmio, bit_eq, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rfl

theorem mmio_top : mmio (evalBitsW env t 32 (bus 32 (top + 1))) =
    decide (evalBitsW env t 1 [.net (top + 32)] = 1#1) := by
  simp only [mmio, bit_eq, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rfl

end Bits

section

variable {env : NetEnv} (hv : rtl.valid env) (t : Nat)
include hv

theorem glue_valid : ∀ c ∈ glue.cells, cellValid env c := (PartOf.valid rtl_glue hv).2

theorem control_valid : ∀ c ∈ control.gates, cellValid env c :=
  fun c hc => glue_valid hv c (by simp [glue, hc])

theorem datapath_valid : ∀ c ∈ Datapath.cells, cellValid env c :=
  fun c hc => glue_valid hv c (by simp [glue, hc])

/-- The register to write later, for a fetched instruction. -/
theorem dst_eq : evalBitsW env t 5 (bus 5 7460) =
    rd (evalBitsW env t 32 (bus 32 (got + 32))) := by
  have h : ∀ c ∈ decodeGates, cellValid env c := fun c hc => glue_valid hv c (by simp [glue, hc])
  gates [decodeGates, constBits_eq] at h
  simp only [h.2 t, h.1 t, rd, field (i := got + 32) 0 6, field (i := got + 32) 7 5, ofBool_eq_one]
  grind

theorem run_gates : let net := fun w l => evalBitsW env t w l
    (net 1 [.net 7404] = ~~~net 1 [.net 7206]) ∧
    (net 1 [.net 7408] = 1#1 ↔ net 1 [.net isMem] = 1#1 ∧ net 1 [.net isStore] ≠ 1#1 ∧
      net 1 [.net (addr + 31)] ≠ 1#1) ∧
    (net 1 [.net 7411] = 1#1 ↔ (net 1 [.net isExec] = 1#1 ∨ net 1 [.net isMem] = 1#1) ∧
      net 1 [.net 7408] ≠ 1#1) ∧
    net 1 [.net 7412] = net 1 [.net isMem] &&& net 1 [.net 7404] ∧
    net 5 (bus 5 7440) = (if net 1 [.net 7404] = 1#1 then net 5 (bus 5 Datapath.rd) else 0#5) ∧
    net 32 (bus 32 7500) = if net 1 [.net isMem] = 1#1 then net 32 (bus 32 reqData) else
      net 32 (bus 32 value) := by
  have h : ∀ c ∈ runGates, cellValid env c := fun c hc => glue_valid hv c (by simp [glue, hc])
  gates [runGates, not1, and1, or1, constBits_eq] at h
  have not : ∀ x : BitVec 1, ~~~x = 1#1 ↔ x ≠ 1#1 := by decide
  have or : ∀ x y : BitVec 1, x ||| y = 1#1 ↔ x = 1#1 ∨ y = 1#1 := by decide
  exact ⟨h.1 t, by simp only [h, bit_and_eq_one, not]; grind, by simp only [h, bit_and_eq_one, not, or],
    by simp only [h], by simp only [h], by simp only [h]⟩

theorem commit_gates : let net := fun w l => evalBitsW env t w l
    (net 1 [.net 7401] = ~~~net 1 [.net top]) ∧
    (net 1 [.net 7402] = ~~~net 1 [.net (top + 69)]) ∧
    (net 1 [.net 7403] = ~~~net 1 [.net (top + 32)]) ∧
    net 32 (bus 32 answer) = (if net 1 [.net (top + 32)] = 1#1 then net 32 (bus 32 7800) else
      net 32 (bus 32 7700)) ∧
    net 5 (bus 5 7450) = (if net 1 [.net 7234] = 1#1 then 0#5 else net 5 (bus 5 (todo + 32))) ∧
    net 32 (bus 32 7600) = (if net 1 [.net top] = 1#1 then net 32 (bus 32 Datapath.loaded) else
      net 32 (bus 32 (top + 33))) ∧
    net 69 (bus 69 7900) = if net 1 [.net 7234] = 1#1 then net 69 (bus 69 (top + 1)) else
      net 69 askBits := by
  have h : ∀ c ∈ commitGates, cellValid env c := fun c hc => glue_valid hv c (by simp [glue, hc])
  gates [commitGates, not1, constBits_eq] at h
  exact ⟨h.1 t, h.2.1 t, h.2.2.1 t, h.2.2.2.1 t, h.2.2.2.2.1 t, h.2.2.2.2.2.1 t, h.2.2.2.2.2.2 t⟩

/-- What `d.deq` shows. -/
abbrev taken (env : NetEnv) (t : Nat) : Token := (fetched env t, (operandsAt env t).2)

omit hv in
theorem taken_eq : tokOf (evalBitsW env t 128 (bus 32 pc ++ (bus 32 insn ++ (bus 32 v1 ++
    bus 32 v2)))) = taken env t := tok_eq

/-- What the datapath answers for an instruction that runs. -/
theorem steps (right : evalBitsW env t 1 [.net 7404] = 1#1)
    (legal : evalBitsW env t 1 [.net isExec] = 1#1 ∨ evalBitsW env t 1 [.net isMem] = 1#1) :
    Steps (taken env t)
      (evalBitsW env t 32 (bus 32 pc), evalBitsW env t 32 (bus 32 Datapath.next))
      (todoOf (evalBitsW env t 80 newBits)) := by
  have d := datapath_valid hv
  obtain ⟨-, -, -, g₁, g₂, g₃⟩ := run_gates hv t
  dsimp only at g₁ g₂ g₃
  rw [new_eq, g₁, g₂, g₃]
  by_cases m : evalBitsW env t 1 [.net isMem] = 1#1
  · obtain ⟨-, dec, hd, ha⟩ := asks d m
    exact ⟨dec, hd, by simp [ha, Act.next, asks_next d m], by simp [ha, m, right, Act.Leaves]⟩
  · obtain ⟨r, v, ⟨-, dec, hd, ha⟩, hw⟩ := Datapath.execs d (legal.resolve_right m)
    exact ⟨dec, hd, by simp [ha, Act.next], by simp_all [Act.Leaves, Writes]⟩

/-- Two rules that both call `c` do not fire together. -/
theorem not_both {r q : Rule} (on : On env t (.net r.net)) {c : PortRef String}
    (h : r ∈ control.rules ∧ q ∈ control.rules ∧ q ≠ r ∧ c ∈ q.calls ∧ c ∈ r.calls) :
    ¬ On env t (.net q.net) := fun hq =>
  control.exclusive (control_valid hv) h.1 h.2.1 h.2.2.1 on hq h.2.2.2.1 h.2.2.2.2

/-- What the fired rules need. -/
theorem needs {r : Rule} (on : On env t (.net r.net)) {b : Bit}
    (h : r ∈ control.rules ∧ (control.needs r).any (decide <| · = b)) :
    evalBitsW env t 1 [b] = 1#1 :=
  (control.fires (control_valid hv) h.1).mp on b (by simpa using h.2)

/-- The calls of the first half of the rules: they take the oldest thing to do. -/
theorem picked_commit : ∀ r ∈ control.rules.take 5, On env t (.net r.net) →
    Step parts (pipeline mmio).toModule Holds places (pick (offers env t) r.calls) [] := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ := commit_gates hv t
  have load := loaded_eq (datapath_valid hv) t ⟨0#32, evalBitsW env t 5 (bus 5 (todo + 32)),
    evalBitsW env t 3 (bus 3 (todo + 37)), evalBitsW env t 2 (bus 2 (todo + 40))⟩ rfl rfl
  have not : ∀ x : BitVec 1, ~~~x = 1#1 ↔ x ≠ 1#1 := by decide
  dsimp only at c₁ c₂ c₃ c₄ c₅ c₆ c₇ load
  simp only [control, List.take, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  refine ⟨fun on => ?_, fun on => ?_, fun on => ?_, fun on => ?_, fun on => ?_⟩
  · -- finish
    have g₁ := needs hv t (r := control.rules[0]) on (b := .net 7300) (by decide)
    have g₂ := needs hv t (r := control.rules[0]) on (b := .net 7332) (by decide)
    have g₃ : ¬ evalBitsW env t 1 [.net 7234] = 1#1 := not_both hv t (r := control.rules[0])
      (q := control.rules[2]) (c := .inp (port "x" "wr")) on (by decide)
    refine finishes_step (t := todoOf (evalBitsW env t 80 topBits))
      (a := ((), evalBitsW env t 32 (bus 32 7800)))
      (w := (evalBitsW env t 5 (bus 5 7450), evalBitsW env t 32 (bus 32 7600))) ?_
    refine ⟨_, _, top_eq.trans (ite_eq_left g₁), ?_⟩
    rw [c₅, ite_eq_right g₃, c₆, ite_eq_left g₁, load, c₄, ite_eq_left g₂]
    rfl
  · -- loaded
    have g₁ := needs hv t (r := control.rules[1]) on (b := .net 7300) (by decide)
    have g₂ := needs hv t (r := control.rules[1]) on (b := .net 7402) (by decide)
    have g₃ := needs hv t (r := control.rules[1]) on (b := .net 7403) (by decide)
    have g₄ : ¬ evalBitsW env t 1 [.net 7234] = 1#1 := not_both hv t (r := control.rules[1])
      (q := control.rules[2]) (c := .inp (port "x" "wr")) on (by decide)
    rw [c₂, not] at g₂
    rw [c₃, not] at g₃
    refine answers_step (t := todoOf (evalBitsW env t 80 topBits))
      (a := evalBitsW env t 32 (bus 32 7700))
      (w := (evalBitsW env t 5 (bus 5 7450), evalBitsW env t 32 (bus 32 7600))) ?_
    rw [Loaded, top_eq, ite_eq_left g₁]
    refine ⟨?_, _, _, rfl, ?_⟩
    · rw [req_eq]
      simp only [Todo.loads, mmio_top]
      simp [g₃]
      exact g₂
    · rw [c₅, ite_eq_right g₄, c₆, ite_eq_left g₁, load, c₄, ite_eq_right g₃]
      rfl
  · -- store
    have g₁ := needs hv t (r := control.rules[2]) on (b := .net 7300) (by decide)
    have g₂ := needs hv t (r := control.rules[2]) on (b := .net 7369) (by decide)
    have g₃ := needs hv t (r := control.rules[2]) on (b := .net 7403) (by decide)
    rw [c₃, not] at g₃
    refine stores_step (t := todoOf (evalBitsW env t 80 topBits))
      (q := reqOf (evalBitsW env t 69 (bus 69 7900)))
      (w := (evalBitsW env t 5 (bus 5 7450), evalBitsW env t 32 (bus 32 7600))) ?_
    rw [Stores, top_eq, ite_eq_left g₁, c₅, ite_eq_left on, c₇, ite_eq_left on]
    refine ⟨?_, ⟨_, rfl⟩, rfl⟩
    rw [req_eq]
    simp only [Todo.stores, mmio_top]
    simp [g₃]
    exact g₂
  · -- retire
    have g₁ := needs hv t (r := control.rules[3]) on (b := .net 7401) (by decide)
    have g₂ : ¬ evalBitsW env t 1 [.net 7234] = 1#1 := not_both hv t (r := control.rules[3])
      (q := control.rules[2]) (c := .inp (port "x" "wr")) on (by decide)
    rw [c₁, not] at g₁
    refine retires_step (t := todoOf (evalBitsW env t 80 topBits))
      (w := (evalBitsW env t 5 (bus 5 7450), evalBitsW env t 32 (bus 32 7600))) ?_
    rw [Retires, top_eq, ite_eq_right g₁, c₅, ite_eq_right g₂, c₆, ite_eq_right g₁]
  · -- device
    have g₁ := needs hv t (r := control.rules[4]) on (b := .net 7300) (by decide)
    have g₂ := needs hv t (r := control.rules[4]) on (b := .net 7332) (by decide)
    refine devices_step (t := todoOf (evalBitsW env t 80 topBits))
      (q := reqOf (evalBitsW env t 69 (bus 69 (top + 1)))) ?_
    rw [Asks, top_eq, ite_eq_left g₁]
    refine ⟨?_, _, rfl⟩
    rw [req_eq, mmio_top]
    exact decide_eq_true g₂

/-- Which address the new thing to do loads early. -/
theorem new_loads : (todoOf (evalBitsW env t 80 newBits)).loads mmio =
    if evalBitsW env t 1 [.net 7408] = 1#1 ∧ evalBitsW env t 1 [.net 7404] = 1#1 then
      some (evalBitsW env t 32 reqAddr) else none := by
  obtain ⟨-, r₂, -, r₄, -, -⟩ := run_gates hv t
  dsimp only at r₂ r₄
  rw [new_eq, r₄]
  simp only [bit_and_eq_one, r₂]
  split <;> simp only [Todo.loads, mmio_ask] <;> grind

theorem picked_drop (on : On env t (.net 7240)) : Step parts (pipeline mmio).toModule Holds
    places (pick (offers env t) control.rules[5].calls) [] := by
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩ := run_gates hv t
  dsimp only at r₁ r₂ r₃ r₄ r₅ r₆
  have g := needs hv t (r := control.rules[5]) on (b := .net 7206) (by decide)
  have right : ¬ evalBitsW env t 1 [.net 7404] = 1#1 := by simp [r₁, g]
  have calls : pick (offers env t) control.rules[5].calls =
    [.out (port "d" "deq") ⟨_, tokOf (evalBitsW env t 128 (bus 32 pc ++ (bus 32 insn ++
        (bus 32 v1 ++ bus 32 v2))))⟩,
      .inp (port "p" "skip") ⟨_, evalBitsW env t 32 (bus 32 pc)⟩,
      .inp (port "e" "enq") ⟨_, todoOf (evalBitsW env t 80 newBits)⟩] := rfl
  rw [taken_eq] at calls
  refine calls ▸ drops_step (t := taken env t) ?_
  rw [new_eq, r₄, ite_eq_right (by simp [bit_and_eq_one, right]), r₅, ite_eq_right right]
  exact ⟨_, rfl⟩

theorem picked_exec (on : On env t (.net 7242)) : Step parts (pipeline mmio).toModule Holds
    places (pick (offers env t) control.rules[6].calls) [] := by
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩ := run_gates hv t
  dsimp only at r₁ r₂ r₃ r₄ r₅ r₆
  have g₁ := needs hv t (r := control.rules[6]) on (b := .net 7404) (by decide)
  have g₂ := r₃.mp (needs hv t (r := control.rules[6]) on (b := .net 7411) (by decide))
  have calls : pick (offers env t) control.rules[6].calls = runs (taken env t)
    (evalBitsW env t 32 (bus 32 pc), evalBitsW env t 32 (bus 32 Datapath.next))
    (todoOf (evalBitsW env t 80 newBits)) := by rw [← taken_eq]; rfl
  refine calls ▸ runs_step ⟨steps hv t g₁ g₂.1, ?_⟩
  simp [new_loads hv, g₂.2]

theorem picked_load (on : On env t (.net 7244)) : Step parts (pipeline mmio).toModule Holds
    places (pick (offers env t) control.rules[7].calls) [] := by
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩ := run_gates hv t
  dsimp only at r₁ r₂ r₃ r₄ r₅ r₆
  obtain ⟨-, -, -, -, -, -, c₇⟩ := commit_gates hv t
  dsimp only at c₇
  have g₁ := needs hv t (r := control.rules[7]) on (b := .net 7404) (by decide)
  have g₂ := needs hv t (r := control.rules[7]) on (b := .net 7408) (by decide)
  have g₃ : ¬ evalBitsW env t 1 [.net 7234] = 1#1 := not_both hv t (r := control.rules[7])
    (q := control.rules[2]) (c := .inp (port "db" "send")) on (by decide)
  have m := (r₂.mp g₂).1
  have calls : pick (offers env t) control.rules[7].calls = Pipeline.loads (taken env t)
    (evalBitsW env t 32 (bus 32 pc), evalBitsW env t 32 (bus 32 Datapath.next))
    (todoOf (evalBitsW env t 80 newBits)) (reqOf (evalBitsW env t 69 (bus 69 7900))) := by
    rw [← taken_eq]; rfl
  refine calls ▸ loads_step ⟨steps hv t g₁ (.inr m), ?_, ?_⟩
  · rw [new_eq, r₄, m, g₁, ite_eq_left (by decide), c₇, ite_eq_right g₃, ask_eq, r₆, ite_eq_left m]
    exact ⟨_, rfl⟩
  · simp [new_loads hv, g₁, g₂]

omit hv in
theorem decode_calls : pick (offers env t) control.rules[8].calls =
    decodes (evalBitsW env t 32 (bus 32 got), evalBitsW env t 32 (bus 32 (got + 32)))
      ((evalBitsW env t 5 (bus 5 (got + 47)), evalBitsW env t 5 (bus 5 (got + 52)),
        evalBitsW env t 5 (bus 5 7460)), evalBitsW env t 32 (bus 32 read1),
        evalBitsW env t 32 (bus 32 read2)) := by
  rw [decodes, ← fetched_eq, ← issued_eq]
  rfl

theorem picked_decode : Step parts (pipeline mmio).toModule Holds
    places (pick (offers env t) control.rules[8].calls) [] := by
  refine decode_calls t ▸ decodes_step ?_
  simp only [dst_eq hv, rs1, rs2, ← field (i := got + 32) 15 5, ← field (i := got + 32) 20 5]

theorem picked (r) (hr : r ∈ control.rules) (on : On env t (.net r.net)) :
    Step parts (pipeline mmio).toModule Holds places (pick (offers env t) r.calls) [] := by
  rw [← List.take_append_drop 5 control.rules, List.mem_append] at hr
  refine hr.elim (picked_commit hv t r · on) ?_
  simp only [control, List.drop, List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl | rfl)
  · exact picked_drop hv t on
  · exact picked_exec hv t on
  · exact picked_load hv t on
  · exact picked_decode hv t
  · exact fetches_step (a := evalBitsW env t 32 (bus 32 8000))

end

/-! ## The ports -/

/-- The call for an event on a port of the design. -/
theorem shown_calls {o o' : Offer} (h : (o.can = 1#1 ∧ o.ask = 1#1) ↔ (o'.can = 1#1 ∧ o'.ask = 1#1))
    (he : calls o.ev = [o'.ev]) : o.shown.flatMap calls = o'.shown := by
  simp only [Offer.shown, h]
  split <;> simp [he]

theorem shuffle {α : Type _} (a b c d e f : List α) : (a ++ (d ++ (b ++ (e ++ (c ++ f))))).Perm
    (a ++ (b ++ (c ++ (d ++ (e ++ f))))) := by
  classical
  simp only [List.perm_iff_count, List.count_append]
  omega

/-- The calls of the ports. -/
theorem ports_calls {env t} : (((offers env t).filter fun o =>
      control.rules.all fun r => decide (o.ev.ref ∉ r.calls)).flatMap Offer.shown).Perm
    ((pins.handshakes (pins.view rtl env t)).flatMap calls) := by
  rw [← Pinout.offers_shown, List.flatMap_assoc]
  change (Offer.shown _ ++ (Offer.shown _ ++ (Offer.shown _ ++ (Offer.shown _ ++ (Offer.shown _ ++
    (Offer.shown _ ++ [])))))).Perm
    ((Offer.shown _).flatMap calls ++ ((Offer.shown _).flatMap calls ++ ((Offer.shown _).flatMap calls ++
      ((Offer.shown _).flatMap calls ++ ((Offer.shown _).flatMap calls ++
        ((Offer.shown _).flatMap calls ++ []))))))
  refine (shuffle _ _ _ _ _ _).trans (.of_eq ?_)
  refine congrArg₂ _ (Eq.symm ?_) (congrArg₂ _ (Eq.symm ?_) (congrArg₂ _ (Eq.symm ?_)
    (congrArg₂ _ (Eq.symm ?_) (congrArg₂ _ (Eq.symm ?_) (congrArg₂ _ (Eq.symm ?_) rfl))))) <;>
    refine shown_calls .rfl ?_
  · rfl
  · exact congrArg (fun q => [Ev.out (port "db" "req") ⟨DMemReq, q⟩]) req_eq.symm
  · exact congrArg (fun q => [Ev.out (port "mm" "req") ⟨DMemReq, q⟩]) req_eq.symm
  all_goals rfl

/-- **One cycle**: the calls to the parts are those of the rules that fire and of the ports. -/
theorem cycle {env} (hv : rtl.valid env) (t : Nat) : ∃ F : List (List (Ev String)),
    (∀ c ∈ F, Step parts (pipeline mmio).toModule Holds places c []) ∧
      ((offers env t).flatMap Offer.shown).Perm
        (F.flatten ++ (pins.handshakes (pins.view rtl env t)).flatMap calls) := by
  refine ⟨_, ?_, (control.cycle control_ok (control_valid hv) nets).trans
    (.append_left _ ports_calls)⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  rintro _ ⟨r, ⟨hr, on⟩, rfl⟩
  exact picked hv t r hr on

/-! ## The result -/

/-- The matrix of the processor, computed. -/
abbrev matrix : CM String := partsCM.exposed places callsAt

/-- The netlist never does anything that the design cannot do. -/
theorem rtl_sound : Sound (pipeline mmio).toModule matrix rtl pins :=
  ⟨⟨rtl_ports, rtl_clocked, receptive_of_wellFormed rtl_wf⟩,
    inside.rules allowed order init_holds calls_at (fun _ _ => port_step) fun _ => cycle⟩

/-- **The netlist implements RV32I**: it follows the generalized specification. -/
theorem rtl_correct : circuit rtl pins ⊑_sync downliftRV (generalized mmio) :=
  (rtl_sound.spec (pipeline_refines (cm := .top))).refines_downlift pins_fit

end Graphiti.AtomicActions.Rv32.Pipeline

#print axioms Graphiti.AtomicActions.Rv32.Pipeline.rtl_sound
#print axioms Graphiti.AtomicActions.Rv32.Pipeline.rtl_correct
