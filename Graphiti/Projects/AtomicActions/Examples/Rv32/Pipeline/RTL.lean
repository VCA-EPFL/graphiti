/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Control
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
open Datapath (pc insn todo)
open Commit (top topBits dev isSt kept)
open Execute (micro)

/-! ## A cycle -/

/-- What the parts offer in a cycle, and what they are asked for. -/
def offers (env : NetEnv) (t : Nat) : List Offer :=
  (((((Board.pins.offers (uX.view Board.pins env t) ++
    PcUnit.pins.offers (uP.view PcUnit.pins env t)) ++ ibPins.offers (uIb.view ibPins env t)) ++
    dbPins.offers (uDb.view dbPins env t)) ++ mmPins.offers (uMm.view mmPins env t)) ++
    dPins.offers (uD.view dPins env t)) ++ Todos.pins.offers (uE.view Todos.pins env t)

/-- The nets in `control` are the right ones. -/
theorem nets {env} (hv : rtl.valid env) (t : Nat) : control.Nets env t (offers env t) := by
  have one : evalBitsW env t 1 [.one] = 1#1 := one_bit
  have ask : evalBitsW env t 1 [.net 7215] = evalBitsW env t 1 [.net 7222] ||| evalBitsW env t 1 [.net 7240] := by
    have := control_valid hv (Gate.any [7222, 7240] 7215) (by simp [controlGates])
    gates! [] at this
    exact this t
  simp only [Schedule.Nets, control, List.map, one, ask]
  rfl

/-- Each part follows its spec, so together they follow `parts`. -/
theorem inside : Inside rtl parts partsCM ((((((Board.pins.refs ++ PcUnit.pins.refs) ++
    ibPins.refs) ++ dbPins.refs) ++ mmPins.refs) ++ dPins.refs) ++ Todos.pins.refs)
    fun env t => (offers env t).flatMap Offer.shown := by
  simp only [offers, List.flatMap_append, Pinout.offers_shown]
  exact .and (.and (.and (.and (.and (.and
    (Instance.inside_of fits_x rfl Board.pins_fit fun _ hv => Board.rtl_tracks (Instance.valid fits_x hv) (x_asked hv))
    (Instance.inside fits_p rfl PcUnit.pins_fit fun _ => PcUnit.rtl_tracks) (by check_order))
    (Instance.inside fits_ib rfl Loader.pins_fit fun _ => Loader.rtl_tracks Loader.reads_ib
      Loader.notes_ib (by decide)) (by check_order))
    (Instance.inside fits_db rfl Loader.pins_fit fun _ => Loader.rtl_tracks Loader.reads_db
      Loader.notes_db (by decide)) (by check_order))
    (Instance.inside fits_mm rfl Client.pins_fit fun _ => Client.rtl_tracks) (by check_order))
    (Instance.inside fits_d rfl Stage.pins_fit fun _ => Stage.rtl_tracks) (by check_order))
    (Instance.inside fits_e rfl Todos.pins_fit fun _ => Todos.rtl_tracks) (by check_order)

/-! ## The bits between the stages -/

section Bits

variable {env : NetEnv} {t : Nat}

theorem req_eq {k : Nat} : reqOf (evalBitsW env t 69 (bus 69 k)) =
    ⟨evalBitsW env t 32 (bus 32 k), evalBitsW env t 32 (bus 32 (k + 32)),
      evalBitsW env t 4 (bus 4 (k + 64)), evalBitsW env t 1 (bus 1 (k + 68)) = 1#1⟩ := by
  have h := fun i n (h : i + n ≤ 69) => bus_part (env := env) (t := t) (lo := k) i h
  simp only [reqOf, ← h 0 32 (by omega), ← h 32 32 (by omega), ← h 64 4 (by omega),
    ← h 68 1 (by omega), Nat.add_zero]

/-- The request with the address `a` ++ `00`. -/
theorem sent_eq {a d l : Nat} {w : Bit} :
    reqOf (evalBitsW env t 69 (constBits 2 0 ++ (bus 30 a ++ (bus 32 d ++ (bus 4 l ++ [w]))))) =
    ⟨evalBitsW env t 30 (bus 30 a) ++ 0#2, evalBitsW env t 32 (bus 32 d), evalBitsW env t 4 (bus 4 l),
      evalBitsW env t 1 [w] = 1#1⟩ := by
  simp only [reqOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rw [← Datapath.zeros]
  rfl

/-- What `ib.recv` shows. -/
theorem fetched_eq {a b : Bit} : Loader.fetchedOf (evalBitsW env t 66 (bus 32 pc ++ ([a, b] ++ bus 32 insn))) =
    (evalBitsW env t 32 (bus 32 pc), evalBitsW env t 32 (bus 32 insn)) := by
  simp only [Loader.fetchedOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rfl

theorem addr_eq {k : Nat} {a b : Bit} : Loader.addrOf (evalBitsW env t 34 (bus 32 k ++ [a, b])) =
    evalBitsW env t 32 (bus 32 k) := by
  simp only [Loader.addrOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rfl

theorem mmio_eq {k : Nat} : mmio (evalBitsW env t 30 (bus 30 k) ++ 0#2) =
    decide (evalBitsW env t 1 [.net (k + 29)] = 1#1) := by
  rw [bus_bit (w := 30) 29 (by omega)]
  simp only [mmio, ofBool_eq_one, BitVec.getLsbD_append]
  simp

theorem low_bit {x : BitVec 31} {a b l : BitVec 1} : x ++ (if l = 1#1 then b else a) =
    if l = 1#1 then (x ++ a).extractLsb' 1 31 ++ b else x ++ a := by
  have : (x ++ a).extractLsb' 1 31 = x := by
    apply BitVec.eq_of_getLsbD_eq
    grind
  rw [this]
  split <;> rfl

end Bits

section

variable {env : NetEnv} (hv : rtl.valid env) (t : Nat)
include hv

/-- The word that is computed now, for the instruction that is decoded now. -/
theorem filling_eq : evalBitsW env t 32 (bus 32 Decode.filling) = (micro env t).choice.word := by
  have h : ∀ c ∈ filling, cellValid env c := fun c hc => glue_valid hv c (by simp only [glue, List.mem_append, hc, true_or, or_true])
  rw [← Execute.choice_eq (execute_valid hv) t, Board.Choice.word]
  gates! [filling] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  have low := append_eq (env := env) (t := t) (m := 31) (n := 1) (l := [.net 7440]) (l' := bus 31 (Decode.filling + 1)) rfl
  have whole : evalBitsW env t 32 (bus 32 Decode.filling) = _ :=
    append_eq (m := 31) (n := 1) (l := [.net Decode.filling]) (l' := bus 31 (Decode.filling + 1)) rfl
  dsimp only
  rw [whole, h₃, ← h₁, ← h₂, low, low_bit]

/-- **What the gates answer for an instruction that runs.** -/
theorem steps (on : evalBitsW env t 1 [.net 7222] = 1#1) :
    Steps (tokOf (evalBitsW env t 284 (bus 284 Execute.d))) ((uP.view PcUnit.pins env t).next,
      ⟨(uX.view Board.pins env t).late = 0#1, (uX.view Board.pins env t).choice.word⟩)
      (todoOf (evalBitsW env t 44 Execute.bits)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, run, -⟩ := control_eq hv t
  have go := run.mp on
  have x := execute_valid hv
  have next : (uP.view PcUnit.pins env t).next = (micro env t).next := Execute.next_eq x t
  have choice : (uX.view Board.pins env t).choice = (micro env t).choice := Execute.choice_eq x t
  have late : (uX.view Board.pins env t).late = (micro env t).late := by rw [Execute.micro_eq]; rfl
  rw [next, choice, late]
  exact Execute.steps x t go.2.1 (d_kept hv t go.1)

/-- The address and the bytes that go to the memory. -/
theorem sends_eq : evalBitsW env t 30 (bus 30 7602) = (if evalBitsW env t 1 [.net 7234] = 1#1 then
      evalBitsW env t 30 (bus 30 (top + 1)) else evalBitsW env t 30 (bus 30 (Execute.result + 2))) ∧
    evalBitsW env t 4 (bus 4 7640) = if evalBitsW env t 1 [.net 7234] = 1#1 then
      evalBitsW env t 4 (bus 4 Commit.lane) else evalBitsW env t 4 (bus 4 Commit.loadLane) := by
  have h : ∀ c ∈ sends, cellValid env c := fun c hc => glue_valid hv c (by simp only [glue, List.mem_append, hc, true_or, or_true])
  gates! [sends] at h
  exact ⟨h.1 t, h.2 t⟩

/-- What the oldest thing to do is. -/
theorem oldest_mem (some : evalBitsW env t 1 [.net 7217] = 1#1) (mem : ¬ evalBitsW env t 1 [.net 7350] = 1#1) :
    todoOf (evalBitsW env t 44 topBits) = memOf (evalBitsW env t 30 (bus 30 (top + 1)))
      (evalBitsW env t 3 (bus 3 (todo + 37))) (evalBitsW env t 2 (bus 2 (todo + 40))) (evalBitsW env t 1 [.net isSt]) := by
  have kind := top_kind hv t some
  rw [Commit.top_eq]
  change (evalBitsW env t 1 [.net 7350] = 1#1 ↔ ¬ evalBitsW env t 1 [.net 7393] = 1#1 ∧
    ¬ evalBitsW env t 1 [.net isSt] = 1#1) ∧ ¬ (evalBitsW env t 1 [.net 7393] = 1#1 ∧ evalBitsW env t 1 [.net isSt] = 1#1) at kind
  change (if evalBitsW env t 1 [.net 7393] = 1#1 then _ else _) = _
  rcases bit_cases (evalBitsW env t 1 [.net 7393]) with e | e <;>
    rcases bit_cases (evalBitsW env t 1 [.net isSt]) with e' | e' <;> simp_all

/-- What a rule that takes the oldest thing to do with it writes: `writing`. -/
theorem picked_commit : ∀ r ∈ control.rules.take 5, On env t (.net r.net) →
    Step parts (pipeline mmio).toModule Holds places (Lowering.pick (offers env t) r.calls) [] := by
  have c := commit_valid hv
  obtain ⟨no, inner, -, -, retire, store, loaded, finish, device, -⟩ := control_eq hv t
  have w := Commit.writing_eq c t
  have mem := oldest_mem hv t
  have kind := top_kind hv t
  dsimp only at no inner retire store loaded finish device kind
  have isDev : mmio (evalBitsW env t 30 (bus 30 (top + 1)) ++ 0#2) = decide (evalBitsW env t 1 [.net 7380] = 1#1) := mmio_eq
  simp only [control, List.take, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  refine ⟨fun on => ?_, fun on => ?_, fun on => ?_, fun on => ?_, fun on => ?_⟩
  · -- finish
    obtain ⟨some, req, d, -⟩ := finish.mp on
    refine finishes_step (t := todoOf (evalBitsW env t 44 topBits))
      (a := ((), evalBitsW env t 32 (bus 32 Commit.fromDevice))) (w := evalBitsW env t 32 (bus 32 Decode.writing)) ?_
    refine ⟨_, _, mem some (no.mp req), ?_⟩
    rw [w, ite_eq_right (show ¬ evalBitsW env t 1 [.net top] = 1#1 from no.mp req),
      ite_eq_left (show evalBitsW env t 1 [.net dev] = 1#1 from d)]
  · -- loaded
    obtain ⟨some, ld, d, -⟩ := loaded.mp on
    have req : ¬ evalBitsW env t 1 [.net 7350] = 1#1 := fun h => ((kind some).1.mp h).1 ld
    have st : ¬ evalBitsW env t 1 [.net isSt] = 1#1 := fun h => (kind some).2 ⟨ld, h⟩
    refine answers_step (t := todoOf (evalBitsW env t 44 topBits))
      (a := evalBitsW env t 32 (bus 32 Commit.fromMemory)) (w := evalBitsW env t 32 (bus 32 Decode.writing)) ?_
    rw [Loaded, mem some req]
    refine ⟨?_, _, _, rfl, ?_⟩
    · simp [memOf, Todo.loads, early, isDev, inner.mp d, st]
    · rw [w, ite_eq_right (show ¬ evalBitsW env t 1 [.net top] = 1#1 from req),
        ite_eq_right (show ¬ evalBitsW env t 1 [.net dev] = 1#1 from inner.mp d)]
  · -- store
    obtain ⟨some, st, d, -⟩ := store.mp on
    have req : ¬ evalBitsW env t 1 [.net 7350] = 1#1 := fun h => ((kind some).1.mp h).2 st
    refine stores_step (t := todoOf (evalBitsW env t 44 topBits)) (b := evalBitsW env t 32 (bus 32 kept))
      (q := reqOf (evalBitsW env t 69 sendBits)) (w := evalBitsW env t 32 (bus 32 Decode.writing)) ?_
    rw [Stores, mem some req]
    replace st : evalBitsW env t 1 [.net isSt] = 1#1 := st
    refine ⟨?_, _, _, rfl, ?_⟩
    · simp [memOf, Todo.stores, isDev, inner.mp d, st]
    · obtain ⟨a, l⟩ := sends_eq hv t
      rw [sendBits, sent_eq, a, l, ite_eq_left on, ite_eq_left on, Commit.data_eq c, Commit.lane_eq c]
      simp [Dest.send, on, st]
  · -- retire
    obtain ⟨some, none⟩ := retire.mp on
    obtain ⟨ld, st⟩ := (kind some).1.mp none
    refine retires_step (t := todoOf (evalBitsW env t 44 topBits)) (b := evalBitsW env t 32 (bus 32 kept))
      (w := evalBitsW env t 32 (bus 32 Decode.writing)) ?_
    rw [Retires, Commit.top_eq]
    dsimp only
    rw [ite_eq_right (show ¬ evalBitsW env t 1 [.net (top + 43)] = 1#1 from ld),
      ite_eq_right (show ¬ evalBitsW env t 1 [.net isSt] = 1#1 from st)]
    exact ⟨_, rfl, w.trans (ite_eq_left none)⟩
  · -- device
    obtain ⟨some, req, d, -⟩ := device.mp on
    refine devices_step (t := todoOf (evalBitsW env t 44 topBits)) (b := evalBitsW env t 32 (bus 32 kept))
      (q := reqOf (evalBitsW env t 69 askBits)) ?_
    refine ⟨_, _, mem some (no.mp req), ?_, ?_⟩
    · exact isDev.trans (decide_eq_true d)
    · rw [askBits, sent_eq, Commit.data_eq c, Commit.lane_eq c]
      rfl

theorem picked_exec (on : On env t (.net 7242)) : Step parts (pipeline mmio).toModule Holds
    places (Lowering.pick (offers env t) control.rules[6].calls) [] := by
  obtain ⟨-, -, notLd, -, -, -, -, -, -, -, -, -, exec, -⟩ := control_eq hv t
  obtain ⟨run, ld⟩ := exec.mp on
  refine runs_step ⟨steps hv t run, ?_⟩
  rintro q ⟨hq, q', r, ha, hc⟩
  replace ha := (Execute.todo_eq (execute_valid hv) t).symm.trans ha
  have ld : (micro env t).ld ≠ 1#1 := by rw [Execute.micro_eq]; exact notLd.mp ld
  rw [Micro.todo] at ha
  rw [ite_eq_right ld] at ha
  have hw := congrArg DMemReq.we hc
  split at ha <;> cases ha
  simp [clean, hq] at hw

theorem picked_load (on : On env t (.net 7244)) : Step parts (pipeline mmio).toModule Holds
    places (Lowering.pick (offers env t) control.rules[7].calls) [] := by
  obtain ⟨-, -, -, -, -, store, -, -, -, -, -, -, -, load, -⟩ := control_eq hv t
  obtain ⟨run, ld⟩ := load.mp on
  have st : ¬ evalBitsW env t 1 [.net 7234] = 1#1 := fun h => no_store hv t on (store.mp h).1 (store.mp h).2.1
  replace ld : (micro env t).ld = 1#1 := by rw [Execute.micro_eq]; exact ld
  obtain ⟨a, l⟩ := sends_eq hv t
  obtain ⟨-, res, -⟩ := Execute.sums_eq (execute_valid hv) t
  have high : evalBitsW env t 30 (bus 30 (Execute.result + 2)) = _ := bus_part (w := 32) 2 (by omega)
  have low : evalBitsW env t 2 (bus 2 Execute.result) = _ := bus_part (w := 32) (lo := Execute.result) 0 (by omega)
  refine loads_step (q := reqOf (evalBitsW env t 69 sendBits)) ⟨steps hv t run, ?_⟩
  change Todo.IsLoad (todoOf (evalBitsW env t 44 Execute.bits)) _
  rw [sendBits, sent_eq, a, l, ite_eq_right st, ite_eq_right st, Commit.loadLane_eq (commit_valid hv), high, low, res,
    Execute.todo_eq (execute_valid hv), Micro.todo]
  rw [ite_eq_left ld]
  refine ⟨by simp [st], _, _, rfl, ?_⟩
  rw [show (micro env t).f3 = evalBitsW env t 3 (bus 3 (Execute.d + 256)) by rw [Execute.micro_eq]]
  simp [clean, st]

omit hv in
/-- `ib` shows an instruction with its address. -/
theorem recv_eq : Loader.fetchedOf (uIb.view ibPins env t).recvData =
    (evalBitsW env t 32 (bus 32 pc), evalBitsW env t 32 (bus 32 insn)) := fetched_eq

theorem picked_decode : Step parts (pipeline mmio).toModule Holds
    places (Lowering.pick (offers env t) control.rules[8].calls) [] := by
  change Step _ _ _ _ [.out (port "ib" "recv") ⟨_, Loader.fetchedOf (uIb.view ibPins env t).recvData⟩,
    .out (port "x" "rd") ⟨_, (uX.view Board.pins env t).issue⟩,
    .inp (port "p" "come") ⟨_, evalBitsW env t 32 (bus 32 pc)⟩,
    .inp (port "d" "enq") ⟨_, tokOf (evalBitsW env t 284 Decode.bits)⟩] []
  rw [recv_eq]
  refine decodes_step ⟨Decode.enough (decode_valid hv) t, congrArg (Prod.mk _) ?_⟩
  have d := Decode.decode_eq (decode_valid hv) t
  have choice : (uX.view Board.pins env t).choice = (micro env t).choice := Execute.choice_eq (execute_valid hv) t
  simp only [Decode.operand₁, Decode.operand₂, filling_eq hv, ← choice] at d
  exact d

omit hv in
theorem picked_lose : Step parts (pipeline mmio).toModule Holds
    places (Lowering.pick (offers env t) control.rules[9].calls) [] := by
  change Step _ _ _ _ [.out (port "ib" "recv") ⟨_, Loader.fetchedOf (uIb.view ibPins env t).recvData⟩,
    .inp (port "p" "lose") ⟨_, (evalBitsW env t 32 (bus 32 pc), evalBitsW env t 32 (bus 32 insn))⟩] []
  rw [recv_eq]
  exact loses_step (f := (evalBitsW env t 32 (bus 32 pc), evalBitsW env t 32 (bus 32 insn)))

omit hv in
/-- `ib` takes the guess with its tags. -/
theorem send_eq : Loader.addrOf (uIb.view ibPins env t).sendData = evalBitsW env t 32 (bus 32 7560) := addr_eq

omit hv in
theorem picked_fetch : Step parts (pipeline mmio).toModule Holds
    places (Lowering.pick (offers env t) control.rules[10].calls) [] := by
  change Step _ _ _ _ [.out (port "p" "guess") ⟨_, evalBitsW env t 32 (bus 32 7560)⟩,
    .inp (port "ib" "send") ⟨_, Loader.addrOf (uIb.view ibPins env t).sendData⟩] []
  rw [send_eq]
  exact fetches_step (a := evalBitsW env t 32 (bus 32 7560))

theorem picked (r) (hr : r ∈ control.rules) (on : On env t (.net r.net)) :
    Step parts (pipeline mmio).toModule Holds places (Lowering.pick (offers env t) r.calls) [] := by
  rw [← List.take_append_drop 5 control.rules, List.mem_append] at hr
  refine hr.elim (picked_commit hv t r · on) ?_
  simp only [control, List.drop, List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact drops_step
  · exact picked_exec hv t on
  · exact picked_load hv t on
  · exact picked_decode hv t
  · exact picked_lose t
  · exact picked_fetch t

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
  · exact congrArg (fun a => [Ev.out (port "ib" "req") ⟨Word, a⟩]) addr_eq.symm
  · exact congrArg (fun q => [Ev.out (port "db" "req") ⟨DMemReq, q⟩]) req_eq.symm
  · exact congrArg (fun q => [Ev.out (port "mm" "req") ⟨DMemReq, q⟩]) req_eq.symm
  all_goals rfl

/-- **One cycle**: the calls to the parts are those of the rules that fire and of the ports. -/
theorem cycle {env} (hv : rtl.valid env) (t : Nat) : ∃ F : List (List (Ev String)),
    (∀ c ∈ F, Step parts (pipeline mmio).toModule Holds places c []) ∧
      ((offers env t).flatMap Offer.shown).Perm
        (F.flatten ++ (pins.handshakes (pins.view rtl env t)).flatMap calls) := by
  refine ⟨_, ?_, ((fired hv t).cycle control_ok (nets hv t)).trans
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
