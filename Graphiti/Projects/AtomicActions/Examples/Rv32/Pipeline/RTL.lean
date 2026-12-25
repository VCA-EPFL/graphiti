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
open Datapath (pc insn v1 v2 answer todo not1 and1)
open Execute (micro todo_eq bit_eq)

/-! ## A cycle -/

/-- What the bits in `d` stand for. -/
def tokOf (b : BitVec 140) : Token := (microOf b).token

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
      Loader.notes_ib (by decide) (by decide)) (by check_order))
    (Instance.inside fits_db rfl Loader.pins_fit fun _ => Loader.rtl_tracks Loader.reads_db
      Loader.notes_db (by decide) (by decide)) (by check_order))
    (Instance.inside fits_mm rfl Client.pins_fit fun _ => Client.rtl_tracks) (by check_order))
    (Instance.inside fits_d rfl Queue.pins_fit fun _ => Queue.rtl_tracks) (by check_order))
    (Instance.inside fits_e rfl Todos.pins_fit fun _ => Todos.rtl_tracks) (by check_order)

/-! ## The bits between the stages -/

section Bits

variable {env : NetEnv} {t : Nat}

theorem clean_we {q : DMemReq} : (clean q).we = q.we := by
  grind [clean]

theorem req_eq {k : Nat} : reqOf (evalBitsW env t 69 (bus 69 k)) =
    ⟨evalBitsW env t 32 (bus 32 k), evalBitsW env t 32 (bus 32 (k + 32)),
      evalBitsW env t 4 (bus 4 (k + 64)), evalBitsW env t 1 (bus 1 (k + 68)) = 1#1⟩ := by
  have h := fun i n (h : i + n ≤ 69) => bus_part (env := env) (t := t) (lo := k) i h
  simp only [reqOf, ← h 0 32 (by omega), ← h 32 32 (by omega), ← h 64 4 (by omega),
    ← h 68 1 (by omega), Nat.add_zero]

theorem send_eq : reqOf (evalBitsW env t 69 sendBits) =
    ⟨evalBitsW env t 32 (bus 32 7900), evalBitsW env t 32 (bus 32 (top + 33)),
      evalBitsW env t 4 (bus 4 7940), evalBitsW env t 1 [.net 7234] = 1#1⟩ := by
  simp only [reqOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rfl

/-- What `ib.recv` shows. -/
theorem fetched_eq : Loader.fetchedOf (evalBitsW env t 64 (bus 32 pc ++ bus 32 insn)) =
    (evalBitsW env t 32 (bus 32 pc), evalBitsW env t 32 (bus 32 insn)) := by
  simp only [Loader.fetchedOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rfl

/-- The oldest thing to do. -/
theorem top_eq : todoOf (evalBitsW env t 75 topBits) =
    if evalBitsW env t 1 [.net top] = 1#1 then
      .mem (reqOf (evalBitsW env t 69 (bus 69 (top + 1))))
        ⟨evalBitsW env t 3 (bus 3 (todo + 37)), evalBitsW env t 2 (bus 2 (todo + 40))⟩
    else .done :=
  todo_eq t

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

theorem decode_valid : ∀ c ∈ Decode.cells, cellValid env c :=
  fun c hc => glue_valid hv c (by simp [glue, hc])

theorem execute_valid : ∀ c ∈ Execute.cells, cellValid env c :=
  fun c hc => glue_valid hv c (by simp [glue, hc])

theorem loads_valid : ∀ c ∈ Datapath.loads, cellValid env c :=
  fun c hc => glue_valid hv c (by simp [glue, hc])

theorem stage_gates : let net := fun w l => evalBitsW env t w l
    (net 1 [.net 7405] = 1#1 ↔ (micro env t).mem = 1#1 ∧ (micro env t).st = 0#1) ∧
    (net 1 [.net 7404] = 1#1 ↔ ¬ net 1 [.net 7405] = 1#1) ∧
    (net 1 [.net 7407] = ~~~(micro env t).mem) ∧
    (net 1 [.net 7401] = ~~~net 1 [.net top]) ∧
    (net 1 [.net 7402] = ~~~net 1 [.net (top + 69)]) ∧
    (net 1 [.net 7403] = ~~~net 1 [.net (top + 32)]) ∧
    net 32 (bus 32 answer) = (if net 1 [.net (top + 32)] = 1#1 then net 32 (bus 32 7800) else
      net 32 (bus 32 7700)) ∧
    net 32 (bus 32 7900) = (if net 1 [.net 7234] = 1#1 then net 32 (bus 32 (top + 1)) else
      net 32 Execute.address) ∧
    net 4 (bus 4 7940) = if net 1 [.net 7234] = 1#1 then net 4 (bus 4 (top + 65)) else
      net 4 (bus 4 Execute.lane) := by
  have h : ∀ c ∈ stageGates, cellValid env c := fun c hc => glue_valid hv c (by simp [glue, hc])
  gates [stageGates, not1, and1] at h
  have not : ∀ x : BitVec 1, ~~~x = 1#1 ↔ ¬ x = 1#1 := by decide
  have mem : (micro env t).mem = evalBitsW env t 1 [.net Execute.isReq] := by rw [micro, micro_eq]; rfl
  have st : (micro env t).st = evalBitsW env t 1 [.net Execute.isSt] := by rw [micro, micro_eq]; rfl
  dsimp only
  rw [mem, st]
  obtain ⟨h₁, h₂, h₃, h₄, h⟩ := h
  refine ⟨by rw [h₂, h₁, bit_and_eq_one, bit_not_eq_one], by rw [h₃, not], h₄ t, h.1 t, h.2.1 t, h.2.2.1 t,
    h.2.2.2.1 t, h.2.2.2.2.1 t, h.2.2.2.2.2 t⟩

/-- What the gates answer for an instruction that runs: what `d` shows, the next address, the
value if it is known, and what is left to do. -/
theorem steps (on : evalBitsW env t 1 [.net 9139] = 1#1) :
    Steps (tokOf (evalBitsW env t 140 (bus 140 Execute.d)))
      ((uP.view PcUnit.pins env t).next, Board.opt (evalBitsW env t 1 [.net 7407])
        (evalBitsW env t 32 (bus 32 Execute.value)))
      (todoOf (evalBitsW env t 75 Execute.newBits)) := by
  have h := Execute.steps (execute_valid hv) t on
  obtain ⟨r₁, r₂, -⟩ := Execute.results_eq (execute_valid hv) t
  have k := (stage_gates hv t).2.2.1
  dsimp only at r₁ r₂ k
  rw [k, r₂, show (uP.view PcUnit.pins env t).next = _ from r₁]
  exact h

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

/-- The request of a store is the one at the top of `e`. -/
theorem store_eq (on : evalBitsW env t 1 [.net 7234] = 1#1)
    (we : evalBitsW env t 1 [.net (top + 69)] = 1#1) :
    reqOf (evalBitsW env t 69 sendBits) = reqOf (evalBitsW env t 69 (bus 69 (top + 1))) := by
  obtain ⟨-, -, -, -, -, -, -, c₅, c₆⟩ := stage_gates hv t
  have last : bus 1 (top + 1 + 68) = [.net (top + 69)] := rfl
  dsimp only at c₅ c₆
  rw [send_eq, req_eq, c₅, c₆, ite_eq_left on, ite_eq_left on, last]
  simp only [on, we, Nat.add_assoc, Nat.reduceAdd]

theorem picked_store (on : On env t (.net 7234)) : Step parts (pipeline mmio).toModule Holds
    places (pick (offers env t) control.rules[2].calls) [] := by
  obtain ⟨-, -, -, -, -, c₃, -⟩ := stage_gates hv t
  have not : ∀ x : BitVec 1, ~~~x = 1#1 ↔ x ≠ 1#1 := by decide
  have g₁ := needs hv t (r := control.rules[2]) on (b := .net 7300) (by decide)
  have g₂ := needs hv t (r := control.rules[2]) on (b := .net 7369) (by decide)
  have g₃ := needs hv t (r := control.rules[2]) on (b := .net 7403) (by decide)
  dsimp only at c₃
  rw [c₃, not] at g₃
  refine stores_step (t := todoOf (evalBitsW env t 75 topBits))
    (q := reqOf (evalBitsW env t 69 sendBits)) (w := evalBitsW env t 32 (bus 32 Datapath.loaded)) ?_
  rw [Stores, top_eq, ite_eq_left g₁, store_eq hv t on g₂]
  refine ⟨?_, _, rfl⟩
  rw [req_eq]
  simp only [Todo.stores, mmio_top]
  simp [g₃]
  exact g₂

/-- The calls of the first half of the rules: they take the oldest thing to do. -/
theorem picked_commit : ∀ r ∈ control.rules.take 5, On env t (.net r.net) →
    Step parts (pipeline mmio).toModule Holds places (pick (offers env t) r.calls) [] := by
  obtain ⟨-, -, -, c₁, c₂, c₃, c₄, -⟩ := stage_gates hv t
  have load := Datapath.loaded_eq (loads_valid hv) t ⟨0#32, 0#5, evalBitsW env t 3 (bus 3 (todo + 37)),
    evalBitsW env t 2 (bus 2 (todo + 40))⟩ rfl rfl
  have not : ∀ x : BitVec 1, ~~~x = 1#1 ↔ x ≠ 1#1 := by decide
  dsimp only at c₁ c₂ c₃ c₄ load
  simp only [control, List.take, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  refine ⟨fun on => ?_, fun on => ?_, fun on => ?_, fun on => ?_, fun on => ?_⟩
  · -- finish
    have g₁ := needs hv t (r := control.rules[0]) on (b := .net 7300) (by decide)
    have g₂ := needs hv t (r := control.rules[0]) on (b := .net 7332) (by decide)
    refine finishes_step (t := todoOf (evalBitsW env t 75 topBits))
      (a := ((), evalBitsW env t 32 (bus 32 7800))) (w := evalBitsW env t 32 (bus 32 Datapath.loaded)) ?_
    refine ⟨_, _, top_eq.trans (ite_eq_left g₁), ?_⟩
    rw [load, c₄, ite_eq_left g₂]
    rfl
  · -- loaded
    have g₁ := needs hv t (r := control.rules[1]) on (b := .net 7300) (by decide)
    have g₂ := needs hv t (r := control.rules[1]) on (b := .net 7402) (by decide)
    have g₃ := needs hv t (r := control.rules[1]) on (b := .net 7403) (by decide)
    rw [c₂, not] at g₂
    rw [c₃, not] at g₃
    refine answers_step (t := todoOf (evalBitsW env t 75 topBits))
      (a := evalBitsW env t 32 (bus 32 7700)) (w := evalBitsW env t 32 (bus 32 Datapath.loaded)) ?_
    rw [Loaded, top_eq, ite_eq_left g₁]
    refine ⟨?_, _, _, rfl, ?_⟩
    · rw [req_eq]
      simp only [Todo.loads, early, mmio_top]
      simp [g₃]
      exact g₂
    · rw [load, c₄, ite_eq_right g₃]
      rfl
  · exact picked_store hv t on
  · -- retire
    have g₁ := needs hv t (r := control.rules[3]) on (b := .net 7401) (by decide)
    rw [c₁, not] at g₁
    refine retires_step (t := todoOf (evalBitsW env t 75 topBits))
      (w := evalBitsW env t 32 (bus 32 Datapath.loaded)) ?_
    rw [Retires, top_eq, ite_eq_right g₁]
  · -- device
    have g₁ := needs hv t (r := control.rules[4]) on (b := .net 7300) (by decide)
    have g₂ := needs hv t (r := control.rules[4]) on (b := .net 7332) (by decide)
    refine devices_step (t := todoOf (evalBitsW env t 75 topBits))
      (q := reqOf (evalBitsW env t 69 (bus 69 (top + 1)))) ?_
    rw [Asks, top_eq, ite_eq_left g₁]
    refine ⟨?_, _, rfl⟩
    rw [req_eq, mmio_top]
    exact decide_eq_true g₂

theorem picked_exec (on : On env t (.net 7242)) : Step parts (pipeline mmio).toModule Holds
    places (pick (offers env t) control.rules[6].calls) [] := by
  have g₁ := needs hv t (r := control.rules[6]) on (b := .net 9139) (by decide)
  have g₂ := needs hv t (r := control.rules[6]) on (b := .net 7404) (by decide)
  obtain ⟨k₁, k₂, -⟩ := stage_gates hv t
  dsimp only at k₁ k₂
  rw [k₂, k₁] at g₂
  refine runs_step ⟨steps hv t g₁, ?_⟩
  rintro q ⟨hq, q', r, ha, hc⟩
  replace ha := (Execute.new_eq (execute_valid hv) t).symm.trans ha
  have hw := congrArg DMemReq.we hc
  rw [clean_we, clean_we, hq] at hw
  split at ha <;> cases ha
  rcases bit_cases (micro env t).st with e | e <;> simp_all [Micro.request]

/-- The request of a load.  Its data may be anything. -/
theorem load_eq (st : (micro env t).st = 0#1) (off : ¬ evalBitsW env t 1 [.net 7234] = 1#1) :
    (reqOf (evalBitsW env t 69 sendBits)).we = false ∧
      clean (reqOf (evalBitsW env t 69 sendBits)) = clean (micro env t).request := by
  obtain ⟨-, -, -, -, -, -, -, c₅, c₆⟩ := stage_gates hv t
  obtain ⟨q, -⟩ := Execute.request_eq (execute_valid hv) t
  have w : (micro env t).request.we = false := by simp [Micro.request, st]
  dsimp only at c₅ c₆ q
  rw [← q] at w ⊢
  dsimp only at w
  rw [send_eq, c₅, c₆, ite_eq_right off, ite_eq_right off]
  simp [clean, off, w]

theorem picked_load (on : On env t (.net 7244)) : Step parts (pipeline mmio).toModule Holds
    places (pick (offers env t) control.rules[7].calls) [] := by
  have g₁ := needs hv t (r := control.rules[7]) on (b := .net 9139) (by decide)
  have g₂ := needs hv t (r := control.rules[7]) on (b := .net 7405) (by decide)
  have g₃ : ¬ evalBitsW env t 1 [.net 7234] = 1#1 := not_both hv t (r := control.rules[7])
    (q := control.rules[2]) (c := .inp (port "db" "send")) on (by decide)
  obtain ⟨mem, st⟩ := (stage_gates hv t).1.mp g₂
  obtain ⟨we, same⟩ := load_eq hv t st g₃
  exact loads_step (q := reqOf (evalBitsW env t 69 sendBits)) ⟨steps hv t g₁, we, _, _,
    (Execute.new_eq (execute_valid hv) t).trans (ite_eq_left mem), same⟩

omit hv in
/-- What `decode` calls, with the instruction as a pair. -/
theorem decode_calls : pick (offers env t) control.rules[8].calls =
    decodes (evalBitsW env t 32 (bus 32 pc), evalBitsW env t 32 (bus 32 insn))
      (uX.view Board.pins env t).issue (tokOf (evalBitsW env t 140 Decode.bits)) :=
  congrArg (fun f => [Ev.out (port "ib" "recv") ⟨Fetched, f⟩, .out (port "x" "rd") ⟨_, _⟩,
    .inp (port "p" "come") ⟨_, _⟩, .inp (port "d" "enq") ⟨_, _⟩]) fetched_eq

theorem picked_decode : Step parts (pipeline mmio).toModule Holds
    places (pick (offers env t) control.rules[8].calls) [] := by
  rw [decode_calls t]
  exact decodes_step ⟨Decode.enough (decode_valid hv) t,
    congrArg (Prod.mk _) (Decode.decode_eq (decode_valid hv) t)⟩

theorem picked (r) (hr : r ∈ control.rules) (on : On env t (.net r.net)) :
    Step parts (pipeline mmio).toModule Holds places (pick (offers env t) r.calls) [] := by
  rw [← List.take_append_drop 5 control.rules, List.mem_append] at hr
  refine hr.elim (picked_commit hv t r · on) ?_
  simp only [control, List.drop, List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl | rfl)
  · exact drops_step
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
