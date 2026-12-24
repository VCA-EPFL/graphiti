/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Core
import Graphiti.Projects.AtomicActions.Examples.Rv32.Decoder
import Graphiti.Projects.AtomicActions.Lowering.Schedule

/-!
# The rules of the RV32I processor, as calls to its parts

No circuit here.  For each rule, the calls to the four parts do what the rule does in the
design (`fetches_step` to `finishes_step`), and the same for the four ports (`port_step`).
`order`: the circuits of the parts leave one order for the rules of a cycle.
-/

namespace Graphiti.AtomicActions.Rv32

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering

/-! ## Values as bits -/

def reqOf (b : BitVec 69) : DMemReq :=
  ⟨b.extractLsb' 0 32, b.extractLsb' 32 32, b.extractLsb' 64 4, b.extractLsb' 68 1 = 1#1⟩

def pendOf (b : BitVec 42) : Pend :=
  ⟨b.extractLsb' 0 32, b.extractLsb' 32 5, b.extractLsb' 37 3, b.extractLsb' 40 2⟩

/-! ## The wires of the processor -/

structure Wires where
  (ireqValid : BitVec 1) (ireqReady : BitVec 1) (ireqAddr : Word)
  (irespValid : BitVec 1) (irespReady : BitVec 1) (irespData : Word)
  (dreqValid : BitVec 1) (dreqReady : BitVec 1) (dreqAddr : Word) (dreqData : Word)
  (dreqSel : BitVec 4) (dreqWe : BitVec 1)
  (drespValid : BitVec 1) (drespReady : BitVec 1) (drespData : Word)

def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("ibus_req_valid", .output, 1), ("ibus_req_ready", .input, 1),
    ("ibus_req_addr", .output, 32), ("ibus_resp_valid", .input, 1), ("ibus_resp_ready", .output, 1),
    ("ibus_resp_data", .input, 32), ("dbus_req_valid", .output, 1), ("dbus_req_ready", .input, 1),
    ("dbus_req_addr", .output, 32), ("dbus_req_data", .output, 32), ("dbus_req_sel", .output, 4),
    ("dbus_req_we", .output, 1), ("dbus_resp_valid", .input, 1), ("dbus_resp_ready", .output, 1),
    ("dbus_resp_data", .input, 32)]
  clock := "clk"
  read r := ⟨r "ibus_req_valid" 1, r "ibus_req_ready" 1, r "ibus_req_addr" 32,
    r "ibus_resp_valid" 1, r "ibus_resp_ready" 1, r "ibus_resp_data" 32, r "dbus_req_valid" 1,
    r "dbus_req_ready" 1, r "dbus_req_addr" 32, r "dbus_req_data" 32, r "dbus_req_sel" 4,
    r "dbus_req_we" 1, r "dbus_resp_valid" 1, r "dbus_resp_ready" 1, r "dbus_resp_data" 32⟩
  ins := [⟨↑"ibus_resp", Word, Wires.irespValid, Wires.irespReady, Wires.irespData⟩,
    ⟨↑"dbus_resp", Word, Wires.drespValid, Wires.drespReady, Wires.drespData⟩]
  outs := [⟨↑"ibus_req", Word, Wires.ireqValid, Wires.ireqReady, Wires.ireqAddr⟩,
    ⟨↑"dbus_req", DMemReq, Wires.dreqValid, Wires.dreqReady,
      fun v => ⟨v.dreqAddr, v.dreqData, v.dreqSel, v.dreqWe = 1#1⟩⟩]

theorem pins_fit : pins.Fits multicycleRV32I := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

/-! ## The rules, as calls to the parts -/

abbrev PartsState := ((Regs × List Word) × Client Word Word Word) × Client DMemReq Pend Word

abbrev parts : Module String PartsState :=
  (((xregs "x").product (pcs "p")).product (client Word Word Word "ib")).product
    (client DMemReq Pend Word "db")

/-- The circuits of `ib` and `db` do one thing in a cycle, so they ask for no order. -/
abbrev partsCM : CM String :=
  .sum (((xregs "x").product (pcs "p")).product (client Word Word Word "ib")).owns
  (.sum ((xregs "x").product (pcs "p")).owns
  (.sum (xregs "x").owns .readsBeforeWrite .outputsFirst) .top) .top

def ofParts (s : PartsState) : State := st s.1.1.1 s.1.1.2 s.1.2 s.2

def Holds (s : PartsState) (d : State) : Prop := d = ofParts s

def fetches (pc : Word) : List (Ev String) :=
  [.out (port "p" "deq") ⟨_, pc⟩, .inp (port "ib" "send") ⟨Word × Word, (pc, pc)⟩]

def writes (w : BitVec 5 × Word) (next : Word) : List (Ev String) :=
  [.inp (port "x" "wr") ⟨_, w⟩, .inp (port "p" "enq") ⟨_, next⟩]

def execs (f : Fetched) (o : Ops) (y : (BitVec 5 × Word) × Word) : List (Ev String) :=
  [.out (port "ib" "recv") ⟨_, f⟩, .out (port "x" "rd") ⟨_, o⟩] ++ writes y.1 y.2

def requests (f : Fetched) (o : Ops) (y : DMemReq × Pend) : List (Ev String) :=
  [.out (port "ib" "recv") ⟨_, f⟩, .out (port "x" "rd") ⟨_, o⟩, .inp (port "db" "send") ⟨_, y⟩]

def finishes (x : Pend × Word) : List (Ev String) :=
  .out (port "db" "recv") ⟨_, x⟩ :: writes (finished x).1 (finished x).2

/-- The calls of a port of the design. -/
def callsAt : PortRef String → Place
  | .inp p => [.inp (if p = ↑"ibus_resp" then port "ib" "resp" else port "db" "resp")]
  | .out p => [.out (if p = ↑"ibus_req" then port "ib" "req" else port "db" "req")]

def calls : Ev String → List (Ev String)
  | .inp p v => [.inp (if p = ↑"ibus_resp" then port "ib" "resp" else port "db" "resp") v]
  | .out p v => [.out (if p = ↑"ibus_req" then port "ib" "req" else port "db" "req") v]

open Datapath (isExec isMem) in
/-- The methods of the parts, with their nets, and the rules, the most urgent first. -/
def control : Schedule where
  methods := [⟨.out (port "x" "rd"), .one, .net 2109⟩, ⟨.inp (port "x" "wr"), .one, .net 2110⟩,
    ⟨.out (port "p" "deq"), .net 2103, .net 2120⟩, ⟨.inp (port "p" "enq"), .net 2102, .net 2101⟩,
    ⟨.out (port "ib" "req"), .net 3, .net 4⟩, ⟨.out (port "ib" "recv"), .net 2105, .net 2106⟩,
    ⟨.inp (port "ib" "send"), .net 2104, .net 2120⟩, ⟨.inp (port "ib" "resp"), .net 6, .net 5⟩,
    ⟨.out (port "db" "req"), .net 7, .net 8⟩, ⟨.out (port "db" "recv"), .net 2108, .net 2126⟩,
    ⟨.inp (port "db" "send"), .net 2107, .net 2124⟩, ⟨.inp (port "db" "resp"), .net 10, .net 9⟩]
  rules := [
    ⟨"finish", 2126, [.out (port "db" "recv"), .inp (port "x" "wr"), .inp (port "p" "enq")], []⟩,
    ⟨"exec", 2122, [.out (port "ib" "recv"), .out (port "x" "rd"), .inp (port "x" "wr"),
      .inp (port "p" "enq")], [.net isExec]⟩,
    ⟨"request", 2124, [.out (port "ib" "recv"), .out (port "x" "rd"), .inp (port "db" "send")],
      [.net isMem]⟩,
    ⟨"fetch", 2120, [.out (port "p" "deq"), .inp (port "ib" "send")], []⟩]

theorem control_ok : control.Ok := by decide

abbrev places : List Place := control.places

theorem init_holds (s) (h : parts.init_state s) : ∃ d, core.toModule.init_state d ∧ Holds s d := by
  obtain ⟨⟨⟨x, p⟩, ib⟩, db⟩ := s
  obtain ⟨⟨⟨hx, hp⟩, hi⟩, hd⟩ := h
  exact ⟨ofParts _, ⟨hx, hp, hi, hd, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem fetches_step {pc} : Step parts core.toModule Holds places (fetches pc) [] where
  place := by simp only [fetches, List.map, Ev.ref]; decide
  step := by
    rintro ⟨⟨⟨x, p⟩, ib⟩, db⟩ ⟨⟨⟨x', p'⟩, ib'⟩, db'⟩ _ rfl h
    simp [fetches, evStep_product, Ev.ref] at h
    refine ⟨_, .fire (a := fetch) (by simp [core]) (fetch_fire.mpr ⟨pc, p', ?_, ?_, rfl⟩), ?_⟩ <;>
      grind [Holds, ofParts]

theorem execs_step {f o y} (hy : Execs f o y) :
    Step parts core.toModule Holds places (execs f o y) [] where
  place := by simp only [execs, writes, List.map, List.append, HAppend.hAppend, Append.append, Ev.ref]; decide
  step := by
    rintro ⟨⟨⟨x, p⟩, ib⟩, db⟩ ⟨⟨⟨x', p'⟩, ib'⟩, db'⟩ _ rfl h
    simp [execs, writes, evStep_product, Ev.ref] at h
    refine ⟨_, .fire (a := exec) (by simp [core]) (exec_fire.mpr ⟨f.1, f.2, y, ?_, ?_, rfl⟩), ?_⟩ <;>
      grind [Holds, ofParts, Execs, Runs]

theorem requests_step {f o y} (hy : Requests f o y) :
    Step parts core.toModule Holds places (requests f o y) [] where
  place := by simp only [requests, List.map, Ev.ref]; decide
  step := by
    rintro ⟨⟨⟨x, p⟩, ib⟩, db⟩ ⟨⟨⟨x', p'⟩, ib'⟩, db'⟩ _ rfl h
    simp [requests, evStep_product, Ev.ref] at h
    refine ⟨_, .fire (a := request) (by simp [core])
      (request_fire.mpr ⟨f.1, f.2, y.1, y.2, ?_, ?_, ?_, rfl⟩), ?_⟩ <;>
      grind [Holds, ofParts, Requests, Runs]

theorem finishes_step {a} : Step parts core.toModule Holds places (finishes a) [] where
  place := by simp only [finishes, writes, List.map, Ev.ref]; decide
  step := by
    rintro ⟨⟨⟨x, p⟩, ib⟩, db⟩ ⟨⟨⟨x', p'⟩, ib'⟩, db'⟩ _ rfl h
    simp [finishes, writes, finished, evStep_product, Ev.ref] at h
    refine ⟨_, .fire (a := finish) (by simp [core]) (finish_fire.mpr ⟨a.1, a.2, ?_, rfl⟩), ?_⟩ <;>
      grind [Holds, ofParts]

theorem calls_at (e : Ev String) : (calls e).map Ev.ref = callsAt e.ref := by
  cases e <;> rfl

theorem port_step {v : Wires} : ∀ e ∈ pins.handshakes v,
    Step parts core.toModule Holds places (calls e) [e] := by
  simp only [Pinout.handshakes, pins, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (⟨_, ⟨rfl | rfl, -⟩, rfl⟩ | ⟨_, ⟨rfl | rfl, -⟩, rfl⟩) <;>
    refine ⟨by simp only [calls_at, Ev.ref]; decide, ?_⟩ <;>
    rintro ⟨⟨⟨x, p⟩, ib⟩, db⟩ ⟨⟨⟨x', p'⟩, ib'⟩, db'⟩ _ rfl h <;>
    simp [calls, evStep_product, Ev.ref] at h
  · obtain ⟨⟨⟨pc, rfl, rfl⟩, rfl, rfl⟩, rfl⟩ := h
    exact ⟨_, .out (core_out.mpr (.inl ⟨rfl, _, rfl, _, rfl, rfl⟩)), rfl⟩
  · obtain ⟨⟨todo, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨_, .out (core_out.mpr (.inr ⟨rfl, _, rfl, _, rfl, rfl⟩)), rfl⟩
  · obtain ⟨⟨⟨pc, rfl, rfl⟩, rfl, rfl⟩, rfl⟩ := h
    exact ⟨_, .inp (core_inp.mpr (.inl ⟨rfl, _, rfl, _, rfl, rfl⟩)), rfl⟩
  · obtain ⟨⟨todo, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨_, .inp (core_inp.mpr (.inr ⟨rfl, _, rfl, _, rfl, rfl⟩)), rfl⟩

/-! ## The order -/

theorem allowed : ∀ p ∈ places, p.Pairwise partsCM := by check_order

/-- For example `request`, which reads the registers, comes before `finish`, which writes
them; and `fetch`, which empties `p`, before `exec`, which fills it. -/
theorem order : partsCM.OneOrder places := by check_order

end Graphiti.AtomicActions.Rv32
