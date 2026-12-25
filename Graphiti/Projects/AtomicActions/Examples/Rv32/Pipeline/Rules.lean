/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.PcUnit
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Loader
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Board
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Todos

/-!
# The rules of the pipelined processor, as calls to its parts

For each rule, the calls to the seven parts do what the rule does in the design, and the same
for the six ports (`port_step`).

`order`: the circuits of the parts leave one order for the rules of a cycle.  It goes from the
last stage to the first, so that each stage can refill in the cycle that empties it:
`retire`/`loaded`/`store`/`finish`, then `drop`/`exec`/`load`, then `decode`/`lose`, then `fetch`.
The parts are made for this order: `x.rd` sees the values that `x.wr` and `x.fill` bring, and
`p.come` finds the place that `p.run` leaves.
-/

namespace Graphiti.AtomicActions.Rv32.Pipeline

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering

/-! ## The wires of the processor -/

structure Wires where
  (ireqValid : BitVec 1) (ireqReady : BitVec 1) (ireqAddr : Word)
  (irespValid : BitVec 1) (irespReady : BitVec 1) (irespData : Word)
  (dreqValid : BitVec 1) (dreqReady : BitVec 1) (dreq : DMemReq)
  (drespValid : BitVec 1) (drespReady : BitVec 1) (drespData : Word)
  (mreqValid : BitVec 1) (mreqReady : BitVec 1) (mreq : DMemReq)
  (mrespValid : BitVec 1) (mrespReady : BitVec 1) (mrespData : Word)

/-- The ports of a memory, with the names `p` ++ .... -/
def memPorts (p : String) : List (String × Direction × Nat) :=
  [(p ++ "_req_valid", .output, 1), (p ++ "_req_ready", .input, 1), (p ++ "_req_addr", .output, 32),
    (p ++ "_req_data", .output, 32), (p ++ "_req_sel", .output, 4), (p ++ "_req_we", .output, 1),
    (p ++ "_resp_valid", .input, 1), (p ++ "_resp_ready", .output, 1), (p ++ "_resp_data", .input, 32)]

def readReq (r : (n : String) → (w : Nat) → BitVec w) (p : String) : DMemReq :=
  ⟨r (p ++ "_req_addr") 32, r (p ++ "_req_data") 32, r (p ++ "_req_sel") 4, r (p ++ "_req_we") 1 = 1#1⟩

def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("ibus_req_valid", .output, 1), ("ibus_req_ready", .input, 1),
    ("ibus_req_addr", .output, 32), ("ibus_resp_valid", .input, 1), ("ibus_resp_ready", .output, 1),
    ("ibus_resp_data", .input, 32)] ++ memPorts "dbus" ++ memPorts "mmio"
  clock := "clk"
  read r := ⟨r "ibus_req_valid" 1, r "ibus_req_ready" 1, r "ibus_req_addr" 32,
    r "ibus_resp_valid" 1, r "ibus_resp_ready" 1, r "ibus_resp_data" 32,
    r "dbus_req_valid" 1, r "dbus_req_ready" 1, readReq r "dbus",
    r "dbus_resp_valid" 1, r "dbus_resp_ready" 1, r "dbus_resp_data" 32,
    r "mmio_req_valid" 1, r "mmio_req_ready" 1, readReq r "mmio",
    r "mmio_resp_valid" 1, r "mmio_resp_ready" 1, r "mmio_resp_data" 32⟩
  ins := [⟨↑"ibus_resp", Word, Wires.irespValid, Wires.irespReady, Wires.irespData⟩,
    ⟨↑"dbus_resp", Word, Wires.drespValid, Wires.drespReady, Wires.drespData⟩,
    ⟨↑"mmio_resp", Word, Wires.mrespValid, Wires.mrespReady, Wires.mrespData⟩]
  outs := [⟨↑"ibus_req", Word, Wires.ireqValid, Wires.ireqReady, Wires.ireqAddr⟩,
    ⟨↑"dbus_req", DMemReq, Wires.dreqValid, Wires.dreqReady, Wires.dreq⟩,
    ⟨↑"mmio_req", DMemReq, Wires.mreqValid, Wires.mreqReady, Wires.mreq⟩]

theorem pins_fit : pins.Fits (generalized mmio) := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

/-! ## The parts -/

abbrev PartsState := (((((Board × Word × List Word) × LoadBuffer Word) ×
  LoadBuffer DMemReq) × Client DMemReq Unit Word) × List Token)

abbrev front : Module String (Board × Word × List Word) := (boardRegs "x").product (pcUnit "p")
abbrev front₂ := front.product (loader some id "ib")
abbrev front₃ := front₂.product (loader (early mmio) Prod.snd "db")
abbrev front₄ := front₃.product (client DMemReq Unit Word "mm")
abbrev front₅ : Module String PartsState := front₄.product (fifo Token "d")
abbrev parts : Module String (PartsState × List Todo) := front₅.product (todos mmio "e")

/-- The matrices of the circuits. -/
abbrev partsCM : CM String :=
  .sum front₅.owns (.sum front₄.owns (.sum front₃.owns (.sum front₂.owns (.sum front.owns
    (.sum (boardRegs "x").owns (.line Board.order) (.line PcUnit.order))
    (.line (Loader.order "ib"))) (.line (Loader.order "db"))) .top) .outputsFirst)
    (.line Todos.order)

instance : DecidableRel partsCM := by
  repeat' first | refine CM.decidableSum ?_ ?_ | infer_instance

def ofParts (s : PartsState × List Todo) : State :=
  st s.1.1.1.1.1.2 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2 s.1.1.1.1.1.1 s.1.2 s.2

def Holds (s : PartsState × List Todo) (d : State) : Prop := d = ofParts s

/-! ## The calls -/

def fetches (a : Word) : List (Ev String) :=
  [.out (port "p" "guess") ⟨_, a⟩, .inp (port "ib" "send") ⟨_, a⟩]

def decodes (f : Fetched) (o : Issue) (t : Token) : List (Ev String) :=
  [.out (port "ib" "recv") ⟨_, f⟩, .out (port "x" "rd") ⟨_, o⟩, .inp (port "p" "come") ⟨_, f.1⟩,
    .inp (port "d" "enq") ⟨_, t⟩]

def loses (f : Fetched) : List (Ev String) :=
  [.out (port "ib" "recv") ⟨_, f⟩, .inp (port "p" "lose") ⟨_, f⟩]

def drops (t : Token) : List (Ev String) :=
  [.out (port "d" "deq") ⟨_, t⟩, .inp (port "p" "skip") ⟨Unit, ()⟩, .inp (port "x" "skip") ⟨Unit, ()⟩]

def runs (t : Token) (next : Word) (o : Held) (a : Todo) : List (Ev String) :=
  [.out (port "d" "deq") ⟨_, t⟩, .inp (port "p" "run") ⟨_, next⟩, .inp (port "x" "fill") ⟨_, o⟩,
    .inp (port "e" "enq") ⟨_, a⟩]

def loads (t : Token) (next : Word) (o : Held) (a : Todo) (q : DMemReq) : List (Ev String) :=
  runs t next o a ++ [.inp (port "db" "send") ⟨_, q⟩]

def retires (t : Todo) (b w : Word) : List (Ev String) :=
  [.out (port "e" "deq") ⟨_, t⟩, .out (port "x" "first") ⟨_, b⟩, .inp (port "x" "wr") ⟨_, w⟩]

def answers (t : Todo) (a w : Word) : List (Ev String) :=
  [.out (port "e" "deq") ⟨_, t⟩, .out (port "db" "recv") ⟨_, a⟩, .inp (port "x" "wr") ⟨_, w⟩]

def stores (t : Todo) (b : Word) (q : DMemReq) (w : Word) : List (Ev String) :=
  [.out (port "e" "deq") ⟨_, t⟩, .out (port "x" "first") ⟨_, b⟩, .inp (port "db" "send") ⟨_, q⟩,
    .inp (port "x" "wr") ⟨_, w⟩]

def devices (t : Todo) (b : Word) (q : DMemReq) : List (Ev String) :=
  [.out (port "e" "first") ⟨_, t⟩, .out (port "x" "first") ⟨_, b⟩,
    .inp (port "mm" "send") ⟨DMemReq × Unit, (q, ())⟩]

def finishes (t : Todo) (a : Unit × Word) (w : Word) : List (Ev String) :=
  [.out (port "e" "deq") ⟨_, t⟩, .out (port "mm" "recv") ⟨_, a⟩, .inp (port "x" "wr") ⟨_, w⟩]

/-- The part behind a port of the design. -/
def behind (p : InternalPort String) : InternalPort String :=
  if p = ↑"ibus_resp" then port "ib" "resp" else if p = ↑"dbus_resp" then port "db" "resp"
  else if p = ↑"mmio_resp" then port "mm" "resp" else if p = ↑"ibus_req" then port "ib" "req"
  else if p = ↑"dbus_req" then port "db" "req" else port "mm" "req"

def callsAt : PortRef String → Place
  | .inp p => [.inp (behind p)]
  | .out p => [.out (behind p)]

def calls : Ev String → List (Ev String)
  | .inp p v => [.inp (behind p) v]
  | .out p v => [.out (behind p) v]

theorem calls_at (e : Ev String) : (calls e).map Ev.ref = callsAt e.ref := by
  cases e <;> rfl

/-! ## The schedule -/

/-- The methods of the parts, with their nets, and the rules, with the nets that are 1 when they
fire.  The gates are in `Netlist.lean`.  No rule waits for another one, because no two rules that
share a call ever want to fire together: see `opposites`.

Nets 7350 to 7393 are the oldest thing to do: 7350 says that it is not a request, 7380 that it is
for a device, 7386 and 7393 that it is a store or a load; 7310 and 7311 are the inverses of the
first two.  Net 9263 says that `d` has a load, and 7312 is its inverse; 9282 is "legal".  Net 7320
says that `ib` has an instruction from the wrong path, and 7314 is its inverse. -/
def control : Schedule where
  methods := [⟨.out (port "x" "rd"), .net 7201, .net 7246⟩, ⟨.out (port "x" "first"), .net 7202, .net 7228⟩,
    ⟨.inp (port "x" "wr"), .net 7202, .net 7203⟩,
    ⟨.inp (port "x" "fill"), .net 7221, .net 7222⟩, ⟨.inp (port "x" "skip"), .net 7223, .net 7240⟩,
    ⟨.out (port "p" "guess"), .one, .net 7248⟩, ⟨.inp (port "p" "come"), .net 7224, .net 7246⟩,
    ⟨.inp (port "p" "run"), .net 7204, .net 7222⟩, ⟨.inp (port "p" "skip"), .net 7206, .net 7240⟩,
    ⟨.inp (port "p" "lose"), .one, .net 7250⟩,
    ⟨.out (port "ib" "req"), .net 3, .net 4⟩, ⟨.out (port "ib" "recv"), .net 7207, .net 7252⟩,
    ⟨.inp (port "ib" "send"), .net 7208, .net 7248⟩, ⟨.inp (port "ib" "resp"), .net 6, .net 5⟩,
    ⟨.out (port "db" "req"), .net 7, .net 8⟩, ⟨.out (port "db" "recv"), .net 7209, .net 7232⟩,
    ⟨.inp (port "db" "send"), .net 7210, .net 7211⟩, ⟨.inp (port "db" "resp"), .net 10, .net 9⟩,
    ⟨.out (port "mm" "req"), .net 11, .net 12⟩, ⟨.out (port "mm" "recv"), .net 7212, .net 7230⟩,
    ⟨.inp (port "mm" "send"), .net 7213, .net 7238⟩, ⟨.inp (port "mm" "resp"), .net 14, .net 13⟩,
    ⟨.out (port "d" "deq"), .net 7214, .net 7215⟩, ⟨.inp (port "d" "enq"), .net 7216, .net 7246⟩,
    ⟨.out (port "e" "deq"), .net 7217, .net 7203⟩, ⟨.out (port "e" "first"), .net 7217, .net 7238⟩,
    ⟨.inp (port "e" "enq"), .net 7219, .net 7222⟩]
  rules := [
    ⟨"finish", 7230, [.out (port "e" "deq"), .out (port "mm" "recv"), .inp (port "x" "wr")], 
      [.net 7217, .net 7202, .net 7310, .net 7380, .net 7212]⟩,
    ⟨"loaded", 7232, [.out (port "e" "deq"), .out (port "db" "recv"), .inp (port "x" "wr")], 
      [.net 7217, .net 7202, .net 7393, .net 7311, .net 7209]⟩,
    ⟨"store", 7234, [.out (port "e" "deq"), .out (port "x" "first"), .inp (port "db" "send"),
      .inp (port "x" "wr")], 
      [.net 7217, .net 7202, .net 7386, .net 7311, .net 7210]⟩,
    ⟨"retire", 7236, [.out (port "e" "deq"), .out (port "x" "first"), .inp (port "x" "wr")], 
      [.net 7217, .net 7202, .net 7350]⟩,
    ⟨"device", 7238, [.out (port "e" "first"), .out (port "x" "first"), .inp (port "mm" "send")], 
      [.net 7217, .net 7202, .net 7310, .net 7380, .net 7213]⟩,
    ⟨"drop", 7240, [.out (port "d" "deq"), .inp (port "p" "skip"), .inp (port "x" "skip")], 
      [.net 7214, .net 7206, .net 7223]⟩,
    ⟨"exec", 7242, [.out (port "d" "deq"), .inp (port "p" "run"), .inp (port "x" "fill"),
      .inp (port "e" "enq")], 
      [.net 7214, .net 9282, .net 7204, .net 7221, .net 7219, .net 7312]⟩,
    ⟨"load", 7244, [.out (port "d" "deq"), .inp (port "p" "run"), .inp (port "x" "fill"),
      .inp (port "e" "enq"), .inp (port "db" "send")], 
      [.net 7214, .net 9282, .net 7204, .net 7221, .net 7219, .net 9263, .net 7210]⟩,
    ⟨"decode", 7246, [.out (port "ib" "recv"), .out (port "x" "rd"), .inp (port "p" "come"),
      .inp (port "d" "enq")], 
      [.net 7207, .net 7314, .net 7201, .net 7224, .net 7216]⟩,
    ⟨"lose", 7250, [.out (port "ib" "recv"), .inp (port "p" "lose")], 
      [.net 7207, .net 7320]⟩,
    ⟨"fetch", 7248, [.out (port "p" "guess"), .inp (port "ib" "send")], 
      [.net 7208]⟩]

theorem control_ok : control.Ok := by decide

/-- Pairs of nets that are never 1 together. -/
def opposites : List (Nat × Nat) := [(7380, 7311), (7350, 7310), (9263, 7312), (7320, 7314), (7204, 7206),
  (7232, 7234), (7232, 7236), (7234, 7236), (7234, 7244)]

/-- The nets that ask for a method for more than one rule. -/
def asks : List (Nat × List Nat) := [(7203, [7230, 7232, 7234, 7236]), (7228, [7234, 7236, 7238]),
  (7222, [7242, 7244]), (7215, [7240, 7242, 7244]), (7252, [7246, 7250]), (7211, [7234, 7244])]

theorem control_covers : control.Covers opposites asks := by decide +kernel

abbrev places : List Place := control.places

/-! ## The order -/

theorem allowed : ∀ p ∈ places, p.Pairwise partsCM := by check_order

theorem order : partsCM.OneOrder places := by check_order

/-! ## What the calls do -/

theorem init_holds (s) (h : parts.init_state s) :
    ∃ d, (pipeline mmio).toModule.init_state d ∧ Holds s d := by
  obtain ⟨⟨⟨⟨⟨⟨x, p⟩, ib⟩, db⟩, mm⟩, d⟩, e⟩ := s
  obtain ⟨⟨⟨⟨⟨⟨hx, hp⟩, hi⟩, hb⟩, hm⟩, hd⟩, he⟩ := h
  exact ⟨ofParts _, ⟨hp, hi, hb, hm, hx, hd, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- `cs` are the calls of the rule `a`, and `f` says what the rule does. -/
macro "step_rule" a:ident cs:ident f:ident "[" ds:ident,* "]" : tactic => `(tactic| (
  constructor
  · simp only [$cs:ident, runs, List.map, List.cons_append, List.nil_append, Ev.ref]
    decide
  · rintro ⟨⟨⟨⟨⟨⟨x, p⟩, ib⟩, db⟩, mm⟩, d⟩, e⟩ ⟨⟨⟨⟨⟨⟨x', p'⟩, ib'⟩, db'⟩, mm'⟩, d'⟩, e'⟩ _ hs h
    subst hs
    simp only [$cs:ident, runs, List.cons_append, List.nil_append, evFires_cons, evFires_nil,
      Prod.exists] at h
    route at h
    simp at h
    refine ⟨_, .fire (a := $a) (by simp [pipeline]) ?_, rfl⟩
    refine ($f (dev := mmio) (p := p) (ib := ib) (db := db) (mm := mm) (x := x) (d := d) (e := e)).mpr ?_
    simp only [ofParts]
    first | grind [$[$ds:ident],*] | aesop))

theorem fetches_step {a} :
    Step parts (pipeline mmio).toModule Holds places (fetches a) [] := by
  step_rule fetch fetches fetch_fire []

theorem decodes_step {f o t} (h : Decodes f o (f.1, t)) :
    Step parts (pipeline mmio).toModule Holds places (decodes f o t) [] := by
  step_rule decode decodes decode_fire [Decodes]

theorem loses_step {f} : Step parts (pipeline mmio).toModule Holds places (loses f) [] := by
  step_rule lose loses lose_fire []

theorem drops_step {t} : Step parts (pipeline mmio).toModule Holds places (drops t) [] := by
  step_rule drop drops drop_fire []

theorem runs_step {t next o a} (hy : Execs t (next, o) a) :
    Step parts (pipeline mmio).toModule Holds places (runs t next o a) [] := by
  step_rule exec runs exec_fire []

theorem loads_step {t next o a q} (hy : Loads t (next, o) (a, q)) :
    Step parts (pipeline mmio).toModule Holds places (loads t next o a q) [] := by
  step_rule load loads load_fire []

theorem retires_step {t b w} (h : Retires t b w) :
    Step parts (pipeline mmio).toModule Holds places (retires t b w) [] := by
  obtain ⟨f, rfl, rfl⟩ := h
  step_rule retire retires retire_fire []

theorem answers_step {t a w} (h : Loaded mmio t a w) :
    Step parts (pipeline mmio).toModule Holds places (answers t a w) [] := by
  obtain ⟨hl, q, r, rfl, rfl⟩ := h
  step_rule loaded answers loaded_fire [Todo.loads]

theorem stores_step {t b q w} (h : Stores mmio t b (q, w)) :
    Step parts (pipeline mmio).toModule Holds places (stores t b q w) [] := by
  obtain ⟨hs, q', r, rfl, rfl⟩ := h
  step_rule store stores store_fire []

theorem devices_step {t b q} (h : Asks mmio t b (q, ())) :
    Step parts (pipeline mmio).toModule Holds places (devices t b q) [] := by
  obtain ⟨q', r, rfl, hd, rfl⟩ := h
  step_rule device devices device_fire []

theorem finishes_step {t a w} (h : Finishes t a w) :
    Step parts (pipeline mmio).toModule Holds places (finishes t a w) [] := by
  obtain ⟨q', r, rfl, rfl⟩ := h
  step_rule finish finishes finish_fire []

/-- The same for the ports. -/
theorem port_step {v : Wires} : ∀ e ∈ pins.handshakes v,
    Step parts (pipeline mmio).toModule Holds places (calls e) [e] := by
  simp only [Pinout.handshakes, pins, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (⟨_, ⟨rfl | rfl | rfl, -⟩, rfl⟩ | ⟨_, ⟨rfl | rfl | rfl, -⟩, rfl⟩) <;>
    refine ⟨by simp only [calls_at, Ev.ref]; decide, ?_⟩ <;>
    rintro ⟨⟨⟨⟨⟨⟨x, p⟩, ib⟩, db⟩, mm⟩, d⟩, e⟩ ⟨⟨⟨⟨⟨⟨x', p'⟩, ib'⟩, db'⟩, mm'⟩, d'⟩, e'⟩ _ rfl h <;>
    simp [calls, behind] at h <;> route at h <;> simp at h
  case' inl.inl | inl.inr.inl | inl.inr.inr => refine ⟨_, .out (pipeline_out.mpr ?_), rfl⟩
  case' inr.inl | inr.inr.inl | inr.inr.inr => refine ⟨_, .inp (pipeline_inp.mpr ?_), rfl⟩
  all_goals
    simp [PortList.Fires, ofParts]
    grind

end Graphiti.AtomicActions.Rv32.Pipeline
