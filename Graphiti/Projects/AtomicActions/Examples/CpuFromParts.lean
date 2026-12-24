/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.CpuParts
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Tactic.Abel

/-!
# Example: the pipelined processor, from circuits for its parts

The same design as in `PipelinedCpuRTL.lean`, and the same wires.  There, the whole
processor is one netlist with one proof.  Here, the four queues, the register file and the
scoreboard are circuits of their own, each proved alone.  What is left is `glue`: the ALU,
and for each rule a gate that says when it fires.

1. **The rules** (`issues`, `execs`, `commits`): the calls of each rule, and that these
   calls do what the rule does in the design.  No circuit.
2. **The order** (`order`): the parts leave one order for a cycle: `out`, `commit`, `exec`,
   `issue`, `in`.  With a memory that shows the old word there is none (`plain_no_order`).
3. **The netlist**: `glue` and six instances.
4. **A cycle** (`cycle`): the calls that the wires show are those of the rules that fire.
   This is about one cycle and has no registers.
5. **The result** (`rtl_correct`): the netlist implements the instruction set.
-/

namespace Graphiti.AtomicActions.Cpu.FromParts

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV
open Lowering

/-! ## 1. The rules, as calls to the parts -/

/-- The parts, without the nodes of the design: these are only wires. -/
abbrev parts : Module String ((((((Reg → Word) × List (Instr Reg Word)) × List (Tok Reg Word)) ×
    List (Reg × Word)) × List (Reg × Word)) × List Reg) :=
  ((((Bypass.spec.product (fifo (Instr Reg Word) "f")).product (fifo (Tok Reg Word) "d")).product
    (fifo (Reg × Word) "e")).product (fifo (Reg × Word) "o")).product Board.spec

/-- Which calls to the circuits of the parts can come before which.  `mem` is for the
register file. -/
abbrev partsCM (mem : CM String := .writesBeforeReads) : CM String :=
  .sum ((((Bypass.spec.product (fifo (Instr Reg Word) "f")).product (fifo (Tok Reg Word) "d")).product
    (fifo (Reg × Word) "e")).product (fifo (Reg × Word) "o")).owns
  (.sum (((Bypass.spec.product (fifo (Instr Reg Word) "f")).product (fifo (Tok Reg Word) "d")).product
    (fifo (Reg × Word) "e")).owns
  (.sum ((Bypass.spec.product (fifo (Instr Reg Word) "f")).product (fifo (Tok Reg Word) "d")).owns
  (.sum (Bypass.spec.product (fifo (Instr Reg Word) "f")).owns
  (.sum Bypass.spec.owns mem .outputsFirst) .outputsFirst) .outputsFirst)
  .outputsFirst) Board.clearFirst

instance {mem : CM String} [DecidableRel mem] : DecidableRel (partsCM mem) := inferInstance

/-- The state of the design for a state of the parts. -/
def Rel (s : (((((Reg → Word) × List (Instr Reg Word)) × List (Tok Reg Word)) ×
    List (Reg × Word)) × List (Reg × Word)) × List Reg) (d : (Reg → Word) × PipeRest Reg Word) : Prop :=
  d = pst s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2 s.2 s.1.2

def issues (i : Instr Reg Word) (x y : Word) : List (Ev String) :=
  [.out (port "f" "deq") ⟨_, i⟩, .out (port "x" "rd") ⟨Ops Reg Word, (i.src, x, y)⟩,
    .inp (port "s" "mark") ⟨Tok Reg Word, (i, x, y)⟩, .inp (port "d" "enq") ⟨Tok Reg Word, (i, x, y)⟩]

def execs (t : Tok Reg Word) : List (Ev String) :=
  [.out (port "d" "deq") ⟨_, t⟩, .inp (port "e" "enq") ⟨_, compute t⟩]

def commits (w : Reg × Word) : List (Ev String) :=
  [.out (port "e" "deq") ⟨_, w⟩, .inp (port "x" "wr") ⟨_, w⟩, .inp (port "o" "enq") ⟨_, w⟩,
    .inp (port "s" "clear") ⟨_, w⟩]

/-- The calls of a port of the design. -/
def calls : Ev String → List (Ev String)
  | .inp _ v => [.inp (port "f" "enq") v]
  | .out _ v => [.out (port "o" "deq") v]

def callsAt : PortRef String → Place
  | .inp _ => [.inp (port "f" "enq")]
  | .out _ => [.out (port "o" "deq")]

/-- What a cycle may do: the three rules and the two ports. -/
def places : List Place :=
  [[.out (port "f" "deq"), .out (port "x" "rd"), .inp (port "s" "mark"), .inp (port "d" "enq")],
    [.out (port "d" "deq"), .inp (port "e" "enq")],
    [.out (port "e" "deq"), .inp (port "x" "wr"), .inp (port "o" "enq"), .inp (port "s" "clear")],
    [.inp (port "f" "enq")], [.out (port "o" "deq")]]

theorem init_rel (s) (h : parts.init_state s) : ∃ d, cpu16.toModule.init_state d ∧ Rel s d := by
  obtain ⟨⟨⟨⟨⟨rf, f⟩, d⟩, e⟩, o⟩, sb⟩ := s
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  exact ⟨pst _ [] [] [] [] [], ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem issues_step {i x y} : Step parts cpu16.toModule Rel places (issues i x y) [] where
  place := by simp [places, issues, Ev.ref]
  step := by
    rintro ⟨⟨⟨⟨⟨rf, f⟩, d⟩, e⟩, o⟩, sb⟩ ⟨⟨⟨⟨⟨rf', f'⟩, d'⟩, e'⟩, o'⟩, sb'⟩ _ rfl h
    refine ⟨_, .fire (a := issue) (by simp [pipelined])
      (issue_fire.mpr ⟨i, f', ?_, ?_, rfl⟩), ?_⟩ <;>
      simp [issues, evStep_product, Ev.ref] at h <;> grind [Rel]

theorem execs_step {t} : Step parts cpu16.toModule Rel places (execs t) [] where
  place := by simp [places, execs, Ev.ref]
  step := by
    rintro ⟨⟨⟨⟨⟨rf, f⟩, d⟩, e⟩, o⟩, sb⟩ ⟨⟨⟨⟨⟨rf', f'⟩, d'⟩, e'⟩, o'⟩, sb'⟩ _ rfl h
    refine ⟨_, .fire (a := exec) (by simp [pipelined]) (exec_fire.mpr ⟨t, d', ?_, rfl⟩), ?_⟩ <;>
      simp [execs, evStep_product, Ev.ref] at h <;> grind [Rel]

theorem commits_step {w} : Step parts cpu16.toModule Rel places (commits w) [] where
  place := by simp [places, commits, Ev.ref]
  step := by
    rintro ⟨⟨⟨⟨⟨rf, f⟩, d⟩, e⟩, o⟩, sb⟩ ⟨⟨⟨⟨⟨rf', f'⟩, d'⟩, e'⟩, o'⟩, sb'⟩ _ rfl h
    refine ⟨_, .fire (a := commitRule) (by simp [pipelined])
      (commit_fire.mpr ⟨w, e', sb', ?_, ?_, rfl⟩), ?_⟩ <;>
      simp [commits, evStep_product, Ev.ref] at h <;> grind [Rel]

theorem port_step {v : Wires} : ∀ e ∈ pins.handshakes v,
    Step parts cpu16.toModule Rel places (calls e) [e] := by
  simp only [Pinout.handshakes, pins, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_singleton]
  rintro _ (⟨_, ⟨rfl, -⟩, rfl⟩ | ⟨_, ⟨rfl, -⟩, rfl⟩) <;>
    refine ⟨by simp [places, calls, Ev.ref], ?_⟩ <;>
    rintro ⟨⟨⟨⟨⟨rf, f⟩, d⟩, e⟩, o⟩, sb⟩ ⟨⟨⟨⟨⟨rf', f'⟩, d'⟩, e'⟩, o'⟩, sb'⟩ _ rfl h
  · refine ⟨_, .out (pipelined_out.mpr ⟨rfl, _, o', rfl, ?_, rfl⟩), ?_⟩ <;>
      simp [calls, evStep_product, Ev.ref] at h <;> grind [Rel]
  · refine ⟨_, .inp (pipelined_in.mpr ⟨rfl, _, rfl, rfl⟩), ?_⟩
    simp [calls, evStep_product, Ev.ref] at h
    grind [Rel]

/-! ## 2. The order -/

theorem allowed : ∀ p ∈ places, p ≠ [] ∧ p.Pairwise partsCM := by check_order

theorem order : partsCM.OneOrder places := by check_order

/-- With a memory that shows the old word, `issue` has to come before `commit`.  The queues
ask for the opposite. -/
theorem plain_no_order : ¬ (partsCM .readsBeforeWrite).OneOrder places := by check_order

/-! ## 3. The netlist -/

/-- The value of an issued instruction: the instruction and the two words that were read. -/
def tokBits : List Bit := bus 27 61 ++ bus 16 175 ++ bus 16 191

def glue : YosysModule := yosys_eval% {
  name := "pipelined_cpu"
  ports := [⟨"clk", .input, [.net 2]⟩,
    ⟨"in_valid", .input, [.net 3]⟩, ⟨"in_ready", .output, [.net 4]⟩, ⟨"in_op", .input, bus 2 5⟩,
    ⟨"in_src1", .input, bus 3 7⟩, ⟨"in_src2", .input, bus 3 10⟩, ⟨"in_dst", .input, bus 3 13⟩,
    ⟨"in_imm", .input, bus 16 16⟩, ⟨"out_valid", .output, [.net 32]⟩,
    ⟨"out_ready", .input, [.net 33]⟩, ⟨"out_reg", .output, bus 3 34⟩,
    ⟨"out_data", .output, bus 16 37⟩]
  cells := [
    -- a rule fires when all its calls can
    ⟨"can_mark", .binary .and false false 1 1 1 [.net 60] [.net 173] [.net 309]⟩,
    ⟨"issues", .binary .and false false 1 1 1 [.net 309] [.net 90] [.net 207]⟩,
    ⟨"execs", .binary .and false false 1 1 1 [.net 91] [.net 151] [.net 208]⟩,
    ⟨"can_log", .binary .and false false 1 1 1 [.net 152] [.net 172] [.net 310]⟩,
    ⟨"commits", .binary .and false false 1 1 1 [.net 310] [.net 174] [.net 209]⟩,
    -- the ALU: one adder for both additions
    ⟨"is_sub", .binary .eq false false 2 2 1 (bus 2 92) [.one, .zero] [.net 210]⟩,
    ⟨"is_and", .binary .eq false false 2 2 1 (bus 2 92) [.zero, .one] [.net 211]⟩,
    ⟨"is_imm", .binary .eq false false 2 2 1 (bus 2 92) [.one, .one] [.net 212]⟩,
    ⟨"addend", .mux 16 (bus 16 135) (bus 16 103) [.net 212] (bus 16 213)⟩,
    ⟨"sum", .binary .add false false 16 16 16 (bus 16 119) (bus 16 213) (bus 16 229)⟩,
    ⟨"diff", .binary .sub false false 16 16 16 (bus 16 119) (bus 16 135) (bus 16 245)⟩,
    ⟨"conj", .binary .and false false 16 16 16 (bus 16 119) (bus 16 135) (bus 16 261)⟩,
    ⟨"and_or_sum", .mux 16 (bus 16 229) (bus 16 261) [.net 211] (bus 16 277)⟩,
    ⟨"alu", .mux 16 (bus 16 277) (bus 16 245) [.net 210] (bus 16 293)⟩]
  inits := []
  netnames := [] }

def fetched : Instance := ⟨"f", Queue.rtl 27, 1000, [("clk", [.net 2]), ("enq_valid", [.net 3]),
  ("enq_ready", [.net 4]), ("enq_data", bus 27 5), ("deq_valid", [.net 60]),
  ("deq_ready", [.net 207]), ("deq_data", bus 27 61)]⟩

def issued : Instance := ⟨"d", Queue.rtl 59, 1200, [("clk", [.net 2]), ("enq_valid", [.net 207]),
  ("enq_ready", [.net 90]), ("enq_data", tokBits), ("deq_valid", [.net 91]),
  ("deq_ready", [.net 208]), ("deq_data", bus 59 92)]⟩

def executed : Instance := ⟨"e", Queue.rtl 19, 1400, [("clk", [.net 2]), ("enq_valid", [.net 208]),
  ("enq_ready", [.net 151]), ("enq_data", bus 3 100 ++ bus 16 293), ("deq_valid", [.net 152]),
  ("deq_ready", [.net 209]), ("deq_data", bus 19 153)]⟩

def log : Instance := ⟨"o", Queue.rtl 19, 1600, [("clk", [.net 2]), ("enq_valid", [.net 209]),
  ("enq_ready", [.net 172]), ("enq_data", bus 19 153), ("deq_valid", [.net 32]),
  ("deq_ready", [.net 33]), ("deq_data", bus 19 34)]⟩

def registers : Instance := ⟨"x", Bypass.rtl, 1800, [("clk", [.net 2]), ("rd_en", [.net 207]),
  ("rd_addr1", bus 3 63), ("rd_addr2", bus 3 66), ("rd_data1", bus 16 175),
  ("rd_data2", bus 16 191), ("wr_en", [.net 209]), ("wr_addr", bus 3 153), ("wr_data", bus 16 156)]⟩

def board : Instance := ⟨"s", Board.rtl, 2000, [("clk", [.net 2]), ("clear_valid", [.net 209]),
  ("clear_ready", [.net 174]), ("clear_data", bus 19 153), ("mark_valid", [.net 207]),
  ("mark_ready", [.net 173]), ("mark_data", tokBits)]⟩

def rtl : YosysModule :=
  yosys_eval% assemble glue [fetched, issued, executed, log, registers, board]

theorem rtl_glue : PartOf glue rtl .net [] = true := by decide +kernel

theorem rtl_wf : rtl.wellFormed = true := by decide +kernel

theorem rtl_clocked : ClockedBy rtl pins.clock = true := by decide +kernel

theorem fits_f : fetched.fits rtl = true := by decide +kernel
theorem fits_d : issued.fits rtl = true := by decide +kernel
theorem fits_e : executed.fits rtl = true := by decide +kernel
theorem fits_o : log.fits rtl = true := by decide +kernel
theorem fits_x : registers.fits rtl = true := by decide +kernel
theorem fits_s : board.fits rtl = true := by decide +kernel

/-! ## 4. A cycle -/

theorem handshakes_eq {v} : pins.handshakes v =
    (if v.outValid = 1#1 ∧ v.outReady = 1#1 then
      [.out (port "cpu" "out") ⟨Reg × Word, (v.outReg, v.outData)⟩] else []) ++
      if v.inValid = 1#1 ∧ v.inReady = 1#1 then
        [.inp (port "cpu" "in") ⟨Instr Reg Word, v.inCode.decode⟩] else [] := by
  simp only [Pinout.handshakes, pins, List.filter_cons, List.filter_nil, decide_eq_true_eq]
  split <;> split <;> rfl

/-- The calls that the wires show in a cycle, part by part. -/
def H (env : NetEnv) (t : Nat) : List (Ev String) :=
  ((((Bypass.pins.handshakes (registers.view Bypass.pins env t) ++
    (Queue.pins "f" instrOf).handshakes (fetched.view (Queue.pins "f" instrOf) env t)) ++
    (Queue.pins "d" tokOf).handshakes (issued.view (Queue.pins "d" tokOf) env t)) ++
    (Queue.pins "e" writeOf).handshakes (executed.view (Queue.pins "e" writeOf) env t)) ++
    (Queue.pins "o" writeOf).handshakes (log.view (Queue.pins "o" writeOf) env t)) ++
    Board.pins.handshakes (board.view Board.pins env t)

/-- Each part follows its spec, so together they follow `parts`. -/
theorem inside : Inside rtl parts partsCM (((((Bypass.pins.refs ++ (Queue.pins "f" instrOf).refs) ++
    (Queue.pins "d" tokOf).refs) ++ (Queue.pins "e" writeOf).refs) ++
    (Queue.pins "o" writeOf).refs) ++ Board.pins.refs) H :=
  .and (.and (.and (.and (.and
    (Instance.inside fits_x rfl Bypass.pins_fit fun _ => Bypass.rtl_tracks)
    (Instance.inside fits_f rfl Queue.pins_fit fun _ => Queue.rtl_tracks) (by check_order))
    (Instance.inside fits_d rfl Queue.pins_fit fun _ => Queue.rtl_tracks) (by check_order))
    (Instance.inside fits_e rfl Queue.pins_fit fun _ => Queue.rtl_tracks) (by check_order))
    (Instance.inside fits_o rfl Queue.pins_fit fun _ => Queue.rtl_tracks) (by check_order))
    (Instance.inside fits_s rfl Board.pins_fit fun _ => Board.rtl_tracks) (by check_order)

/-- The values on the wires between the parts. -/
theorem values {env} (hv : rtl.valid env) (t : Nat) :
    let net := fun w l => evalBitsW env t w l
    (instrOf (net 27 (bus 27 61))).src = (net 3 (bus 3 63), net 3 (bus 3 66)) ∧
    tokOf (net 59 tokBits) =
      (instrOf (net 27 (bus 27 61)), net 16 (bus 16 175), net 16 (bus 16 191)) ∧
    writeOf (net 19 (bus 3 100 ++ bus 16 293)) = compute (tokOf (net 59 (bus 59 92))) ∧
    (net 3 (bus 3 153), net 16 (bus 16 156)) = writeOf (net 19 (bus 19 153)) := by
  have h := (PartOf.valid rtl_glue hv).2
  yosys_simp [glue, NetEnv.via_net, beq_extended, beq_extended_const] at h
  yosys_simp [tokOf, instrOf, writeOf, Code.ofBits, Code.decode, compute, extract_bits, bus, tokBits,
    List.range_succ, alu16_shared, h]

/-- A rule fires when all its calls can. -/
theorem fires {env} (hv : rtl.valid env) (t : Nat) :
    let on := fun n => evalBitsW env t 1 [.net n] = 1#1
    (on 207 → on 60 ∧ on 173 ∧ on 90) ∧ (on 208 → on 91 ∧ on 151) ∧
      (on 209 → on 152 ∧ on 172 ∧ on 174) := by
  have h := (PartOf.valid rtl_glue hv).2
  yosys_simp [glue, NetEnv.via_net, beq_extended, beq_extended_const] at h
  simp only [h, bit_and_eq_one]
  tauto

theorem view_f {env t} : fetched.view (Queue.pins "f" instrOf) env t =
    ⟨evalBitsW env t 1 [.net 3], evalBitsW env t 1 [.net 4], evalBitsW env t 27 (bus 27 5),
      evalBitsW env t 1 [.net 60], evalBitsW env t 1 [.net 207], evalBitsW env t 27 (bus 27 61)⟩ := rfl

theorem view_d {env t} : issued.view (Queue.pins "d" tokOf) env t =
    ⟨evalBitsW env t 1 [.net 207], evalBitsW env t 1 [.net 90], evalBitsW env t 59 tokBits,
      evalBitsW env t 1 [.net 91], evalBitsW env t 1 [.net 208], evalBitsW env t 59 (bus 59 92)⟩ := rfl

theorem view_e {env t} : executed.view (Queue.pins "e" writeOf) env t =
    ⟨evalBitsW env t 1 [.net 208], evalBitsW env t 1 [.net 151],
      evalBitsW env t 19 (bus 3 100 ++ bus 16 293), evalBitsW env t 1 [.net 152],
      evalBitsW env t 1 [.net 209], evalBitsW env t 19 (bus 19 153)⟩ := rfl

theorem view_o {env t} : log.view (Queue.pins "o" writeOf) env t =
    ⟨evalBitsW env t 1 [.net 209], evalBitsW env t 1 [.net 172], evalBitsW env t 19 (bus 19 153),
      evalBitsW env t 1 [.net 32], evalBitsW env t 1 [.net 33], evalBitsW env t 19 (bus 19 34)⟩ := rfl

theorem view_x {env t} : registers.view Bypass.pins env t =
    ⟨evalBitsW env t 1 [.net 207], evalBitsW env t 3 (bus 3 63), evalBitsW env t 3 (bus 3 66),
      evalBitsW env t 16 (bus 16 175), evalBitsW env t 16 (bus 16 191), evalBitsW env t 1 [.net 209],
      evalBitsW env t 3 (bus 3 153), evalBitsW env t 16 (bus 16 156)⟩ := rfl

theorem view_s {env t} : board.view Board.pins env t =
    ⟨evalBitsW env t 1 [.net 209], evalBitsW env t 1 [.net 174], evalBitsW env t 19 (bus 19 153),
      evalBitsW env t 1 [.net 207], evalBitsW env t 1 [.net 173], evalBitsW env t 59 tokBits⟩ := rfl

section

variable {α β : Type _} {p : Prop} [Decidable p]

theorem flatten_ite {l : List α} : (if p then [l] else []).flatten = if p then l else [] := by
  split <;> simp

theorem flatMap_ite {a : α} {f : α → List β} :
    (if p then [a] else []).flatMap f = if p then f a else [] := by
  split <;> simp

/-- The calls sorted by part are the calls sorted by rule. -/
theorem shuffle {rd wr fd fe dd de ed ee od oe m c : α} {issue exec commit inp out : Prop}
    [Decidable issue] [Decidable exec] [Decidable commit] [Decidable inp] [Decidable out] :
    (((((((if issue then [rd] else []) ++ if commit then [wr] else []) ++
      ((if issue then [fd] else []) ++ if inp then [fe] else [])) ++
      ((if exec then [dd] else []) ++ if issue then [de] else [])) ++
      ((if commit then [ed] else []) ++ if exec then [ee] else [])) ++
      ((if out then [od] else []) ++ if commit then [oe] else [])) ++
      ((if issue then [m] else []) ++ if commit then [c] else [])).Perm
    ((((if issue then [fd, rd, m, de] else []) ++ if exec then [dd, ee] else []) ++
      if commit then [ed, wr, oe, c] else []) ++
      ((if out then [od] else []) ++ if inp then [fe] else [])) := by
  simp only [← Multiset.coe_eq_coe, ← Multiset.coe_add]
  split <;> split <;> split <;> split <;> split <;>
    simp only [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, Multiset.add_zero,
      Multiset.zero_add] <;>
    abel

end

/-- **One cycle**: the calls to the parts are those of the rules that fire and of the ports. -/
theorem cycle {env} (hv : rtl.valid env) (t : Nat) : ∃ F : List (List (Ev String)),
    (∀ c ∈ F, Step parts cpu16.toModule Rel places c []) ∧
    (H env t).Perm (F.flatten ++ (pins.handshakes (pins.view rtl env t)).flatMap calls) := by
  refine ⟨(if evalBitsW env t 1 [.net 207] = 1#1 then
      [issues (instrOf (evalBitsW env t 27 (bus 27 61))) (evalBitsW env t 16 (bus 16 175))
        (evalBitsW env t 16 (bus 16 191))] else []) ++
    (if evalBitsW env t 1 [.net 208] = 1#1 then [execs (tokOf (evalBitsW env t 59 (bus 59 92)))]
      else []) ++
    if evalBitsW env t 1 [.net 209] = 1#1 then [commits (writeOf (evalBitsW env t 19 (bus 19 153)))]
      else [], ?_, ?_⟩
  · intro c hc
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hc
    rcases hc with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩
    · exact issues_step
    · exact execs_step
    · exact commits_step
  · obtain ⟨v₁, v₂, v₃, v₄⟩ := values hv t
    obtain ⟨f₁, f₂, f₃⟩ := fires hv t
    have ports : pins.view rtl env t = ⟨evalBitsW env t 1 [.net 3], evalBitsW env t 1 [.net 4],
        Code.ofBits (evalBitsW env t 27 (bus 27 5)), evalBitsW env t 1 [.net 32],
        evalBitsW env t 1 [.net 33], (writeOf (evalBitsW env t 19 (bus 19 34))).1,
        (writeOf (evalBitsW env t 19 (bus 19 34))).2⟩ := by
      yosys_simp [Pinout.view, pins, rtl, Code.ofBits, writeOf, extract_bits, bus, List.range_succ]
    rw [ports]
    dsimp only at v₁ v₂ v₃ v₄ f₁ f₂ f₃
    simp only [H, view_f, view_d, view_e, view_o, view_x, view_s, Queue.handshakes_eq,
      Bypass.handshakes_eq, Board.handshakes_eq, handshakes_eq, v₂, v₃, v₄, ← v₁,
      and_iff_right_of_imp fun h => (f₁ h).1, and_iff_left_of_imp fun h => (f₁ h).2.1,
      and_iff_left_of_imp fun h => (f₁ h).2.2, and_iff_right_of_imp fun h => (f₂ h).1,
      and_iff_left_of_imp fun h => (f₂ h).2, and_iff_right_of_imp fun h => (f₃ h).1,
      and_iff_left_of_imp fun h => (f₃ h).2.1, and_iff_left_of_imp fun h => (f₃ h).2.2,
      List.flatten_append, List.flatMap_append, flatten_ite, flatMap_ite]
    exact shuffle

/-! ## 5. The result -/

/-- The matrix of the processor, computed: if `in` and `out` are used in one cycle, `out`
comes first. -/
abbrev matrix : CM String := partsCM.exposed places callsAt

/-- The netlist never does anything that the design cannot do. -/
theorem rtl_sound : Sound cpu16.toModule matrix rtl pins :=
  ⟨⟨by decide +kernel, rtl_clocked, receptive_of_wellFormed rtl_wf⟩,
    inside.rules allowed order init_rel (by rintro (_ | _) <;> rfl)
      (fun _ _ => port_step) fun _ => cycle⟩

/-- So it implements the instruction set. -/
theorem rtl_correct :
    circuit rtl pins ⊑_sync downliftRV (isa (R := Reg) (V := Word) fun _ => 0#16) :=
  rtl_sound.refines pins_fit pipelined_refines_isa_graphiti

theorem out_before_in : matrix (.out (port "cpu" "out")) (.inp (port "cpu" "in")) ∧
    ¬ matrix (.inp (port "cpu" "in")) (.out (port "cpu" "out")) := by check_order

end Graphiti.AtomicActions.Cpu.FromParts

#print axioms Graphiti.AtomicActions.Cpu.FromParts.plain_no_order
#print axioms Graphiti.AtomicActions.Cpu.FromParts.rtl_sound
#print axioms Graphiti.AtomicActions.Cpu.FromParts.rtl_correct
