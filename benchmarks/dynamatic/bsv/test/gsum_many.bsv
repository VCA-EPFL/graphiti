// Stand-in for the generated gsum_many, to test the testbench and check.py. It stores the words of stub.hex (c[0..9] and the
// return value), one every 10 cycles, and has its result ready in cycle 120. A plusarg selects a fault.

import FIFOF::*;
import GetPut::*;
import RegFile::*;
import SpecialFIFOs::*;

import mc::*;

interface Gsum_many_ifc;
  interface Put#(void) start_0;
  method ActionValue#(Bit#(32)) result();
  interface MCHost_ifc#(Bit#(32), Bit#(32)) mem_c;
endinterface

(* synthesize *)
module mkgsum_many(Gsum_many_ifc);
  RegFile#(Bit#(10), Bit#(32)) memory <- mkRegFileFullLoad("c.hex");
  RegFile#(Bit#(4), Bit#(32)) expected <- mkRegFileLoad("stub.hex", 0, 10);
  FIFOF#(Bit#(32)) answers <- mkPipelineFIFOF;
  Reg#(Bit#(32)) t <- mkReg(0);
  Reg#(Bool) taken <- mkReg(False);
  PulseWire take <- mkPulseWire;
  Reg#(Bit#(32)) since <- mkReg(0);

  Reg#(Bool) wrong_word <- mkReg(False);
  Reg#(Bool) wrong_result <- mkReg(False);
  Reg#(Bool) stray_store <- mkReg(False);
  Reg#(Bool) late_store <- mkReg(False);
  Reg#(Bool) next_cycle_store <- mkReg(False);
  Reg#(Bool) late_announcement <- mkReg(False);
  Reg#(Bool) no_result <- mkReg(False);
  Reg#(Bool) second_result <- mkReg(False);
  Reg#(Bool) not_ready <- mkReg(False);
  Reg#(Bool) early_finish <- mkReg(False);

  // Cycle of the last store
  let last = late_store ? 1120 : next_cycle_store ? 121 : late_announcement ? 160 : 100;

  rule flags (t == 0);
    let f <- $test$plusargs("wrong_word"); wrong_word <= f;
    f <- $test$plusargs("wrong_result"); wrong_result <= f;
    f <- $test$plusargs("stray_store"); stray_store <= f;
    f <- $test$plusargs("late_store"); late_store <= f;
    f <- $test$plusargs("next_cycle_store"); next_cycle_store <= f;
    f <- $test$plusargs("late_announcement"); late_announcement <= f;
    f <- $test$plusargs("no_result"); no_result <= f;
    f <- $test$plusargs("second_result"); second_result <= f;
    f <- $test$plusargs("not_ready"); not_ready <= f;
    f <- $test$plusargs("early_finish"); early_finish <= f;
    t <= 1;
  endrule

  rule run (t >= 2);
    t <= t + 1;
    if (take) taken <= True;
    if (taken) since <= since + 1;
    if (early_finish && t == 50) $finish(0);
  endrule

  rule store (t >= 10 && t < 100 && t % 10 == 0);
    memory.upd(truncate(t / 10 - 1), expected.sub(truncate(t / 10 - 1)) ^ (wrong_word && t == 40 ? 1 : 0));
  endrule

  rule store_last (t == last);
    memory.upd(9, expected.sub(9));
  endrule

  rule store_stray (stray_store && t == 105);
    memory.upd(1000, 1);
  endrule

  // Two rules in conflict, to test that check.py notes the second one as blocked.
  Reg#(Bit#(8)) contended <- mkReg(0);
  (* descending_urgency = "winner, loser" *)
  rule winner (t[0] == 1);
    contended <= contended + 1;
  endrule
  rule loser (t[1] == 1);
    contended <= contended + 2;
  endrule

  interface Put start_0;
    method Action put(void x) if (t == 1 && !not_ready);
      t <= 2;
    endmethod
  endinterface

  method ActionValue#(Bit#(32)) result() if (t >= 120 && !no_result && !(late_announcement && t >= 150 && t < 160)
                                             && (!taken || (second_result && since == 500)));
    take.send;
    return expected.sub(10) + (wrong_result ? 1 : 0);
  endmethod

  interface MCHost_ifc mem_c;
    method Action req(Bit#(32) a);
      answers.enq(memory.sub(truncate(a)));
    endmethod
    method ActionValue#(Bit#(32)) resp();
      answers.deq;
      return answers.first;
    endmethod
  endinterface
endmodule
