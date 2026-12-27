// The common part of the testbenches: start the circuit once, wait for the result, and check that nothing happens after it.
//
// `finished` of a memory controller counts announced stores, so a result could come before the last store is announced.
// That is a race and counts as a failure. It shows in two ways:
//  - `result` is left untouched for `drain` cycles and has to stay ready, but an announcement makes `finished` false;
//  - the memories are read as soon as the result is ready, and again at the end, and must be equal. The host port reads one
//    word per cycle, so both reads start at the address of the last store, where a late store is most likely, and go down.
// Then the result is taken, and there must not be a second one for another `drain` cycles.
//
// Input: args.hex (alpha, beta) and tb.hex (largest number of cycles to wait for the result, `drain`, words in a memory,
// address of the last store).
// Output: RESULT and MEM lines as in the C references, CYCLES, and DONE at the very end. A failure ends in $fatal.

import List::*;
import RegFile::*;

import mc::*;

typedef Bit#(32) Word;
typedef MCHost_ifc#(Word, Word) Host;

function Action fail(Fmt reason) = action
  $display("FAIL ", reason);
  $fatal(1);
endaction;

typedef enum { Snapshot, Compare } Pass deriving (Bits, Eq);

interface Reader_ifc;
  method Action start(Pass pass);
  method Bool idle;
endinterface

module mkReader#(Word size, Word last_store, Tuple2#(String, Host) memory)(Reader_ifc);
  match {.name, .host} = memory;
  RegFile#(Bit#(16), Word) snapshot <- mkRegFileFull;
  Reg#(Pass) pass <- mkReg(Snapshot);
  Reg#(Word) asked <- mkReg(maxBound);
  Reg#(Word) answered <- mkReg(maxBound);

  function Word address(Word i) = i <= last_store ? last_store - i : last_store + size - i;

  rule ask (asked < size);
    host.req(address(asked));
    asked <= asked + 1;
  endrule

  rule answer (answered < size);
    let a = address(answered);
    let x <- host.resp;
    answered <= answered + 1;
    if (pass == Snapshot) snapshot.upd(truncate(a), x);
    else begin
      let old = snapshot.sub(truncate(a));
      if (x != old)
        fail($format("late store: %s[%0d] changed from %h to %h after the result was ready", name, a, old, x));
      $display("MEM %s %h %h", name, a[15:0], x);
    end
  endrule

  let is_idle = asked >= size && answered >= size;

  method Action start(Pass p) if (is_idle);
    pass <= p;
    asked <= 0;
    answered <= 0;
  endmethod

  method idle = is_idle;
endmodule

typedef enum { Start, Run, Hold, Again, Finish } Phase deriving (Bits, Eq);

/// `start` puts all inputs, `ready` tells whether `result` can be called.
module mkTestbench#(function Action start(Word alpha, Word beta), Bool ready, ActionValue#(Word) result,
                    List#(Tuple2#(String, Host)) memories)(Empty);
  RegFile#(Bit#(1), Word) args <- mkRegFileFullLoad("args.hex");
  RegFile#(Bit#(2), Word) settings <- mkRegFileFullLoad("tb.hex");
  let timeout = settings.sub(0);
  let drain = settings.sub(1);
  let size = settings.sub(2);

  List#(Reader_ifc) readers <- mapM(mkReader(size, settings.sub(3)), memories);
  function Bool idle(Reader_ifc r) = r.idle;
  let all_idle = List::all(idle, readers);
  function Action read(Pass pass) = action
    for (Integer i = 0; i < length(readers); i = i + 1) readers[i].start(pass);
  endaction;

  Reg#(Phase) phase <- mkReg(Start);
  // Since the start in phase Run, since the beginning of the phase otherwise.
  Reg#(Word) cycles <- mkReg(0);

  rule check_size (phase == Start && size > 65536);
    fail($format("the testbench supports memories of up to 65536 words"));
  endrule

  rule wait_for_inputs (phase == Start && cycles == timeout);
    fail($format("timeout: the inputs were not accepted in %0d cycles", cycles));
  endrule

  (* preempts = "start_circuit, count" *)
  rule start_circuit (phase == Start);
    start(args.sub(0), args.sub(1));
    cycles <= 1;
    phase <= Run;
  endrule

  rule count (phase == Start);
    cycles <= cycles + 1;
  endrule

  rule run (phase == Run);
    if (ready) begin
      $display("CYCLES %0d", cycles);
      read(Snapshot);
      cycles <= 0;
      phase <= Hold;
    end else begin
      if (cycles == timeout) fail($format("timeout: no result after %0d cycles", cycles));
      cycles <= cycles + 1;
    end
  endrule

  rule hold (phase == Hold && !(cycles >= drain && all_idle));
    if (!ready)
      fail($format("late store: announced %0d cycles after the result was ready", cycles + 1));
    cycles <= cycles + 1;
  endrule

  rule take (phase == Hold && cycles >= drain && all_idle);
    let x <- result;
    $display("RESULT %h", x);
    cycles <= 0;
    phase <= Again;
  endrule

  rule again (phase == Again);
    if (ready) fail($format("second result %0d cycles after the first was taken", cycles + 1));
    cycles <= cycles + 1;
    if (cycles == drain) begin
      read(Compare);
      phase <= Finish;
    end
  endrule

  rule finish (phase == Finish && all_idle);
    $display("DONE");
    $finish(0);
  endrule
endmodule
