import GetPut::*;
import List::*;

import Testbench::*;
import matvec::*;

(* synthesize *)
module mkTb_matvec(Empty);
  let dut <- mkmatvec;

  function Action start(Word alpha, Word beta) = action
    dut.start_0.put(?);
  endaction;

  mkTestbench(start, impCondOf(dut.result), dut.result, cons(tuple2("Out", dut.mem_Out), nil));
endmodule
