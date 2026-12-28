import GetPut::*;
import List::*;

import Testbench::*;
import mvt::*;

(* synthesize *)
module mkTb_mvt(Empty);
  let dut <- mkmvt;

  function Action start(Word alpha, Word beta) = action
    dut.start_0.put(?);
  endaction;

  mkTestbench(start, impCondOf(dut.result), dut.result, cons(tuple2("x1", dut.mem_x1), cons(tuple2("x2", dut.mem_x2), nil)));
endmodule
