import GetPut::*;
import List::*;

import Testbench::*;
import gsum_many::*;

(* synthesize *)
module mkTb_gsum_many(Empty);
  let dut <- mkgsum_many;

  function Action start(Word alpha, Word beta) = action
    dut.start_0.put(?);
  endaction;

  mkTestbench(start, impCondOf(dut.result), dut.result, cons(tuple2("c", dut.mem_c), nil));
endmodule
