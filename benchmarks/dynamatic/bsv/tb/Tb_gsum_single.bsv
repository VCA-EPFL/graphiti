import GetPut::*;
import List::*;

import Testbench::*;
import gsum_single::*;

(* synthesize *)
module mkTb_gsum_single(Empty);
  let dut <- mkgsum_single;

  function Action start(Word alpha, Word beta) = action
    dut.start_0.put(?);
  endaction;

  mkTestbench(start, impCondOf(dut.result), dut.result, nil);
endmodule
