import GetPut::*;
import List::*;

import Testbench::*;
import gemm::*;

(* synthesize *)
module mkTb_gemm(Empty);
  let dut <- mkgemm;

  function Action start(Word alpha, Word beta) = action
    dut.start_0.put(?);
    dut.alpha.put(alpha);
    dut.beta.put(beta);
  endaction;

  mkTestbench(start, impCondOf(dut.result), dut.result, cons(tuple2("C", dut.mem_C), nil));
endmodule
