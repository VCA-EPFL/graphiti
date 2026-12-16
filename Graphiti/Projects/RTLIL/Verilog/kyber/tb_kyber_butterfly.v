`timescale 1ns/1ps

// Baseline 2-stage pipelined ML-KEM / Kyber (q = 3329) Cooley-Tukey butterfly (module kyber_butterfly)
`include "kyber_butterfly_base.v"

// Graphiti-verified retimed + CSD shift-add butterfly exported from Lean -> Yosys (module kyber_butterfly_opt)
`include "kyber_butterfly_opt.v"

`default_nettype wire

module tb_kyber_butterfly;
  reg         clk = 1'b0;
  reg  [11:0] a   = 12'd0;
  reg  [11:0] b   = 12'd0;
  reg  [11:0] w   = 12'd0;

  wire [11:0] out_u_base, out_v_base;
  wire [11:0] out_u_opt,  out_v_opt;

  kyber_butterfly u_base (
    .clk   (clk),
    .a     (a),
    .b     (b),
    .w     (w),
    .out_u (out_u_base),
    .out_v (out_v_base)
  );

  kyber_butterfly_opt u_opt (
    .clk   (clk),
    .a     (a),
    .b     (b),
    .w     (w),
    .out_u (out_u_opt),
    .out_v (out_v_opt)
  );

  // 2-cycle golden pipeline reference tracking
  reg  [11:0] a_d1 = 12'd0, b_d1 = 12'd0, w_d1 = 12'd0;
  reg  [11:0] a_d2 = 12'd0, b_d2 = 12'd0, w_d2 = 12'd0;

  integer cycles         = 0;
  integer eq_checks      = 0;
  integer spec_checks    = 0;
  integer out_of_range   = 0;
  integer mismatches     = 0;
  integer seed           = 32'h3329_2026;

  reg [11:0] corners [0:10];
  integer ia, ib, iw, k;
  integer prod_mod, exp_u, exp_v;

  task step_and_check(input [11:0] next_a, input [11:0] next_b, input [11:0] next_w);
    begin
      a = next_a;
      b = next_b;
      w = next_w;
      #1;

      // 1. Unconditional bit-for-bit equivalence on EVERY cycle (including cycles 0 and 1
      //    and out-of-range 12-bit inputs 3329..4095)
      eq_checks = eq_checks + 1;
      if ((out_u_base !== out_u_opt) || (out_v_base !== out_v_opt)) begin
        $display("EQ MISMATCH at cycle %0d: base=(%0d,%0d) opt=(%0d,%0d)",
                 cycles, out_u_base, out_v_base, out_u_opt, out_v_opt);
        mismatches = mismatches + 1;
      end

      // 2. Startup cycles 0 and 1 must be exact 0 (both base and opt have barrett(0) = 0)
      if (cycles < 2) begin
        if ((out_u_base !== 12'd0) || (out_v_base !== 12'd0) ||
            (out_u_opt  !== 12'd0) || (out_v_opt  !== 12'd0)) begin
          $display("STARTUP MISMATCH at cycle %0d: base=(%0d,%0d) opt=(%0d,%0d)",
                   cycles, out_u_base, out_v_base, out_u_opt, out_v_opt);
          mismatches = mismatches + 1;
        end
      end else begin
        // 3. ML-KEM / Kyber q = 3329 Cooley-Tukey functional check on canonical inputs
        if ((a_d2 < 12'd3329) && (b_d2 < 12'd3329) && (w_d2 < 12'd3329)) begin
          prod_mod = (w_d2 * b_d2) % 3329;
          exp_u    = (a_d2 + prod_mod) % 3329;
          exp_v    = (a_d2 + 3329 - prod_mod) % 3329;
          spec_checks = spec_checks + 1;
          if ((out_u_base !== exp_u[11:0]) || (out_v_base !== exp_v[11:0]) ||
              (out_u_opt  !== exp_u[11:0]) || (out_v_opt  !== exp_v[11:0])) begin
            $display("SPEC MISMATCH at cycle %0d (a=%0d b=%0d w=%0d): got base=(%0d,%0d) opt=(%0d,%0d), exp=(%0d,%0d)",
                     cycles, a_d2, b_d2, w_d2, out_u_base, out_v_base, out_u_opt, out_v_opt, exp_u, exp_v);
            mismatches = mismatches + 1;
          end
        end else begin
          out_of_range = out_of_range + 1;
        end
      end

      // Rising clock edge advances both DUTs and golden pipeline tracking
      #4 clk = 1'b1;
      a_d2 <= a_d1; b_d2 <= b_d1; w_d2 <= w_d1;
      a_d1 <= a;    b_d1 <= b;    w_d1 <= w;
      #5 clk = 1'b0;
      cycles = cycles + 1;
    end
  endtask

  initial begin
    corners[0]  = 12'd0;
    corners[1]  = 12'd1;
    corners[2]  = 12'd2;
    corners[3]  = 12'd1664;
    corners[4]  = 12'd1665;
    corners[5]  = 12'd3327;
    corners[6]  = 12'd3328;
    corners[7]  = 12'd3329;
    corners[8]  = 12'd3330;
    corners[9]  = 12'd4094;
    corners[10] = 12'd4095;

    // Phase 1: Exhaustive 11 x 11 x 11 = 1,331 corner-case matrix
    for (ia = 0; ia < 11; ia = ia + 1)
      for (ib = 0; ib < 11; ib = ib + 1)
        for (iw = 0; iw < 11; iw = iw + 1)
          step_and_check(corners[ia], corners[ib], corners[iw]);

    // Phase 2: 3,000 random canonical ML-KEM inputs in [0, 3328]
    for (k = 0; k < 3000; k = k + 1)
      step_and_check(({$random(seed)} % 3329), ({$random(seed)} % 3329), ({$random(seed)} % 3329));

    // Phase 3: 2,000 random full-width 12-bit inputs in [0, 4095] (incl. out-of-range >= 3329)
    for (k = 0; k < 2000; k = k + 1)
      step_and_check($random(seed) & 12'hFFF, $random(seed) & 12'hFFF, $random(seed) & 12'hFFF);

    // Phase 4: Flush pipeline (4 cycles)
    for (k = 0; k < 4; k = k + 1)
      step_and_check(12'd0, 12'd0, 12'd0);

    if (mismatches == 0) begin
      $display("PASS: kyber_butterfly_base === kyber_butterfly_opt over %0d cycles (%0d eq checks, %0d ML-KEM mod-3329 spec checks, %0d out-of-range 12-bit checks, 0 mismatches)",
               cycles, eq_checks, spec_checks, out_of_range);
      $finish;
    end else begin
      $display("FAIL: %0d mismatches over %0d cycles", mismatches, cycles);
      $finish_and_return(1);
    end
  end
endmodule
