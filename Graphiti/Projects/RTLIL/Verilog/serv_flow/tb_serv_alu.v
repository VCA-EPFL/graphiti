`timescale 1ns/1ps

// Upstream unmodified olofk/serv ALU (module serv_alu)
`include "../serv/serv_alu.v"

// Graphiti-verified optimized ALU exported from Lean -> Yosys (module serv_alu_opt)
`include "serv_alu_opt.v"

`default_nettype wire

module tb_serv_alu;
  reg        clk       = 1'b0;
  reg        i_en      = 1'b0;
  reg        i_cnt0    = 1'b0;
  reg        i_sub     = 1'b0;
  reg  [1:0] i_bool_op = 2'b00;
  reg        i_cmp_eq  = 1'b0;
  reg        i_cmp_sig = 1'b0;
  reg  [2:0] i_rd_sel  = 3'b000;
  reg        i_rs1     = 1'b0;
  reg        i_op_b    = 1'b0;
  reg        i_buf     = 1'b0;

  wire o_cmp_gold, o_rd_gold;
  wire o_cmp_opt,  o_rd_opt;

  serv_alu u_gold (
    .clk       (clk),
    .i_en      (i_en),
    .i_cnt0    (i_cnt0),
    .o_cmp     (o_cmp_gold),
    .i_sub     (i_sub),
    .i_bool_op (i_bool_op),
    .i_cmp_eq  (i_cmp_eq),
    .i_cmp_sig (i_cmp_sig),
    .i_rd_sel  (i_rd_sel),
    .i_rs1     (i_rs1),
    .i_op_b    (i_op_b),
    .i_buf     (i_buf),
    .o_rd      (o_rd_gold)
  );

  serv_alu_opt u_opt (
    .clk       (clk),
    .i_en      (i_en),
    .i_cnt0    (i_cnt0),
    .o_cmp     (o_cmp_opt),
    .i_sub     (i_sub),
    .i_bool_op (i_bool_op),
    .i_cmp_eq  (i_cmp_eq),
    .i_cmp_sig (i_cmp_sig),
    .i_rd_sel  (i_rd_sel),
    .i_rs1     (i_rs1),
    .i_op_b    (i_op_b),
    .i_buf     (i_buf),
    .o_rd      (o_rd_opt)
  );

  integer mismatches = 0;
  integer cycles     = 0;
  integer seed       = 32'h2026_5E27;

  task step_and_check;
    begin
      #1;
      if ((o_rd_gold !== o_rd_opt) || (o_cmp_gold !== o_cmp_opt)) begin
        $display("MISMATCH at cycle %0d: o_rd gold=%b opt=%b | o_cmp gold=%b opt=%b",
                 cycles, o_rd_gold, o_rd_opt, o_cmp_gold, o_cmp_opt);
        mismatches = mismatches + 1;
      end
      #4 clk = 1'b1;
      #5 clk = 1'b0;
      cycles = cycles + 1;
    end
  endtask

  task run_rv32_addsub(input [31:0] a, input [31:0] b, input sub_op);
    integer k;
    reg [31:0] got_gold, got_opt, exp;
    begin
      // Init carry register: i_en=0 loads add_cy_r <= i_sub
      i_en = 1'b0; i_sub = sub_op; i_cnt0 = 1'b0; i_buf = 1'b0;
      i_rd_sel = 3'b001; i_cmp_eq = 1'b1; i_cmp_sig = 1'b0; i_bool_op = 2'b00;
      i_rs1 = 1'b0; i_op_b = 1'b0;
      step_and_check();

      got_gold = 32'd0;
      got_opt  = 32'd0;
      for (k = 0; k < 32; k = k + 1) begin
        i_en   = 1'b1;
        i_cnt0 = (k == 0);
        i_rs1  = a[k];
        i_op_b = b[k];
        #1;
        got_gold[k] = o_rd_gold;
        got_opt[k]  = o_rd_opt;
        step_and_check();
      end
      exp = sub_op ? (a - b) : (a + b);
      if (got_gold !== exp || got_opt !== exp) begin
        $display("FAIL RV32 %s: a=%h b=%h exp=%h gold=%h opt=%h",
                 sub_op ? "SUB" : "ADD", a, b, exp, got_gold, got_opt);
        mismatches = mismatches + 1;
      end
    end
  endtask

  task run_rv32_cmp(input [31:0] a, input [31:0] b, input eq_op, input sig_op);
    integer k;
    reg cmp_gold, cmp_opt, exp;
    begin
      i_en = 1'b0; i_sub = 1'b1; i_cnt0 = 1'b0; i_buf = 1'b0;
      i_rd_sel = 3'b010; i_cmp_eq = eq_op; i_cmp_sig = sig_op; i_bool_op = 2'b00;
      i_rs1 = 1'b0; i_op_b = 1'b0;
      step_and_check();

      for (k = 0; k < 32; k = k + 1) begin
        i_en   = 1'b1;
        i_cnt0 = (k == 0);
        i_rs1  = a[k];
        i_op_b = b[k];
        #1;
        if (k == 31) begin
          cmp_gold = o_cmp_gold;
          cmp_opt  = o_cmp_opt;
        end
        step_and_check();
      end
      if (eq_op)
        exp = (a == b);
      else if (sig_op)
        exp = ($signed(a) < $signed(b));
      else
        exp = (a < b);
      if (cmp_gold !== exp || cmp_opt !== exp) begin
        $display("FAIL RV32 CMP (eq=%b sig=%b): a=%h b=%h exp=%b gold=%b opt=%b",
                 eq_op, sig_op, a, b, exp, cmp_gold, cmp_opt);
        mismatches = mismatches + 1;
      end
    end
  endtask

  integer i;
  reg [31:0] rnd;

  initial begin
    // Initialize both registers cleanly to known 0/1 states
    i_en = 1'b0; i_sub = 1'b0; i_cnt0 = 1'b1; i_cmp_eq = 1'b1; i_cmp_sig = 1'b0;
    i_rd_sel = 3'b001; i_bool_op = 2'b00; i_rs1 = 1'b0; i_op_b = 1'b0; i_buf = 1'b0;
    step_and_check();
    i_en = 1'b1;
    step_and_check();

    // Directed RV32I 32-bit functional tests (ADD, SUB, EQ, SLT, SLTU)
    run_rv32_addsub(32'h1234_5678, 32'h9abc_def0, 1'b0);
    run_rv32_addsub(32'hffff_ffff, 32'h0000_0001, 1'b0);
    run_rv32_addsub(32'h1234_5678, 32'h9abc_def0, 1'b1);
    run_rv32_addsub(32'hdead_beef, 32'hdead_beef, 1'b1);
    run_rv32_cmp(32'hdead_beef, 32'hdead_beef, 1'b1, 1'b0);
    run_rv32_cmp(32'hdead_beef, 32'hdead_beee, 1'b1, 1'b0);
    run_rv32_cmp(32'h8000_0000, 32'h0000_0001, 1'b0, 1'b1); // signed: -2^31 < 1 => 1
    run_rv32_cmp(32'h8000_0000, 32'h0000_0001, 1'b0, 1'b0); // unsigned: 2^31 < 1 => 0
    run_rv32_cmp(32'hffff_fffe, 32'hffff_ffff, 1'b0, 1'b1); // signed: -2 < -1 => 1
    run_rv32_cmp(32'h0000_0005, 32'h0000_0005, 1'b0, 1'b1); // signed: 5 < 5 => 0

    // 2,000 randomized cycles comparing upstream serv_alu vs Graphiti-optimized serv_alu_opt
    for (i = 0; i < 2000; i = i + 1) begin
      rnd       = $random(seed);
      i_en      = rnd[0];
      i_cnt0    = rnd[1];
      i_sub     = rnd[2];
      i_bool_op = rnd[4:3];
      i_cmp_eq  = rnd[5];
      i_cmp_sig = rnd[6];
      i_rd_sel  = rnd[9:7];
      i_rs1     = rnd[10];
      i_op_b    = rnd[11];
      i_buf     = rnd[12];
      step_and_check();
    end

    if (mismatches == 0) begin
      $display("PASS tb_serv_alu: %0d total cycles (10 directed RV32I ops + 2000 random cycles), 0 mismatches!",
               cycles);
      $finish;
    end else begin
      $display("FAIL tb_serv_alu: %0d mismatches across %0d cycles!", mismatches, cycles);
      $fatal(1);
    end
  end
endmodule
