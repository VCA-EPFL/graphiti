`timescale 1ns/1ps

// Upstream unmodified olofk/serv RV32I CPU (all sub-modules + serv_top)
`include "../serv/serv_aligner.v"
`include "../serv/serv_alu.v"
`include "../serv/serv_bufreg.v"
`include "../serv/serv_bufreg2.v"
`include "../serv/serv_compdec.v"
`include "../serv/serv_csr.v"
`include "../serv/serv_ctrl.v"
`include "../serv/serv_decode.v"
`include "../serv/serv_immdec.v"
`include "../serv/serv_mem_if.v"
`include "../serv/serv_rf_if.v"
`include "../serv/serv_state.v"
`include "../serv/serv_top.v"

// Graphiti-verified optimized flattened serv_top exported from Lean -> Yosys (module serv_top_opt)
`include "serv_top_opt.v"

`default_nettype wire

module tb_serv_top;
  reg         clk         = 1'b0;
  reg         i_rst       = 1'b1;
  reg         i_timer_irq = 1'b0;
  reg         i_rf_ready  = 1'b0;
  reg         i_rdata0    = 1'b0;
  reg         i_rdata1    = 1'b0;
  reg  [31:0] i_ibus_rdt  = 32'h0000_0013; // NOP (ADDI x0, x0, 0)
  reg         i_ibus_ack  = 1'b0;
  reg  [31:0] i_dbus_rdt  = 32'h0000_0000;
  reg         i_dbus_ack  = 1'b0;
  reg         i_ext_ready = 1'b0;
  reg  [31:0] i_ext_rd    = 32'h0000_0000;

  // Gold outputs
  wire        g_rf_rreq, g_rf_wreq, g_wen0, g_wen1, g_wdata0, g_wdata1;
  wire [5:0]  g_wreg0, g_wreg1, g_rreg0, g_rreg1;
  wire [31:0] g_ibus_adr, g_dbus_adr, g_dbus_dat, g_ext_rs1, g_ext_rs2;
  wire        g_ibus_cyc, g_dbus_we, g_dbus_cyc, g_mdu_valid;
  wire [3:0]  g_dbus_sel;
  wire [2:0]  g_ext_funct3;

  // Opt outputs
  wire        o_rf_rreq, o_rf_wreq, o_wen0, o_wen1, o_wdata0, o_wdata1;
  wire [5:0]  o_wreg0, o_wreg1, o_rreg0, o_rreg1;
  wire [31:0] o_ibus_adr, o_dbus_adr, o_dbus_dat, o_ext_rs1, o_ext_rs2;
  wire        o_ibus_cyc, o_dbus_we, o_dbus_cyc, o_mdu_valid;
  wire [3:0]  o_dbus_sel;
  wire [2:0]  o_ext_funct3;

  serv_top u_gold (
    .clk          (clk),
    .i_rst        (i_rst),
    .i_timer_irq  (i_timer_irq),
    .o_rf_rreq    (g_rf_rreq),
    .o_rf_wreq    (g_rf_wreq),
    .i_rf_ready   (i_rf_ready),
    .o_wreg0      (g_wreg0),
    .o_wreg1      (g_wreg1),
    .o_wen0       (g_wen0),
    .o_wen1       (g_wen1),
    .o_wdata0     (g_wdata0),
    .o_wdata1     (g_wdata1),
    .o_rreg0      (g_rreg0),
    .o_rreg1      (g_rreg1),
    .i_rdata0     (i_rdata0),
    .i_rdata1     (i_rdata1),
    .o_ibus_adr   (g_ibus_adr),
    .o_ibus_cyc   (g_ibus_cyc),
    .i_ibus_rdt   (i_ibus_rdt),
    .i_ibus_ack   (i_ibus_ack),
    .o_dbus_adr   (g_dbus_adr),
    .o_dbus_dat   (g_dbus_dat),
    .o_dbus_sel   (g_dbus_sel),
    .o_dbus_we    (g_dbus_we),
    .o_dbus_cyc   (g_dbus_cyc),
    .i_dbus_rdt   (i_dbus_rdt),
    .i_dbus_ack   (i_dbus_ack),
    .o_ext_funct3 (g_ext_funct3),
    .i_ext_ready  (i_ext_ready),
    .i_ext_rd     (i_ext_rd),
    .o_ext_rs1    (g_ext_rs1),
    .o_ext_rs2    (g_ext_rs2),
    .o_mdu_valid  (g_mdu_valid)
  );

  serv_top_opt u_opt (
    .clk          (clk),
    .i_rst        (i_rst),
    .i_timer_irq  (i_timer_irq),
    .o_rf_rreq    (o_rf_rreq),
    .o_rf_wreq    (o_rf_wreq),
    .i_rf_ready   (i_rf_ready),
    .o_wreg0      (o_wreg0),
    .o_wreg1      (o_wreg1),
    .o_wen0       (o_wen0),
    .o_wen1       (o_wen1),
    .o_wdata0     (o_wdata0),
    .o_wdata1     (o_wdata1),
    .o_rreg0      (o_rreg0),
    .o_rreg1      (o_rreg1),
    .i_rdata0     (i_rdata0),
    .i_rdata1     (i_rdata1),
    .o_ibus_adr   (o_ibus_adr),
    .o_ibus_cyc   (o_ibus_cyc),
    .i_ibus_rdt   (i_ibus_rdt),
    .i_ibus_ack   (i_ibus_ack),
    .o_dbus_adr   (o_dbus_adr),
    .o_dbus_dat   (o_dbus_dat),
    .o_dbus_sel   (o_dbus_sel),
    .o_dbus_we    (o_dbus_we),
    .o_dbus_cyc   (o_dbus_cyc),
    .i_dbus_rdt   (i_dbus_rdt),
    .i_dbus_ack   (i_dbus_ack),
    .o_ext_funct3 (o_ext_funct3),
    .i_ext_ready  (i_ext_ready),
    .i_ext_rd     (i_ext_rd),
    .o_ext_rs1    (o_ext_rs1),
    .o_ext_rs2    (o_ext_rs2),
    .o_mdu_valid  (o_mdu_valid)
  );

  // Tiny RV32I instruction ROM exercising ALU (ADDI, ADD, SUB, XOR, OR, AND, SLT, SLTU, BEQ, BLT, SW, LW)
  reg [31:0] rom [0:15];
  integer    mismatches = 0;
  integer    cycles     = 0;
  integer    fetches    = 0;
  integer    seed       = 32'h5E27_C0DE;
  integer    i;
  reg [31:0] rnd;

  task step_and_check;
    begin
      #1;
      if ((g_rf_rreq    !== o_rf_rreq)    ||
          (g_rf_wreq    !== o_rf_wreq)    ||
          (g_wreg0      !== o_wreg0)      ||
          (g_wreg1      !== o_wreg1)      ||
          (g_wen0       !== o_wen0)       ||
          (g_wen1       !== o_wen1)       ||
          (g_wdata0     !== o_wdata0)     ||
          (g_wdata1     !== o_wdata1)     ||
          (g_rreg0      !== o_rreg0)      ||
          (g_rreg1      !== o_rreg1)      ||
          (g_ibus_adr   !== o_ibus_adr)   ||
          (g_ibus_cyc   !== o_ibus_cyc)   ||
          (g_dbus_adr   !== o_dbus_adr)   ||
          (g_dbus_dat   !== o_dbus_dat)   ||
          (g_dbus_sel   !== o_dbus_sel)   ||
          (g_dbus_we    !== o_dbus_we)    ||
          (g_dbus_cyc   !== o_dbus_cyc)   ||
          (g_ext_funct3 !== o_ext_funct3) ||
          (g_ext_rs1    !== o_ext_rs1)    ||
          (g_ext_rs2    !== o_ext_rs2)    ||
          (g_mdu_valid  !== o_mdu_valid)) begin
        $display("MISMATCH at cycle %0d!", cycles);
        $display("  rf_rreq=%b/%b rf_wreq=%b/%b wen0=%b/%b wdata0=%b/%b",
                 g_rf_rreq, o_rf_rreq, g_rf_wreq, o_rf_wreq, g_wen0, o_wen0, g_wdata0, o_wdata0);
        $display("  ibus_adr=%h/%h ibus_cyc=%b/%b dbus_adr=%h/%h dbus_cyc=%b/%b",
                 g_ibus_adr, o_ibus_adr, g_ibus_cyc, o_ibus_cyc, g_dbus_adr, o_dbus_adr, g_dbus_cyc, o_dbus_cyc);
        mismatches = mismatches + 1;
      end
      #4 clk = 1'b1;
      #5 clk = 1'b0;
      cycles = cycles + 1;
    end
  endtask

  initial begin
    rom[0]  = 32'h0050_0093; // addi x1, x0, 5
    rom[1]  = 32'hffd0_0113; // addi x2, x0, -3
    rom[2]  = 32'h0020_81b3; // add  x3, x1, x2
    rom[3]  = 32'h4020_8233; // sub  x4, x1, x2
    rom[4]  = 32'h0020_c2b3; // xor  x5, x1, x2
    rom[5]  = 32'h0020_e333; // or   x6, x1, x2
    rom[6]  = 32'h0020_f3b3; // and  x7, x1, x2
    rom[7]  = 32'h0011_2433; // slt  x8, x2, x1
    rom[8]  = 32'h0011_34b3; // sltu x9, x2, x1
    rom[9]  = 32'h0020_8463; // beq  x1, x2, +8
    rom[10] = 32'h0011_4463; // blt  x2, x1, +8
    rom[11] = 32'h0010_2023; // sw   x1, 0(x0)
    rom[12] = 32'h0000_2503; // lw   x10, 0(x0)
    rom[13] = 32'h0000_0013; // nop
    rom[14] = 32'h0000_0013; // nop
    rom[15] = 32'hfd9f_f06f; // jal  x0, -40 (loop)

    // Hold reset for 4 cycles
    i_rst = 1'b1;
    for (i = 0; i < 4; i = i + 1)
      step_and_check();
    i_rst = 1'b0;

    // 1,500 cycles of live RV32I instruction execution (with realistic Wishbone/RF acks)
    for (i = 0; i < 1500; i = i + 1) begin
      rnd        = $random(seed);
      i_ibus_ack = g_ibus_cyc;
      if (g_ibus_cyc) begin
        i_ibus_rdt = rom[g_ibus_adr[5:2]];
        fetches    = fetches + 1;
      end
      i_dbus_ack  = g_dbus_cyc;
      i_dbus_rdt  = rnd;
      i_rf_ready  = g_rf_rreq | g_rf_wreq;
      i_rdata0    = rnd[0];
      i_rdata1    = rnd[1];
      i_timer_irq = (i == 900);
      i_ext_ready = rnd[2];
      i_ext_rd    = rnd;
      step_and_check();
    end

    // Additional 500 cycles of fully randomized external stimulus
    for (i = 0; i < 500; i = i + 1) begin
      rnd         = $random(seed);
      i_rst       = (i == 250);
      i_timer_irq = rnd[0];
      i_rf_ready  = rnd[1];
      i_rdata0    = rnd[2];
      i_rdata1    = rnd[3];
      i_ibus_ack  = rnd[4];
      i_ibus_rdt  = $random(seed);
      i_dbus_ack  = rnd[5];
      i_dbus_rdt  = $random(seed);
      i_ext_ready = rnd[6];
      i_ext_rd    = $random(seed);
      step_and_check();
    end

    if (mismatches == 0) begin
      $display("PASS tb_serv_top: %0d total cycles (%0d RV32I instruction fetches + 500 random cycles), 0 mismatches across all 21 output ports (173 bits)!",
               cycles, fetches);
      $finish;
    end else begin
      $display("FAIL tb_serv_top: %0d mismatches across %0d cycles!", mismatches, cycles);
      $fatal(1);
    end
  end
endmodule
