/*
 * tb_serv_rv32i_rf.v : Live end-to-end RV32I testbench wiring unmodified
 * upstream serv_top (WITH_CSR=0, COMPRESSED=0, MDU=0) directly to serv_rf_rtl
 * and a Wishbone RAM. Exercises ALL RV32I instruction categories.
 */
`timescale 1ns/1ps
`default_nettype none

module tb_serv_rv32i_rf;

   reg clk = 1'b0;
   reg rst = 1'b1;
   always #5 clk = ~clk;

   // RF wires between serv_top and serv_rf_rtl
   wire       rf_rreq;
   wire       rf_wreq;
   wire       rf_ready;
   wire [4:0] rf_wreg0;
   wire [4:0] rf_wreg1;
   wire       rf_wen0;
   wire       rf_wen1;
   wire       rf_wdata0;
   wire       rf_wdata1;
   wire [4:0] rf_rreg0;
   wire [4:0] rf_rreg1;
   wire       rf_rdata0;
   wire       rf_rdata1;

   // Instruction and data Wishbone buses
   wire [31:0] ibus_adr;
   wire        ibus_cyc;
   reg  [31:0] ibus_rdt = 32'd0;
   reg         ibus_ack = 1'b0;

   wire [31:0] dbus_adr;
   wire [31:0] dbus_dat;
   wire [3:0]  dbus_sel;
   wire        dbus_we;
   wire        dbus_cyc;
   reg  [31:0] dbus_rdt = 32'd0;
   reg         dbus_ack = 1'b0;

   wire [2:0]  ext_funct3;
   wire [31:0] ext_rs1;
   wire [31:0] ext_rs2;
   wire        mdu_valid;

   // Unmodified upstream serv_top (pure RV32I: WITH_CSR=0, COMPRESSED=0, MDU=0)
   serv_top #(
      .WITH_CSR       (0),
      .W              (1),
      .PRE_REGISTER   (1),
      .RESET_STRATEGY ("MINI"),
      .RESET_PC       (32'h0000_0000),
      .DEBUG          (1'b0),
      .MDU            (1'b0),
      .COMPRESSED     (1'b0),
      .ALIGN          (1'b0)
   ) dut_cpu (
      .clk          (clk),
      .i_rst        (rst),
      .i_timer_irq  (1'b0),

      .o_rf_rreq    (rf_rreq),
      .o_rf_wreq    (rf_wreq),
      .i_rf_ready   (rf_ready),
      .o_wreg0      (rf_wreg0),
      .o_wreg1      (rf_wreg1),
      .o_wen0       (rf_wen0),
      .o_wen1       (rf_wen1),
      .o_wdata0     (rf_wdata0),
      .o_wdata1     (rf_wdata1),
      .o_rreg0      (rf_rreg0),
      .o_rreg1      (rf_rreg1),
      .i_rdata0     (rf_rdata0),
      .i_rdata1     (rf_rdata1),

      .o_ibus_adr   (ibus_adr),
      .o_ibus_cyc   (ibus_cyc),
      .i_ibus_rdt   (ibus_rdt),
      .i_ibus_ack   (ibus_ack),

      .o_dbus_adr   (dbus_adr),
      .o_dbus_dat   (dbus_dat),
      .o_dbus_sel   (dbus_sel),
      .o_dbus_we    (dbus_we),
      .o_dbus_cyc   (dbus_cyc),
      .i_dbus_rdt   (dbus_rdt),
      .i_dbus_ack   (dbus_ack),

      .o_ext_funct3 (ext_funct3),
      .i_ext_ready  (1'b0),
      .i_ext_rd     (32'd0),
      .o_ext_rs1    (ext_rs1),
      .o_ext_rs2    (ext_rs2),
      .o_mdu_valid  (mdu_valid)
   );

   // Our synthesizable RTL Register File
   serv_rf_rtl dut_rf (
      .clk      (clk),
      .i_rst    (rst),
      .i_rreq   (rf_rreq),
      .i_wreq   (rf_wreq),
      .o_ready  (rf_ready),
      .i_wreg0  (rf_wreg0),
      .i_wreg1  (rf_wreg1),
      .i_wen0   (rf_wen0),
      .i_wen1   (rf_wen1),
      .i_wdata0 (rf_wdata0),
      .i_wdata1 (rf_wdata1),
      .i_rreg0  (rf_rreg0),
      .i_rreg1  (rf_rreg1),
      .o_rdata0 (rf_rdata0),
      .o_rdata1 (rf_rdata1)
   );

   // 1024-word (4 KB) instruction memory and 1024-word (4 KB) data memory
   reg [31:0] imem [0:1023];
   reg [31:0] dmem [0:1023];

   reg        done_flag = 1'b0;
   integer    cycle_cnt = 0;

   always @(posedge clk) begin
      if (rst) begin
         ibus_ack  <= 1'b0;
         ibus_rdt  <= 32'd0;
         dbus_ack  <= 1'b0;
         dbus_rdt  <= 32'd0;
         done_flag <= 1'b0;
         cycle_cnt <= 0;
      end else begin
         cycle_cnt <= cycle_cnt + 1;

         // Instruction bus (1-cycle Wishbone slave)
         ibus_ack <= ibus_cyc & !ibus_ack;
         if (ibus_cyc & !ibus_ack)
            ibus_rdt <= imem[ibus_adr[11:2]];

         // Data bus (1-cycle Wishbone slave with byte enables)
         dbus_ack <= dbus_cyc & !dbus_ack;
         if (dbus_cyc & !dbus_ack) begin
            if (dbus_we) begin
               if (dbus_adr == 32'h0000_0200) begin
                  done_flag <= 1'b1;
               end else begin
                  if (dbus_sel[0]) dmem[dbus_adr[11:2]][7:0]   <= dbus_dat[7:0];
                  if (dbus_sel[1]) dmem[dbus_adr[11:2]][15:8]  <= dbus_dat[15:8];
                  if (dbus_sel[2]) dmem[dbus_adr[11:2]][23:16] <= dbus_dat[23:16];
                  if (dbus_sel[3]) dmem[dbus_adr[11:2]][31:24] <= dbus_dat[31:24];
               end
            end else begin
               dbus_rdt <= dmem[dbus_adr[11:2]];
            end
         end
      end
   end

   // RV32I instruction encoder helpers
   function [31:0] enc_r(input [6:0] f7, input [4:0] rs2, input [4:0] rs1, input [2:0] f3, input [4:0] rd, input [6:0] op);
      enc_r = {f7, rs2, rs1, f3, rd, op};
   endfunction

   function [31:0] enc_i(input signed [11:0] imm, input [4:0] rs1, input [2:0] f3, input [4:0] rd, input [6:0] op);
      enc_i = {imm[11:0], rs1, f3, rd, op};
   endfunction

   function [31:0] enc_s(input signed [11:0] imm, input [4:0] rs2, input [4:0] rs1, input [2:0] f3, input [6:0] op);
      enc_s = {imm[11:5], rs2, rs1, f3, imm[4:0], op};
   endfunction

   function [31:0] enc_b(input signed [12:0] imm, input [4:0] rs2, input [4:0] rs1, input [2:0] f3, input [6:0] op);
      enc_b = {imm[12], imm[10:5], rs2, rs1, f3, imm[4:1], imm[11], op};
   endfunction

   function [31:0] enc_u(input [19:0] imm20, input [4:0] rd, input [6:0] op);
      enc_u = {imm20, rd, op};
   endfunction

   function [31:0] enc_j(input signed [20:0] imm, input [4:0] rd, input [6:0] op);
      enc_j = {imm[20], imm[10:1], imm[11], imm[19:12], rd, op};
   endfunction

   localparam [6:0] OP_LUI    = 7'b0110111;
   localparam [6:0] OP_AUIPC  = 7'b0010111;
   localparam [6:0] OP_JAL    = 7'b1101111;
   localparam [6:0] OP_JALR   = 7'b1100111;
   localparam [6:0] OP_BRANCH = 7'b1100011;
   localparam [6:0] OP_LOAD   = 7'b0000011;
   localparam [6:0] OP_STORE  = 7'b0100011;
   localparam [6:0] OP_IMM    = 7'b0010011;
   localparam [6:0] OP_REG    = 7'b0110011;

   integer k;
   integer pc_idx;
   integer errors;

   task emit(input [31:0] insn);
      begin
         imem[pc_idx] = insn;
         pc_idx = pc_idx + 1;
      end
   endtask

   task check_word(input [31:0] byte_addr, input [31:0] expected, input [255:0] label);
      reg [31:0] got;
      begin
         got = dmem[byte_addr[11:2]];
         if (got !== expected) begin
            $display("FAIL [%0s] @ 0x%08x: expected 0x%08x, got 0x%08x", label, byte_addr, expected, got);
            errors = errors + 1;
         end else begin
            $display("PASS [%0s] @ 0x%08x == 0x%08x", label, byte_addr, got);
         end
      end
   endtask

   integer target_jal_pc;
   integer target_jalr_pc;
   integer after_jal_pc;
   integer after_jalr_pc;
   integer auipc_pc;

   initial begin
      for (k = 0; k < 1024; k = k + 1) begin
         imem[k] = 32'h0000_0013; // NOP (ADDI x0, x0, 0)
         dmem[k] = 32'h0000_0000;
      end

      pc_idx = 0;
      errors = 0;

      // Base pointer x20 = 0x100 (result array in dmem)
      // Scratch pointer x21 = 0x180 (load/store test area)
      emit(enc_i(12'h100, 5'd0, 3'b000, 5'd20, OP_IMM));   // ADDI x20, x0, 0x100
      emit(enc_i(12'h180, 5'd0, 3'b000, 5'd21, OP_IMM));   // ADDI x21, x0, 0x180

      // --- 1. ADDI, ADD, SUB, rd==rs1, back-to-back SUB/ADD ---
      emit(enc_i(12'd15,  5'd0, 3'b000, 5'd1, OP_IMM));    // x1 = 15
      emit(enc_i(-12'd4,  5'd0, 3'b000, 5'd2, OP_IMM));    // x2 = -4 (0xFFFF_FFFC)
      emit(enc_i(12'd10,  5'd1, 3'b000, 5'd1, OP_IMM));    // x1 = x1 + 10 = 25 (rd == rs1!)
      emit(enc_r(7'b0000000, 5'd2, 5'd1, 3'b000, 5'd3, OP_REG)); // ADD x3 = 25 + (-4) = 21
      emit(enc_r(7'b0100000, 5'd2, 5'd1, 3'b000, 5'd4, OP_REG)); // SUB x4 = 25 - (-4) = 29
      emit(enc_r(7'b0000000, 5'd4, 5'd3, 3'b000, 5'd5, OP_REG)); // ADD x5 = 21 + 29 = 50 (ADD right after SUB!)
      emit(enc_r(7'b0100000, 5'd3, 5'd4, 3'b000, 5'd6, OP_REG)); // SUB x6 = 29 - 21 = 8  (SUB right after ADD!)
      emit(enc_s(12'd0,  5'd1, 5'd20, 3'b010, OP_STORE));  // [0x100] = 25
      emit(enc_s(12'd4,  5'd3, 5'd20, 3'b010, OP_STORE));  // [0x104] = 21
      emit(enc_s(12'd8,  5'd4, 5'd20, 3'b010, OP_STORE));  // [0x108] = 29
      emit(enc_s(12'd12, 5'd5, 5'd20, 3'b010, OP_STORE));  // [0x10C] = 50
      emit(enc_s(12'd16, 5'd6, 5'd20, 3'b010, OP_STORE));  // [0x110] = 8

      // --- 2. SLT, SLTU, SLTI, SLTIU ---
      // x2 = -4 (0xFFFF_FFFC), x1 = 25 (0x0000_0019)
      emit(enc_r(7'b0000000, 5'd1, 5'd2, 3'b010, 5'd7, OP_REG));  // SLT  x7  = (-4 <s 25) = 1
      emit(enc_r(7'b0000000, 5'd1, 5'd2, 3'b011, 5'd8, OP_REG));  // SLTU x8  = (0xFFFFFFFC <u 25) = 0
      emit(enc_r(7'b0000000, 5'd2, 5'd1, 3'b011, 5'd9, OP_REG));  // SLTU x9  = (25 <u 0xFFFFFFFC) = 1
      emit(enc_i(12'd20,     5'd1, 3'b010, 5'd10, OP_IMM));       // SLTI x10 = (25 <s 20) = 0
      emit(enc_i(12'd30,     5'd1, 3'b011, 5'd11, OP_IMM));       // SLTIU x11 = (25 <u 30) = 1
      // Pack results into x12 = (x7<<0) | (x8<<1) | (x9<<2) | (x10<<3) | (x11<<4) = 0b10101 = 0x15
      emit(enc_r(7'b0000000, 5'd8,  5'd8,  3'b000, 5'd8,  OP_REG)); // x8*2 = 0
      emit(enc_i(12'd2,      5'd9,  3'b001, 5'd9,  OP_IMM));        // SLLI x9, x9, 2 (= 4)
      emit(enc_i(12'd3,      5'd10, 3'b001, 5'd10, OP_IMM));        // SLLI x10, x10, 3 (= 0)
      emit(enc_i(12'd4,      5'd11, 3'b001, 5'd11, OP_IMM));        // SLLI x11, x11, 4 (= 16)
      emit(enc_r(7'b0000000, 5'd8,  5'd7,  3'b110, 5'd12, OP_REG)); // OR
      emit(enc_r(7'b0000000, 5'd9,  5'd12, 3'b110, 5'd12, OP_REG)); // OR
      emit(enc_r(7'b0000000, 5'd10, 5'd12, 3'b110, 5'd12, OP_REG)); // OR
      emit(enc_r(7'b0000000, 5'd11, 5'd12, 3'b110, 5'd12, OP_REG)); // OR -> 0x15
      emit(enc_s(12'd20, 5'd12, 5'd20, 3'b010, OP_STORE));          // [0x114] = 0x15

      // --- 3. XOR, XORI, OR, ORI, AND, ANDI ---
      emit(enc_u(20'hA5A5A, 5'd13, OP_LUI));                        // LUI x13 = 0xA5A5A000
      emit(enc_i(12'h3C5,   5'd13, 3'b110, 5'd13, OP_IMM));         // ORI x13 = 0xA5A5A3C5
      emit(enc_i(12'h0FF,   5'd13, 3'b100, 5'd14, OP_IMM));         // XORI x14 = 0xA5A5A33A
      emit(enc_i(12'h5A5,   5'd13, 3'b111, 5'd15, OP_IMM));         // ANDI x15 = 0x00000185
      emit(enc_r(7'b0000000, 5'd14, 5'd13, 3'b100, 5'd16, OP_REG)); // XOR x16 = 0x000000FF
      emit(enc_r(7'b0000000, 5'd15, 5'd16, 3'b110, 5'd17, OP_REG)); // OR  x17 = 0x000001FF
      emit(enc_r(7'b0000000, 5'd14, 5'd13, 3'b111, 5'd18, OP_REG)); // AND x18 = 0xA5A5A300
      emit(enc_s(12'd24, 5'd13, 5'd20, 3'b010, OP_STORE));          // [0x118] = 0xA5A5A3C5
      emit(enc_s(12'd28, 5'd14, 5'd20, 3'b010, OP_STORE));          // [0x11C] = 0xA5A5A33A
      emit(enc_s(12'd32, 5'd15, 5'd20, 3'b010, OP_STORE));          // [0x120] = 0x00000185
      emit(enc_s(12'd36, 5'd16, 5'd20, 3'b010, OP_STORE));          // [0x124] = 0x000000FF
      emit(enc_s(12'd40, 5'd17, 5'd20, 3'b010, OP_STORE));          // [0x128] = 0x000001FF
      emit(enc_s(12'd44, 5'd18, 5'd20, 3'b010, OP_STORE));          // [0x12C] = 0xA5A5A300

      // --- 4. SLL, SLLI, SRL, SRLI, SRA, SRAI (including shamt=0 and negative MSB) ---
      // x13 = 0xA5A5A3C5 (MSB=1)
      emit(enc_i(12'd4, 5'd0,  3'b000, 5'd19, OP_IMM));             // x19 = 4
      emit(enc_r(7'b0000000, 5'd19, 5'd13, 3'b001, 5'd7,  OP_REG)); // SLL  x7  = 0x5A5A3C50
      emit(enc_r(7'b0000000, 5'd19, 5'd13, 3'b101, 5'd8,  OP_REG)); // SRL  x8  = 0x0A5A5A3C
      emit(enc_r(7'b0100000, 5'd19, 5'd13, 3'b101, 5'd9,  OP_REG)); // SRA  x9  = 0xFA5A5A3C
      emit(enc_i(12'd0,      5'd13, 3'b101, 5'd10, OP_IMM));        // SRLI x10 = 0xA5A5A3C5 (shamt=0!)
      emit(enc_i(12'h408,    5'd13, 3'b101, 5'd11, OP_IMM));        // SRAI x11 = 0xFFA5A5A3 (shamt=8)
      emit(enc_i(12'd8,      5'd13, 3'b101, 5'd12, OP_IMM));        // SRLI x12 = 0x00A5A5A3 (shamt=8)
      emit(enc_s(12'd48, 5'd7,  5'd20, 3'b010, OP_STORE));          // [0x130] = 0x5A5A3C50
      emit(enc_s(12'd52, 5'd8,  5'd20, 3'b010, OP_STORE));          // [0x134] = 0x0A5A5A3C
      emit(enc_s(12'd56, 5'd9,  5'd20, 3'b010, OP_STORE));          // [0x138] = 0xFA5A5A3C
      emit(enc_s(12'd60, 5'd10, 5'd20, 3'b010, OP_STORE));          // [0x13C] = 0xA5A5A3C5
      emit(enc_s(12'd64, 5'd11, 5'd20, 3'b010, OP_STORE));          // [0x140] = 0xFFA5A5A3
      emit(enc_s(12'd68, 5'd12, 5'd20, 3'b010, OP_STORE));          // [0x144] = 0x00A5A5A3

      // --- 5. AUIPC ---
      auipc_pc = pc_idx * 4;
      emit(enc_u(20'h00012, 5'd7, OP_AUIPC));                       // AUIPC x7 = auipc_pc + 0x12000
      emit(enc_s(12'd72, 5'd7, 5'd20, 3'b010, OP_STORE));           // [0x148] = auipc_pc + 0x12000

      // --- 6. Branches: BEQ, BNE, BLT, BGE, BLTU, BGEU (taken & not-taken) ---
      // x22 accumulates a bitmask of passed branch checks (expected: 0x3F = 6 bits)
      emit(enc_i(12'd0,  5'd0, 3'b000, 5'd22, OP_IMM));             // x22 = 0
      // x1 = 25, x2 = -4 (0xFFFFFFFC)
      // (a) BEQ not taken (x1 == x2), then BEQ taken (x1 == x1) -> bit 0
      emit(enc_b(13'd8,  5'd2, 5'd1, 3'b000, OP_BRANCH));           // BEQ x1, x2, +8 (NOT taken)
      emit(enc_b(13'd8,  5'd1, 5'd1, 3'b000, OP_BRANCH));           // BEQ x1, x1, +8 (TAKEN -> skips poison)
      emit(enc_i(12'h700, 5'd22, 3'b110, 5'd22, OP_IMM));           // poison
      emit(enc_i(12'h001, 5'd22, 3'b110, 5'd22, OP_IMM));           // x22 |= 1
      // (b) BNE not taken (x1 != x1), then BNE taken (x1 != x2) -> bit 1
      emit(enc_b(13'd8,  5'd1, 5'd1, 3'b001, OP_BRANCH));           // BNE x1, x1, +8 (NOT taken)
      emit(enc_b(13'd8,  5'd2, 5'd1, 3'b001, OP_BRANCH));           // BNE x1, x2, +8 (TAKEN)
      emit(enc_i(12'h700, 5'd22, 3'b110, 5'd22, OP_IMM));           // poison
      emit(enc_i(12'h002, 5'd22, 3'b110, 5'd22, OP_IMM));           // x22 |= 2
      // (c) BLT not taken (25 <s -4), then BLT taken (-4 <s 25) -> bit 2
      emit(enc_b(13'd8,  5'd2, 5'd1, 3'b100, OP_BRANCH));           // BLT x1, x2, +8 (NOT taken)
      emit(enc_b(13'd8,  5'd1, 5'd2, 3'b100, OP_BRANCH));           // BLT x2, x1, +8 (TAKEN)
      emit(enc_i(12'h700, 5'd22, 3'b110, 5'd22, OP_IMM));           // poison
      emit(enc_i(12'h004, 5'd22, 3'b110, 5'd22, OP_IMM));           // x22 |= 4
      // (d) BGE not taken (-4 >=s 25), then BGE taken (25 >=s -4) -> bit 3
      emit(enc_b(13'd8,  5'd1, 5'd2, 3'b101, OP_BRANCH));           // BGE x2, x1, +8 (NOT taken)
      emit(enc_b(13'd8,  5'd2, 5'd1, 3'b101, OP_BRANCH));           // BGE x1, x2, +8 (TAKEN)
      emit(enc_i(12'h700, 5'd22, 3'b110, 5'd22, OP_IMM));           // poison
      emit(enc_i(12'h008, 5'd22, 3'b110, 5'd22, OP_IMM));           // x22 |= 8
      // (e) BLTU not taken (0xFFFFFFFC <u 25), then BLTU taken (25 <u 0xFFFFFFFC) -> bit 4
      emit(enc_b(13'd8,  5'd1, 5'd2, 3'b110, OP_BRANCH));           // BLTU x2, x1, +8 (NOT taken)
      emit(enc_b(13'd8,  5'd2, 5'd1, 3'b110, OP_BRANCH));           // BLTU x1, x2, +8 (TAKEN)
      emit(enc_i(12'h700, 5'd22, 3'b110, 5'd22, OP_IMM));           // poison
      emit(enc_i(12'h010, 5'd22, 3'b110, 5'd22, OP_IMM));           // x22 |= 0x10
      // (f) BGEU not taken (25 >=u 0xFFFFFFFC), then BGEU taken (0xFFFFFFFC >=u 25) -> bit 5
      emit(enc_b(13'd8,  5'd2, 5'd1, 3'b111, OP_BRANCH));           // BGEU x1, x2, +8 (NOT taken)
      emit(enc_b(13'd8,  5'd1, 5'd2, 3'b111, OP_BRANCH));           // BGEU x2, x1, +8 (TAKEN)
      emit(enc_i(12'h700, 5'd22, 3'b110, 5'd22, OP_IMM));           // poison
      emit(enc_i(12'h020, 5'd22, 3'b110, 5'd22, OP_IMM));           // x22 |= 0x20
      emit(enc_s(12'd76, 5'd22, 5'd20, 3'b010, OP_STORE));          // [0x14C] = 0x3F

      // --- 7. JAL & JALR (check return address + jump + JALR LSB clearing) ---
      after_jal_pc = (pc_idx + 1) * 4;
      emit(enc_j(21'd8, 5'd23, OP_JAL));                            // JAL x23, +8 (skips next insn)
      emit(enc_i(12'h777, 5'd23, 3'b000, 5'd23, OP_IMM));           // skipped!
      emit(enc_s(12'd80, 5'd23, 5'd20, 3'b010, OP_STORE));          // [0x150] = after_jal_pc

      // JALR: target = (pc_after_jalr + 4) | 1 to verify LSB clearing!
      target_jalr_pc = (pc_idx + 3) * 4;
      after_jalr_pc  = (pc_idx + 2) * 4;
      emit(enc_i(target_jalr_pc + 1, 5'd0, 3'b000, 5'd24, OP_IMM)); // x24 = target_jalr_pc | 1
      emit(enc_i(12'd0, 5'd24, 3'b000, 5'd25, OP_JALR));            // JALR x25, x24, 0
      emit(enc_i(12'h777, 5'd25, 3'b000, 5'd25, OP_IMM));           // skipped!
      emit(enc_s(12'd84, 5'd25, 5'd20, 3'b010, OP_STORE));          // [0x154] = after_jalr_pc

      // --- 8. SW, SH, SB, LW, LH, LB, LHU, LBU ---
      // Write 0x89AB_CDEF to [0x180] via SW, then overwrite bytes/halfwords with SB/SH
      emit(enc_u(20'h89ABD, 5'd7, OP_LUI));                         // 0x89ABD000
      emit(enc_i(-12'h211,  5'd7, 3'b000, 5'd7, OP_IMM));           // 0x89ABD000 - 0x211 = 0x89ABCDEF
      emit(enc_s(12'd0, 5'd7, 5'd21, 3'b010, OP_STORE));            // SW [0x180] = 0x89ABCDEF
      emit(enc_i(12'h05A, 5'd0, 3'b000, 5'd8, OP_IMM));             // x8 = 0x5A
      emit(enc_s(12'd1, 5'd8, 5'd21, 3'b000, OP_STORE));            // SB [0x181] = 0x5A -> 0x89AB5AEF
      emit(enc_i(12'h712, 5'd0, 3'b000, 5'd9, OP_IMM));             // x9 = 0x0712 (wait: let's set 0x8123)
      emit(enc_u(20'h00008, 5'd9, OP_LUI));                         // 0x00008000
      emit(enc_i(12'h123, 5'd9, 3'b110, 5'd9, OP_IMM));             // x9 = 0x00008123
      emit(enc_s(12'd2, 5'd9, 5'd21, 3'b001, OP_STORE));            // SH [0x182] = 0x8123 -> 0x81235AEF

      emit(enc_i(12'd0, 5'd21, 3'b010, 5'd10, OP_LOAD));            // LW  x10 = 0x81235AEF
      emit(enc_i(12'd2, 5'd21, 3'b001, 5'd11, OP_LOAD));            // LH  x11 = 0xFFFF8123 (sign-ext)
      emit(enc_i(12'd2, 5'd21, 3'b101, 5'd12, OP_LOAD));            // LHU x12 = 0x00008123 (zero-ext)
      emit(enc_i(12'd0, 5'd21, 3'b000, 5'd13, OP_LOAD));            // LB  x13 = 0xFFFFFFEF (sign-ext)
      emit(enc_i(12'd0, 5'd21, 3'b100, 5'd14, OP_LOAD));            // LBU x14 = 0x000000EF (zero-ext)
      emit(enc_i(12'd1, 5'd21, 3'b000, 5'd15, OP_LOAD));            // LB  x15 = 0x0000005A (pos byte)
      emit(enc_s(12'd88,  5'd10, 5'd20, 3'b010, OP_STORE));         // [0x158] = 0x81235AEF
      emit(enc_s(12'd92,  5'd11, 5'd20, 3'b010, OP_STORE));         // [0x15C] = 0xFFFF8123
      emit(enc_s(12'd96,  5'd12, 5'd20, 3'b010, OP_STORE));         // [0x160] = 0x00008123
      emit(enc_s(12'd100, 5'd13, 5'd20, 3'b010, OP_STORE));         // [0x164] = 0xFFFFFFEF
      emit(enc_s(12'd104, 5'd14, 5'd20, 3'b010, OP_STORE));         // [0x168] = 0x000000EF
      emit(enc_s(12'd108, 5'd15, 5'd20, 3'b010, OP_STORE));         // [0x16C] = 0x0000005A

      // --- 9. Writes to x0 MUST be ignored (x0 stays 0) ---
      emit(enc_i(12'h555, 5'd0, 3'b000, 5'd0, OP_IMM));             // ADDI x0, x0, 0x555
      emit(enc_u(20'hABCDE, 5'd0, OP_LUI));                         // LUI  x0, 0xABCDE
      emit(enc_r(7'b0000000, 5'd10, 5'd11, 3'b000, 5'd0, OP_REG));  // ADD  x0, x11, x10
      emit(enc_r(7'b0000000, 5'd0,  5'd0,  3'b000, 5'd28, OP_REG)); // ADD  x28, x0, x0 (must be 0)
      emit(enc_i(12'd7,      5'd0,  3'b000, 5'd29, OP_IMM));        // ADDI x29, x0, 7  (must be 7)
      emit(enc_s(12'd112, 5'd28, 5'd20, 3'b010, OP_STORE));         // [0x170] = 0x00000000
      emit(enc_s(12'd116, 5'd29, 5'd20, 3'b010, OP_STORE));         // [0x174] = 0x00000007

      // --- 10. Signal completion via store to 0x200 ---
      emit(enc_i(12'h200, 5'd0, 3'b000, 5'd30, OP_IMM));            // x30 = 0x200
      emit(enc_s(12'd0,   5'd29, 5'd30, 3'b010, OP_STORE));         // SW [0x200] = 7 (done!)
      emit(enc_j(21'd0,   5'd0, OP_JAL));                           // spin forever

      $display("Loaded %0d RV32I instructions (auipc_pc=0x%0x, after_jal=0x%0x, after_jalr=0x%0x)",
               pc_idx, auipc_pc, after_jal_pc, after_jalr_pc);

      // Hold reset for 4 cycles
      rst = 1'b1;
      repeat (4) @(posedge clk);
      rst = 1'b0;

      // Run until completion or timeout
      while (!done_flag && cycle_cnt < 20000) begin
         @(posedge clk);
      end

      if (!done_flag) begin
         $display("TIMEOUT after %0d cycles! ibus_adr=0x%08x", cycle_cnt, ibus_adr);
         $fatal(1);
      end

      $display("Program finished in %0d cycles!", cycle_cnt);

      // Verify ALL 30 architectural result words
      check_word(32'h100, 32'd25,             "ADDI_inplace");
      check_word(32'h104, 32'd21,             "ADD_neg");
      check_word(32'h108, 32'd29,             "SUB_neg");
      check_word(32'h10C, 32'd50,             "ADD_after_SUB");
      check_word(32'h110, 32'd8,              "SUB_after_ADD");
      check_word(32'h114, 32'h0000_0015,      "SLT_SLTU_SLTI_SLTIU");
      check_word(32'h118, 32'hA5A5_A3C5,      "LUI_ORI");
      check_word(32'h11C, 32'hA5A5_A33A,      "XORI");
      check_word(32'h120, 32'h0000_0185,      "ANDI");
      check_word(32'h124, 32'h0000_00FF,      "XOR");
      check_word(32'h128, 32'h0000_01FF,      "OR");
      check_word(32'h12C, 32'hA5A5_A300,      "AND");
      check_word(32'h130, 32'h5A5A_3C50,      "SLL");
      check_word(32'h134, 32'h0A5A_5A3C,      "SRL");
      check_word(32'h138, 32'hFA5A_5A3C,      "SRA");
      check_word(32'h13C, 32'hA5A5_A3C5,      "SRLI_shamt0");
      check_word(32'h140, 32'hFFA5_A5A3,      "SRAI_8");
      check_word(32'h144, 32'h00A5_A5A3,      "SRLI_8");
      check_word(32'h148, auipc_pc + 32'h12000, "AUIPC");
      check_word(32'h14C, 32'h0000_003F,      "BRANCH_ALL_6");
      check_word(32'h150, after_jal_pc,       "JAL_link");
      check_word(32'h154, after_jalr_pc,      "JALR_link");
      check_word(32'h158, 32'h8123_5AEF,      "SW_SB_SH_LW");
      check_word(32'h15C, 32'hFFFF_8123,      "LH_signext");
      check_word(32'h160, 32'h0000_8123,      "LHU_zeroext");
      check_word(32'h164, 32'hFFFF_FFEF,      "LB_neg_signext");
      check_word(32'h168, 32'h0000_00EF,      "LBU_zeroext");
      check_word(32'h16C, 32'h0000_005A,      "LB_pos");
      check_word(32'h170, 32'h0000_0000,      "X0_hardwired_0");
      check_word(32'h174, 32'h0000_0007,      "X0_plus_7");

      if (errors != 0) begin
         $display("FAILED with %0d errors!", errors);
         $fatal(1);
      end else begin
         $display("ALL 30 RV32I CHECKS PASSED (0 errors)!");
         $finish;
      end
   end

endmodule
`default_nettype wire
