/*
 * serv_rf_rtl.v : Minimal synthesizable bit-serial Register File for SERV
 * (pure-RV32I: WITH_CSR=0, W=1, 32 x 32-bit GPRs with hardwired x0 = 0).
 *
 * Protocol timing matches upstream serv_top (WITH_CSR=0, W=1):
 *   - On cycle T with i_rreq = 1 (instruction fetch ack): rreq_r <= 1;
 *     on cycle T+1: o_ready = 1 (gives serv_decode/serv_immdec/serv_alu 1 cycle
 *     to settle i_sub into add_cy_r), and on posedge T+1 bit_idx resets to 0;
 *     on cycles T+2 .. T+33: bit_idx counts 0 .. 31 in lockstep with serv_state.
 *   - On cycle T with i_wreq = 1 (stage-2 entry): o_ready = 1 immediately,
 *     bit_idx resets to 0 on posedge T, and counts 0 .. 31 on T+1 .. T+32.
 *   - Reads are combinational with x0 hardwired to 0; writes are synchronous
 *     single-bit updates at bit_idx, ignoring writes to x0 (port 1 overrides
 *     port 0 if both target the same register on the same cycle).
 */
`default_nettype none
module serv_rf_rtl (
   input  wire       clk,
   input  wire       i_rst,
   input  wire       i_rreq,
   input  wire       i_wreq,
   output wire       o_ready,
   input  wire [4:0] i_wreg0,
   input  wire [4:0] i_wreg1,
   input  wire       i_wen0,
   input  wire       i_wen1,
   input  wire       i_wdata0,
   input  wire       i_wdata1,
   input  wire [4:0] i_rreg0,
   input  wire [4:0] i_rreg1,
   output wire       o_rdata0,
   output wire       o_rdata1
);

   reg [31:0] regs [0:31];
   reg [4:0]  bit_idx;
   reg        rreq_r;

   initial begin
      rreq_r  = 1'b0;
      bit_idx = 5'd0;
   end

   assign o_ready = rreq_r | i_wreq;

   wire we0 = i_wen0 & (i_wreg0 != 5'd0);
   wire we1 = i_wen1 & (i_wreg1 != 5'd0);

   always @(posedge clk) begin
      if (i_rst) begin
         rreq_r  <= 1'b0;
         bit_idx <= 5'd0;
      end else begin
         rreq_r  <= i_rreq;
         bit_idx <= o_ready ? 5'd0 : (bit_idx + 5'd1);
      end

      if (we0)
         regs[i_wreg0][bit_idx] <= i_wdata0;
      if (we1)
         regs[i_wreg1][bit_idx] <= i_wdata1;
   end

   wire [31:0] rshift0 = regs[i_rreg0] >> bit_idx;
   wire [31:0] rshift1 = regs[i_rreg1] >> bit_idx;

   assign o_rdata0 = (i_rreg0 == 5'd0) ? 1'b0 : rshift0[0];
   assign o_rdata1 = (i_rreg1 == 5'd0) ? 1'b0 : rshift1[0];

endmodule
`default_nettype wire
