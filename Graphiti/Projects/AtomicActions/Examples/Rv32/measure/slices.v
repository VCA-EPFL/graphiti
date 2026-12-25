// The parts of an ECP5, for the simulation of the output of map.sh.  Another form of a register is an error.
module LUT4(input A,B,C,D, output Z); parameter [15:0] INIT=0;
  wire [7:0] s3 = D ? INIT[15:8] : INIT[7:0]; wire [3:0] s2 = C ? s3[7:4] : s3[3:0]; wire [1:0] s1 = B ? s2[3:2] : s2[1:0]; assign Z = A ? s1[1] : s1[0];
endmodule
module PFUMX(input ALUT,BLUT,C0, output Z); assign Z = C0?ALUT:BLUT; endmodule
module L6MUX21(input D0,D1,SD, output Z); assign Z = SD?D1:D0; endmodule
module TRELLIS_FF(input CLK,DI,LSR,CE, output reg Q); parameter GSR="", CEMUX="1", CLKMUX="CLK", LSRMUX="LSR", REGSET="RESET", SRMODE="LSR_OVER_CE";
  localparam INIT = REGSET == "SET"; initial Q = INIT;
  wire on; generate if (CEMUX == "CE") assign on = CE; else if (CEMUX == "INV") assign on = ~CE; else if (CEMUX == "1") assign on = 1; else $error("unknown form of a register"); endgenerate
  generate if (SRMODE != "LSR_OVER_CE" || LSRMUX != "LSR" || CLKMUX != "CLK") $error("unknown form of a register"); endgenerate
  always @(posedge CLK) if (LSR) Q <= INIT; else if (on) Q <= DI;
endmodule
module TRELLIS_DPR16X4(input [3:0] DI,WAD,RAD, input WRE,WCK, output [3:0] DO); parameter WCKMUX="WCK", WREMUX="WRE"; parameter [63:0] INITVAL=0;
  reg [3:0] mem[15:0]; integer i; initial for (i=0; i<16; i=i+1) mem[i] = INITVAL[4*i +: 4];
  always @(posedge WCK) if (WRE) mem[WAD] <= DI;
  assign DO = mem[RAD];
endmodule
module CCU2C(input CIN,A0,B0,C0,D0,A1,B1,C1,D1, output S0,S1,COUT); parameter [15:0] INIT0=0, INIT1=0; parameter INJECT1_0="NO", INJECT1_1="NO";
  wire p0, p1, g0, g1, c;
  LUT4 #(.INIT(INIT0)) l0(.A(A0),.B(B0),.C(C0),.D(D0),.Z(p0)); LUT4 #(.INIT({4{INIT0[3:0]}})) k0(.A(A0),.B(B0),.C(1'b0),.D(1'b0),.Z(g0));
  LUT4 #(.INIT(INIT1)) l1(.A(A1),.B(B1),.C(C1),.D(D1),.Z(p1)); LUT4 #(.INIT({4{INIT1[3:0]}})) k1(.A(A1),.B(B1),.C(1'b0),.D(1'b0),.Z(g1));
  assign S0 = p0 ^ CIN, c = p0 ? CIN : g0, S1 = p1 ^ c, COUT = p1 ? c : g1;
endmodule
