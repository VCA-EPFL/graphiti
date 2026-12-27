// The two forms of the block memory of the ECP5 that a chip uses, for simulation: what ../../../Ecp5/Blocks.lean says.
// The library of Yosys has no model of this part.
module DP16KD(input DIA0, DIA1, DIA2, DIA3, DIA4, DIA5, DIA6, DIA7, DIA8, DIA9, DIA10, DIA11, DIA12, DIA13, DIA14, DIA15, DIA16, DIA17, ADA0, ADA1, ADA2, ADA3, ADA4, ADA5, ADA6, ADA7, ADA8, ADA9, ADA10, ADA11, ADA12, ADA13, CEA, OCEA, CLKA, WEA, RSTA, CSA0, CSA1, CSA2,
 input DIB0, DIB1, DIB2, DIB3, DIB4, DIB5, DIB6, DIB7, DIB8, DIB9, DIB10, DIB11, DIB12, DIB13, DIB14, DIB15, DIB16, DIB17, ADB0, ADB1, ADB2, ADB3, ADB4, ADB5, ADB6, ADB7, ADB8, ADB9, ADB10, ADB11, ADB12, ADB13, CEB, OCEB, CLKB, WEB, RSTB, CSB0, CSB1, CSB2, output DOA0, DOA1, DOA2, DOA3, DOA4, DOA5, DOA6, DOA7, DOA8, DOA9, DOA10, DOA11, DOA12, DOA13, DOA14, DOA15, DOA16, DOA17, output DOB0, DOB1, DOB2, DOB3, DOB4, DOB5, DOB6, DOB7, DOB8, DOB9, DOB10, DOB11, DOB12, DOB13, DOB14, DOB15, DOB16, DOB17);
parameter DATA_WIDTH_A=18; parameter DATA_WIDTH_B=18; parameter REGMODE_A="NOREG"; parameter REGMODE_B="NOREG"; parameter RESETMODE="SYNC"; parameter ASYNC_RESET_RELEASE="SYNC";
parameter CSDECODE_A="0b000"; parameter CSDECODE_B="0b000"; parameter CLKAMUX="CLKA"; parameter CLKBMUX="CLKB"; parameter WRITEMODE_A=""; parameter WRITEMODE_B=""; parameter GSR="";
parameter INITVAL_00 = 320'b0;
parameter INITVAL_01 = 320'b0;
parameter INITVAL_02 = 320'b0;
parameter INITVAL_03 = 320'b0;
parameter INITVAL_04 = 320'b0;
parameter INITVAL_05 = 320'b0;
parameter INITVAL_06 = 320'b0;
parameter INITVAL_07 = 320'b0;
parameter INITVAL_08 = 320'b0;
parameter INITVAL_09 = 320'b0;
parameter INITVAL_0A = 320'b0;
parameter INITVAL_0B = 320'b0;
parameter INITVAL_0C = 320'b0;
parameter INITVAL_0D = 320'b0;
parameter INITVAL_0E = 320'b0;
parameter INITVAL_0F = 320'b0;
parameter INITVAL_10 = 320'b0;
parameter INITVAL_11 = 320'b0;
parameter INITVAL_12 = 320'b0;
parameter INITVAL_13 = 320'b0;
parameter INITVAL_14 = 320'b0;
parameter INITVAL_15 = 320'b0;
parameter INITVAL_16 = 320'b0;
parameter INITVAL_17 = 320'b0;
parameter INITVAL_18 = 320'b0;
parameter INITVAL_19 = 320'b0;
parameter INITVAL_1A = 320'b0;
parameter INITVAL_1B = 320'b0;
parameter INITVAL_1C = 320'b0;
parameter INITVAL_1D = 320'b0;
parameter INITVAL_1E = 320'b0;
parameter INITVAL_1F = 320'b0;
parameter INITVAL_20 = 320'b0;
parameter INITVAL_21 = 320'b0;
parameter INITVAL_22 = 320'b0;
parameter INITVAL_23 = 320'b0;
parameter INITVAL_24 = 320'b0;
parameter INITVAL_25 = 320'b0;
parameter INITVAL_26 = 320'b0;
parameter INITVAL_27 = 320'b0;
parameter INITVAL_28 = 320'b0;
parameter INITVAL_29 = 320'b0;
parameter INITVAL_2A = 320'b0;
parameter INITVAL_2B = 320'b0;
parameter INITVAL_2C = 320'b0;
parameter INITVAL_2D = 320'b0;
parameter INITVAL_2E = 320'b0;
parameter INITVAL_2F = 320'b0;
parameter INITVAL_30 = 320'b0;
parameter INITVAL_31 = 320'b0;
parameter INITVAL_32 = 320'b0;
parameter INITVAL_33 = 320'b0;
parameter INITVAL_34 = 320'b0;
parameter INITVAL_35 = 320'b0;
parameter INITVAL_36 = 320'b0;
parameter INITVAL_37 = 320'b0;
parameter INITVAL_38 = 320'b0;
parameter INITVAL_39 = 320'b0;
parameter INITVAL_3A = 320'b0;
parameter INITVAL_3B = 320'b0;
parameter INITVAL_3C = 320'b0;
parameter INITVAL_3D = 320'b0;
parameter INITVAL_3E = 320'b0;
parameter INITVAL_3F = 320'b0;
localparam [20479:0] ALL = {INITVAL_3F, INITVAL_3E, INITVAL_3D, INITVAL_3C, INITVAL_3B, INITVAL_3A, INITVAL_39, INITVAL_38, INITVAL_37, INITVAL_36, INITVAL_35, INITVAL_34, INITVAL_33, INITVAL_32, INITVAL_31, INITVAL_30, INITVAL_2F, INITVAL_2E, INITVAL_2D, INITVAL_2C, INITVAL_2B, INITVAL_2A, INITVAL_29, INITVAL_28, INITVAL_27, INITVAL_26, INITVAL_25, INITVAL_24, INITVAL_23, INITVAL_22, INITVAL_21, INITVAL_20, INITVAL_1F, INITVAL_1E, INITVAL_1D, INITVAL_1C, INITVAL_1B, INITVAL_1A, INITVAL_19, INITVAL_18, INITVAL_17, INITVAL_16, INITVAL_15, INITVAL_14, INITVAL_13, INITVAL_12, INITVAL_11, INITVAL_10, INITVAL_0F, INITVAL_0E, INITVAL_0D, INITVAL_0C, INITVAL_0B, INITVAL_0A, INITVAL_09, INITVAL_08, INITVAL_07, INITVAL_06, INITVAL_05, INITVAL_04, INITVAL_03, INITVAL_02, INITVAL_01, INITVAL_00};
reg [17:0] m [0:1023]; integer i; initial for (i=0;i<1024;i=i+1) m[i] = ALL[i*20 +: 18];
reg [17:0] a=0, b=0;
wire [9:0] x = {ADA13, ADA12, ADA11, ADA10, ADA9, ADA8, ADA7, ADA6, ADA5, ADA4}; wire [8:0] y = {ADB13, ADB12, ADB11, ADB10, ADB9, ADB8, ADB7, ADB6, ADB5};
wire [17:0] di = {DIA17, DIA16, DIA15, DIA14, DIA13, DIA12, DIA11, DIA10, DIA9, DIA8, DIA7, DIA6, DIA5, DIA4, DIA3, DIA2, DIA1, DIA0};
generate if (DATA_WIDTH_A == 18) begin
 always @(posedge CLKA) if (CEA) begin a <= m[x]; if (WEA && ADA0) m[x][8:0] <= di[8:0]; if (WEA && ADA1) m[x][17:9] <= di[17:9]; end
end else begin
 always @(posedge CLKB) if (CEB) begin a <= m[{y,1'b0}]; b <= m[{y,1'b1}]; end
end endgenerate
assign {DOA17, DOA16, DOA15, DOA14, DOA13, DOA12, DOA11, DOA10, DOA9, DOA8, DOA7, DOA6, DOA5, DOA4, DOA3, DOA2, DOA1, DOA0} = a; assign {DOB17, DOB16, DOB15, DOB14, DOB13, DOB12, DOB11, DOB10, DOB9, DOB8, DOB7, DOB6, DOB5, DOB4, DOB3, DOB2, DOB1, DOB0} = b;
endmodule
