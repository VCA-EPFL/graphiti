// The middle of a processor with two instructions per cycle: 2 adders with logic, 5 operands of 8 choices, all other inputs from registers.  The gates are chosen by hand.
module top(input clk, input si, output so);
(* keep *) reg [39:0] a; always @(posedge clk) a <= {a[38:0], si};
wire [31:0] z; (* keep *) reg [31:0] r; reg [31:0] o; assign so = o[31];
always @(posedge clk) begin r <= z; o <= {o[30:0], 1'b0} ^ r; end
(* keep *) reg [15:0] c; always @(posedge clk) c <= a[15:0] ^ a[31:16];
(* keep *) reg [31:0] e0, e1; always @(posedge clk) begin e0 <= {e0[30:0], a[6] ^ a[17]}; e1 <= {e1[30:0], a[7] ^ a[19]}; end
(* keep *) wire [31:0] y0 = x0 + x1; (* keep *) wire [31:0] y1 = x3 + x4; (* keep *) wire [31:0] l0, l1; assign z = y0 ^ y1 ^ x2;
(* keep *) reg [31:0] f0; (* keep *) reg [31:0] x0; (* keep *) reg [2:0] s0; always @(posedge clk) begin f0 <= {f0[30:0], a[0] ^ a[9]}; s0 <= a[20 +: 3] & a[0 +: 3]; end
(* keep *) reg [31:0] f1; (* keep *) reg [31:0] x1; (* keep *) reg [2:0] s1; always @(posedge clk) begin f1 <= {f1[30:0], a[1] ^ a[10]}; s1 <= a[23 +: 3] & a[3 +: 3]; end
(* keep *) reg [31:0] f2; (* keep *) reg [31:0] x2; (* keep *) reg [2:0] s2; always @(posedge clk) begin f2 <= {f2[30:0], a[2] ^ a[11]}; s2 <= a[26 +: 3] & a[6 +: 3]; end
(* keep *) reg [31:0] f3; (* keep *) reg [31:0] x3; (* keep *) reg [2:0] s3; always @(posedge clk) begin f3 <= {f3[30:0], a[3] ^ a[12]}; s3 <= a[29 +: 3] & a[9 +: 3]; end
(* keep *) reg [31:0] f4; (* keep *) reg [31:0] x4; (* keep *) reg [2:0] s4; always @(posedge clk) begin f4 <= {f4[30:0], a[4] ^ a[13]}; s4 <= a[32 +: 3] & a[12 +: 3]; end
genvar b; generate for (b=0;b<32;b=b+1) begin : g
wire m0, n0;
LUT4 #(.INIT(16'h8E8E)) lh0(.A(x0[b]),.B(x1[b]),.C(c[1]),.D(1'b0),.Z(m0));
LUT4 #(.INIT(16'h6F60)) ll0(.A(x0[b]),.B(x1[b]),.C(c[1]),.D(e0[b]),.Z(n0));
PFUMX lp0(.ALUT(m0),.BLUT(n0),.C0(c[0]),.Z(l0[b]));
wire m1, n1;
LUT4 #(.INIT(16'h8E8E)) lh1(.A(x3[b]),.B(x4[b]),.C(c[5]),.D(1'b0),.Z(m1));
LUT4 #(.INIT(16'h6F60)) ll1(.A(x3[b]),.B(x4[b]),.C(c[5]),.D(e1[b]),.Z(n1));
PFUMX lp1(.ALUT(m1),.BLUT(n1),.C0(c[4]),.Z(l1[b]));
wire [3:0] t0; wire [1:0] u0; wire d0; always @(posedge clk) x0[b] <= d0;
LUT4 #(.INIT(16'hCACA)) ml0_0(.A(f0[b]),.B(y0[b]),.C(s0[0]),.D(1'b0),.Z(t0[0]));
LUT4 #(.INIT(16'hCACA)) ml0_1(.A(y1[b]),.B(l0[b]),.C(s0[0]),.D(1'b0),.Z(t0[1]));
LUT4 #(.INIT(16'hCACA)) ml0_2(.A(l1[b]),.B(e0[b]),.C(s0[0]),.D(1'b0),.Z(t0[2]));
LUT4 #(.INIT(16'hCACA)) ml0_3(.A(e1[b]),.B(x0[b]),.C(s0[0]),.D(1'b0),.Z(t0[3]));
PFUMX mp0_0(.BLUT(t0[0]),.ALUT(t0[1]),.C0(s0[1]),.Z(u0[0]));
PFUMX mp0_1(.BLUT(t0[2]),.ALUT(t0[3]),.C0(s0[1]),.Z(u0[1]));
L6MUX21 mx0(.D0(u0[0]),.D1(u0[1]),.SD(s0[2]),.Z(d0));
wire [3:0] t1; wire [1:0] u1; wire d1; always @(posedge clk) x1[b] <= d1;
LUT4 #(.INIT(16'hCACA)) ml1_0(.A(f1[b]),.B(y0[b]),.C(s1[0]),.D(1'b0),.Z(t1[0]));
LUT4 #(.INIT(16'hCACA)) ml1_1(.A(y1[b]),.B(l0[b]),.C(s1[0]),.D(1'b0),.Z(t1[1]));
LUT4 #(.INIT(16'hCACA)) ml1_2(.A(l1[b]),.B(e0[b]),.C(s1[0]),.D(1'b0),.Z(t1[2]));
LUT4 #(.INIT(16'hCACA)) ml1_3(.A(e1[b]),.B(x1[b]),.C(s1[0]),.D(1'b0),.Z(t1[3]));
PFUMX mp1_0(.BLUT(t1[0]),.ALUT(t1[1]),.C0(s1[1]),.Z(u1[0]));
PFUMX mp1_1(.BLUT(t1[2]),.ALUT(t1[3]),.C0(s1[1]),.Z(u1[1]));
L6MUX21 mx1(.D0(u1[0]),.D1(u1[1]),.SD(s1[2]),.Z(d1));
wire [3:0] t2; wire [1:0] u2; wire d2; always @(posedge clk) x2[b] <= d2;
LUT4 #(.INIT(16'hCACA)) ml2_0(.A(f2[b]),.B(y0[b]),.C(s2[0]),.D(1'b0),.Z(t2[0]));
LUT4 #(.INIT(16'hCACA)) ml2_1(.A(y1[b]),.B(l0[b]),.C(s2[0]),.D(1'b0),.Z(t2[1]));
LUT4 #(.INIT(16'hCACA)) ml2_2(.A(l1[b]),.B(e0[b]),.C(s2[0]),.D(1'b0),.Z(t2[2]));
LUT4 #(.INIT(16'hCACA)) ml2_3(.A(e1[b]),.B(x2[b]),.C(s2[0]),.D(1'b0),.Z(t2[3]));
PFUMX mp2_0(.BLUT(t2[0]),.ALUT(t2[1]),.C0(s2[1]),.Z(u2[0]));
PFUMX mp2_1(.BLUT(t2[2]),.ALUT(t2[3]),.C0(s2[1]),.Z(u2[1]));
L6MUX21 mx2(.D0(u2[0]),.D1(u2[1]),.SD(s2[2]),.Z(d2));
wire [3:0] t3; wire [1:0] u3; wire d3; always @(posedge clk) x3[b] <= d3;
LUT4 #(.INIT(16'hCACA)) ml3_0(.A(f3[b]),.B(y0[b]),.C(s3[0]),.D(1'b0),.Z(t3[0]));
LUT4 #(.INIT(16'hCACA)) ml3_1(.A(y1[b]),.B(l0[b]),.C(s3[0]),.D(1'b0),.Z(t3[1]));
LUT4 #(.INIT(16'hCACA)) ml3_2(.A(l1[b]),.B(e0[b]),.C(s3[0]),.D(1'b0),.Z(t3[2]));
LUT4 #(.INIT(16'hCACA)) ml3_3(.A(e1[b]),.B(x3[b]),.C(s3[0]),.D(1'b0),.Z(t3[3]));
PFUMX mp3_0(.BLUT(t3[0]),.ALUT(t3[1]),.C0(s3[1]),.Z(u3[0]));
PFUMX mp3_1(.BLUT(t3[2]),.ALUT(t3[3]),.C0(s3[1]),.Z(u3[1]));
L6MUX21 mx3(.D0(u3[0]),.D1(u3[1]),.SD(s3[2]),.Z(d3));
wire [3:0] t4; wire [1:0] u4; wire d4; always @(posedge clk) x4[b] <= d4;
LUT4 #(.INIT(16'hCACA)) ml4_0(.A(f4[b]),.B(y0[b]),.C(s4[0]),.D(1'b0),.Z(t4[0]));
LUT4 #(.INIT(16'hCACA)) ml4_1(.A(y1[b]),.B(l0[b]),.C(s4[0]),.D(1'b0),.Z(t4[1]));
LUT4 #(.INIT(16'hCACA)) ml4_2(.A(l1[b]),.B(e0[b]),.C(s4[0]),.D(1'b0),.Z(t4[2]));
LUT4 #(.INIT(16'hCACA)) ml4_3(.A(e1[b]),.B(x4[b]),.C(s4[0]),.D(1'b0),.Z(t4[3]));
PFUMX mp4_0(.BLUT(t4[0]),.ALUT(t4[1]),.C0(s4[1]),.Z(u4[0]));
PFUMX mp4_1(.BLUT(t4[2]),.ALUT(t4[3]),.C0(s4[1]),.Z(u4[1]));
L6MUX21 mx4(.D0(u4[0]),.D1(u4[1]),.SD(s4[2]),.Z(d4));
end endgenerate
endmodule
