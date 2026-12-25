// Tables that are already in their slices, with their delay in ps, so that the mapper counts them in its paths.
// It may look inside a SLICE_LUT, but not inside a HARD_LUT.  With UNBOX both become a LUT4 again.
`ifdef UNBOX
module SLICE_LUT(input A,B,C,D, output Z); parameter [15:0] INIT=0; LUT4 #(.INIT(INIT)) _TECHMAP_REPLACE_ (.A(A),.B(B),.C(C),.D(D),.Z(Z)); endmodule
module HARD_LUT(input A,B,C,D, output Z); parameter [15:0] INIT=0; LUT4 #(.INIT(INIT)) _TECHMAP_REPLACE_ (.A(A),.B(B),.C(C),.D(D),.Z(Z)); endmodule
`else
(* abc9_box, lib_whitebox *)
module SLICE_LUT(input A,B,C,D, output Z); parameter [15:0] INIT=0;
  wire [7:0] s3 = D ? INIT[15:8] : INIT[7:0]; wire [3:0] s2 = C ? s3[7:4] : s3[3:0]; wire [1:0] s1 = B ? s2[3:2] : s2[1:0]; assign Z = A ? s1[1] : s1[0];
  specify (A => Z) = 200; (B => Z) = 200; (C => Z) = 200; (D => Z) = 200; endspecify
endmodule
(* abc9_box, blackbox *)
module HARD_LUT(input A,B,C,D, output Z); parameter [15:0] INIT=0;
  specify (A => Z) = 200; (B => Z) = 200; (C => Z) = 200; (D => Z) = 200; endspecify
endmodule
`endif
