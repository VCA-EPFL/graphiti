// The parts of an ECP5 slice, for the simulation.
module LUT4(input A,B,C,D, output Z); parameter [15:0] INIT=0; assign Z = INIT[{D,C,B,A}]; endmodule
module PFUMX(input ALUT,BLUT,C0, output Z); assign Z = C0?ALUT:BLUT; endmodule
module L6MUX21(input D0,D1,SD, output Z); assign Z = SD?D1:D0; endmodule
