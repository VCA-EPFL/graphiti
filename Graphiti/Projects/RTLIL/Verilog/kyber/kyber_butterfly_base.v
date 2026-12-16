// ML-KEM / Kyber (q = 3329) 2-Stage Pipelined Cooley-Tukey NTT Butterfly — Baseline
// Stage 1 (unbalanced critical path): 12x12 multiply + full Barrett reduction mod 3329
// Stage 2 (light): modular addition (out_u) and modular subtraction (out_v)
module kyber_butterfly (
    input  wire        clk,
    input  wire [11:0] a,
    input  wire [11:0] b,
    input  wire [11:0] w,
    output reg  [11:0] out_u,
    output reg  [11:0] out_v
);
    // Stage 1: w * b followed by full Barrett reduction (q = 3329, mu = floor(2^24 / 3329) = 5039)
    wire [23:0] prod      = w * b;
    wire [35:0] barrett_p = prod * 13'd5039;
    wire [11:0] qhat      = barrett_p[35:24];
    wire [23:0] qmul      = qhat * 12'd3329;
    wire [23:0] rem24     = prod - qmul;
    wire [12:0] rem       = rem24[12:0];
    wire [12:0] rem_sub   = rem - 13'd3329;
    wire [11:0] t         = (rem >= 13'd3329) ? rem_sub[11:0] : rem[11:0];

    reg [11:0] a_r1;
    reg [11:0] t_r1;

    // Stage 2: Cooley-Tukey butterfly modular add / sub
    wire [12:0] sum       = {1'b0, a_r1} + {1'b0, t_r1};
    wire [12:0] sum_sub   = sum - 13'd3329;
    wire [11:0] u_nxt     = (sum >= 13'd3329) ? sum_sub[11:0] : sum[11:0];

    wire [11:0] diff_ge   = a_r1 - t_r1;
    wire [12:0] diff_lt   = {1'b0, a_r1} + 13'd3329 - {1'b0, t_r1};
    wire [11:0] v_nxt     = (a_r1 >= t_r1) ? diff_ge : diff_lt[11:0];

    initial begin
        a_r1  = 12'd0;
        t_r1  = 12'd0;
        out_u = 12'd0;
        out_v = 12'd0;
    end

    always @(posedge clk) begin
        a_r1  <= a;
        t_r1  <= t;
        out_u <= u_nxt;
        out_v <= v_nxt;
    end
endmodule
