// A core and its memories.  Each memory answers in the next cycle and holds its answer.
// With DELAYS, the memories and the device refuse requests and answer late, at random.
module ram #(parameter AW=12, SEED=1) (input clk, input v, output rdy, input [31:0] a, d, input [3:0] s, input we,
  output rv, input rr, output reg [31:0] rd);
  reg [31:0] m [0:(1<<AW)-1];
  reg full=0; wire go = v & rdy; integer i;
`ifdef DELAYS
  reg [31:0] l=SEED; reg [2:0] w=0; always @(posedge clk) begin l<={l[30:0],l[31]^l[21]^l[1]^l[0]}; if (go) w<=l[7]?0:l[10:8]; else if (w!=0) w<=w-1; end
  assign rv = full & w==0; assign rdy = (!full | rv&rr) & l[3];
`else
  assign rv = full; assign rdy = !full | rr;
`endif
  always @(posedge clk) begin
    if (go) full<=1; else if (rv&rr) full<=0;
    if (go) rd <= m[a[AW+1:2]];
    for (i=0;i<4;i=i+1) if (go & we & s[i]) m[a[AW+1:2]][8*i+:8] <= d[8*i+:8];
  end
endmodule

// Two words of instructions at once, or one with ONE.  The programs end with a write to the device.
module soc(input clk, input lw, input [31:0] ld, output reg [31:0] dev_a, dev_d, output reg dev_v);
  wire iv,ir,irv,irr; wire [31:0] ia; wire [63:0] ird;
  wire dv,dr,drv,drr,dwe; wire [31:0] da,dd,drd; wire [3:0] ds;
  wire mv,mr,mrr,mwe; wire [31:0] ma,md; wire [3:0] ms; reg mrv=0; reg [31:0] mrd=0;
  reg lwr=0; reg [31:0] ldr=0; always @(posedge clk) begin lwr<=lw; ldr<=ld; end
  wire [31:0] ix={1'b0,ia[31:1]};
`ifdef ONE
  ram #(.AW(`AW),.SEED(32'h1234567)) imem0(clk,iv|lwr,ir,ia,ldr,4'hf,lwr,irv,irr,ird[31:0]);
`else
  ram #(.AW(`AW-1),.SEED(32'h1234567)) imem0(clk,iv|lwr,ir,ix,ldr,4'hf,lwr,irv,irr,ird[31:0]);
  ram #(.AW(`AW-1),.SEED(32'h1234567)) imem1(clk,iv|lwr,,ix,ldr,4'hf,lwr,,irr,ird[63:32]);
`endif
  ram #(.AW(`AW),.SEED(32'h89abcde)) dmem(clk,dv,dr,da,dd,ds,dwe,drv,drr,drd);
`ifdef DELAYS
  reg [31:0] l=77, echo=0; assign mr=!mrv&l[2]&l[5];
  always @(posedge clk) begin l<={l[30:0],l[31]^l[21]^l[1]^l[0]}; if (mv&mr) begin mrd<=echo+1; if (mwe) echo<=md; end end
`else
  assign mr=!mrv;
`endif
  always @(posedge clk) begin
    dev_v <= mv & mr & mwe & ma[4]==0; dev_a <= ma; dev_d <= md;
    if (mrv) begin if (mrr) mrv<=0; end else mrv<=mv&mr;
  end
  top core(.clk(clk),.ibus_req_valid(iv),.ibus_req_ready(ir),.ibus_req_addr(ia),.ibus_resp_valid(irv),.ibus_resp_ready(irr),.ibus_resp_data(ird),
   .dbus_req_valid(dv),.dbus_req_ready(dr),.dbus_req_addr(da),.dbus_req_data(dd),.dbus_req_sel(ds),.dbus_req_we(dwe),
   .dbus_resp_valid(drv),.dbus_resp_ready(drr),.dbus_resp_data(drd),
   .mmio_req_valid(mv),.mmio_req_ready(mr),.mmio_req_addr(ma),.mmio_req_data(md),.mmio_req_sel(ms),.mmio_req_we(mwe),
   .mmio_resp_valid(mrv),.mmio_resp_ready(mrr),.mmio_resp_data(mrd));
endmodule
