// A register that the tools must not merge with its copies.
module ffk #(parameter N=1)(input clk, input ce, input [N-1:0] d, output [N-1:0] q);
`ifdef SIM
  reg [N-1:0] r; always @(posedge clk) if (ce) r<=d; assign q=r;
`else
  genvar g; generate for(g=0;g<N;g=g+1) (* keep *) TRELLIS_FF #(.GSR("DISABLED"),.CEMUX("CE"),.CLKMUX("CLK"),.LSRMUX("LSR"),.REGSET("RESET")) f(.CLK(clk),.CE(ce),.DI(d[g]),.LSR(1'b0),.Q(q[g])); endgenerate
`endif
endmodule
// the same, with a register for the select, copied for every 8 bits
module mux8r(input clk, input [2:0] sn, input [31:0] d0,d1,d2,d3,d4,d5, input inv, output [31:0] z, output [2:0] s); genvar i;
  wire [11:0] c; assign s=c[2:0];
  generate for (i=0;i<4;i=i+1) ffk #(3) f(clk,1'b1,sn,c[3*i+:3]);
    for (i=0;i<32;i=i+1) mux8b b({d5[i],d4[i],d5[i],d4[i],d3[i],d2[i],d1[i],d0[i]},c[3*(i/8)+:3],inv,z[i]); endgenerate
endmodule
module operand(input clk, input [2:0] sel, input [1:0] rs, input [31:0] ra, rb, w0, w1, imm, r0, r1, n0, n1, input lan, invn, input [31:0] wl, output [31:0] z);
`ifdef SIM
  reg [31:0] t; reg la, inv; wire [31:0] rf = !rs[1]?ra^rb:rs[0]?w1:w0; assign z = (la?wl:t)^{32{inv}};
  always @(posedge clk) begin la<=lan; inv<=invn; t <= sel==0?rf:sel==1?imm:sel==2?r0:sel==3?r1:sel==4?n0:sel==5?n1:z; end
`else
  wire [31:0] rf, x; wire la, inv; wire [3:0] lc, ic; genvar i;
  ffk #(4) f0(clk,1'b1,{4{lan}},lc); ffk #(4) f1(clk,1'b1,{4{invn}},ic);
  generate for(i=0;i<32;i=i+1) begin wire u,v; LUT4 #(.INIT(16'h6666)) l0(.A(ra[i]),.B(rb[i]),.C(1'b0),.D(1'b0),.Z(u)); LUT4 #(.INIT(16'hCACA)) l1(.A(w0[i]),.B(w1[i]),.C(rs[0]),.D(1'b0),.Z(v)); PFUMX p(.ALUT(v),.BLUT(u),.C0(rs[1]),.Z(rf[i]));
    wire y; mux8b n(.d({z[i],z[i],n1[i],n0[i],r1[i],r0[i],imm[i],rf[i]}),.s(sel),.inv(1'b0),.z(y)); reg t; always @(posedge clk) t<=y; assign x[i]=t;
    assign z[i] = (lc[i/8]?wl[i]:t)^ic[i/8]; end endgenerate
`endif
endmodule
module mux4b(input [3:0] d, input [1:0] s, output z);
`ifdef SIM
  assign z = d[s];
`else
  wire a,b;
  LUT4 #(.INIT(16'hCACA)) u0(.A(d[0]),.B(d[1]),.C(s[0]),.D(1'b0),.Z(a)); LUT4 #(.INIT(16'hCACA)) u1(.A(d[2]),.B(d[3]),.C(s[0]),.D(1'b0),.Z(b));
  PFUMX p(.ALUT(b),.BLUT(a),.C0(s[1]),.Z(z));
`endif
endmodule
// One bit out of eight, maybe inverted: two slices, one hop.
module mux8b(input [7:0] d, input [2:0] s, input inv, output z);
`ifdef SIM
  assign z = d[s]^inv;
`else
  wire [3:0] l; wire [1:0] p; genvar g;
  generate for (g=0;g<4;g=g+1) LUT4 #(.INIT(16'h35CA)) u(.A(d[2*g]),.B(d[2*g+1]),.C(s[0]),.D(inv),.Z(l[g])); endgenerate
  PFUMX p0(.ALUT(l[1]),.BLUT(l[0]),.C0(s[1]),.Z(p[0])); PFUMX p1(.ALUT(l[3]),.BLUT(l[2]),.C0(s[1]),.Z(p[1]));
  L6MUX21 m(.D0(p[0]),.D1(p[1]),.SD(s[2]),.Z(z));
`endif
endmodule
module mux8(input [31:0] d0,d1,d2,d3,d4,d5, input [2:0] s, input inv, output [31:0] z); genvar i;
  generate for (i=0;i<32;i=i+1) mux8b b({d5[i],d4[i],d5[i],d4[i],d3[i],d2[i],d1[i],d0[i]},s,inv,z[i]); endgenerate
endmodule

// Two instructions per cycle, in order. F: fetch 64 bits; F2: memory answers; D: queue head, registers;
// E: ALUs, address, branches; M: load data, second half of shifts, register write.
// Is the group in the table, and which jump is taken?  The tag is a sum of address bits, compared in the same gates.
module lookup(input [29:0] pc, input [35:0] e0, e1, input l0, l1, output t0, t1, h0, h1, output p0, q0, p1, q1);
  wire [5:0] x0, x1; genvar g; // p and q: the two halves of "taken"
  generate for (g=0;g<6;g=g+1) begin assign x0[g]=e0[30+g]^pc[5+g]^pc[11+g]^(g<5?pc[17+g]:1'b0); assign x1[g]=e1[30+g]^pc[5+g]^pc[11+g]^(g<5?pc[17+g]:1'b0); end endgenerate
  LUT4 #(.INIT(16'h8000)) a0(.A(x0[0]),.B(x0[1]),.C(x0[2]),.D(x0[3]),.Z(p0)), a1(.A(x1[0]),.B(x1[1]),.C(x1[2]),.D(x1[3]),.Z(p1));
  LUT4 #(.INIT(16'h0008)) b0(.A(x0[4]),.B(x0[5]),.C(l0),.D(pc[0]),.Z(q0)), b1(.A(x1[4]),.B(x1[5]),.C(l1),.D(1'b0),.Z(q1));
  assign h0 = &x0 & !pc[0]; assign h1 = &x1; assign t0 = p0&q0; assign t1 = p1&q1;
endmodule
// where the counter is: four bits of the address, and three that also depend on the last six jumps
module where(input [29:0] pc, input [5:0] h, output [6:0] x);
  assign x = {pc[7:5]^h[2:0]^h[5:3], pc[4:1]};
endmodule

module dec(input [31:0] i, output br, jal, jalr, ld, st, sh, wr, u1, u2, pct, lui, auipc, legal, output [31:0] imm,
   output minus, uns, output [1:0] op, output sum, less, right, left);
  wire [2:0] f=i[14:12]; wire [4:0] o=i[6:2];
  assign br=o==5'b11000; assign jal=o==5'b11011; assign jalr=o==5'b11001; assign ld=o==5'b00000; assign st=o==5'b01000;
  assign lui=o==5'b01101; assign auipc=o==5'b00101; wire ari=o==5'b00100, arr=o==5'b01100, ar=ari|arr;
  assign sh=ar&(f[1:0]==1); assign wr=!(i[5]&!i[4]&!i[2]) & (i[11:7]!=0);
  assign u1=!(i[2]&(i[4]|i[3])); assign u2=i[5]&!i[2]; assign pct=br|jal|jalr|auipc;
  assign legal=i[1:0]==3 & (br&(f[2:1]!=1) | jal | jalr&(f==0) | ld&(f!=3&f!=6&f!=7) | st&(f<3) | lui | auipc |
     ari&(f==1?i[31:25]==0:f==5?({i[31],i[29:25]}==0):1) | arr&({i[31],i[29:25]}==0 & (!i[30]|f==0|f==5)));
  assign imm = (i[2]&i[4]) ? {i[31:12],12'b0} : (i[5]&!i[4]&!i[2]) ? {{20{i[31]}},i[31:25],i[11:7]} : {{20{i[31]}},i[31:20]};
  assign minus = br | ar&(f==2|f==3|(f==0&i[5]&i[30])); assign uns = br ? f[1] : f[0];
  assign op = f==7 ? 2 : f==6 ? 1 : 0;   // xor or and
  assign sum = ar ? f==0 : !(lui); assign less=ar&(f==2|f==3); assign right=ar&f==5; assign left=ar&f==1;
endmodule

module exe(input [31:0] a, b, input minus, uns, alt, input [1:0] op, input sum, less, right, left, lui, pcs, input [31:0] pcv,
   input [2:0] f, output [31:0] r, output [31:0] s, output lt, output gt, output fill);
  wire [31:0] bi = b;
  wire am = uns ? 1'b0 : a[31], bm = uns ? 1'b1 : bi[31];
  wire [34:0] t = {1'b0,am,a,1'b1} + {1'b0,bm,bi,minus};
  assign s = t[32:1]; assign lt = t[33];
  wire [32:0] t2 = {am,a} + {bm,bi}; assign gt = !t2[32];
  assign fill = alt & right & a[31];
  wire [31:0] ar; genvar g; generate for (g=0;g<32;g=g+1) assign ar[g]=a[31-g]; endgenerate
  wire [31:0] y = left ? ar : a; wire sh=right|left;
  wire [31:0] lg = pcs ? pcv : lui ? b : op[1] ? a&b : op[0] ? a|b : a^b;
  wire r0a,r0b,e0_; wire [31:0] w; wire [1:0] hs = sh ? {1'b1,b[4]} : 2'b00;
  generate for (g=0;g<32;g=g+1) begin wire e; mux4b m(.d({g<16?y[(g+16)&31]:fill,y[g],lg[g],lg[g]}),.s(hs),.z(e)); assign w[g] = sum ? s[g] : e; if (g==0) assign e0_=e; end endgenerate
  assign r[31:1] = less?31'b0:w[31:1];
  LUT4 #(.INIT(16'hAAAA)) z0(.A(lt),.B(1'b0),.C(1'b0),.D(1'b0),.Z(r0a)); LUT4 #(.INIT(16'hCACA)) z1(.A(e0_),.B(s[0]),.C(sum),.D(1'b0),.Z(r0b)); PFUMX z2(.ALUT(r0a),.BLUT(r0b),.C0(less),.Z(r[0]));
endmodule

module last(input [31:0] w, input [3:0] n, input turn, x, output [31:0] z);
  wire [47:0] e={{16{x}},w}; wire [43:0] m; genvar g; // m: shifted by 0 to 3
  generate for(g=0;g<44;g=g+1) mux4b a(.d({e[g+3],e[g+2],e[g+1],e[g]}),.s(n[1:0]),.z(m[g]));
    for(g=0;g<32;g=g+1) mux8b b(.d({m[43-g],m[39-g],m[35-g],m[31-g],m[g+12],m[g+8],m[g+4],m[g]}),.s({turn,n[3:2]}),.inv(1'b0),.z(z[g])); endgenerate
endmodule

module align(input [31:0] d, input [2:0] f, input [1:0] o, output [31:0] v);
  wire [1:0] k = {o[1], f[0]|o[0]}; wire hi = o[1]&!f[1]; wire [1:0] kb = f[1]?2'd0:o; wire own=f[1]|f[0]; genvar g; wire s;
`ifdef SIM
  assign s = d[{k,3'd7}]&!f[2];
`else
  wire x,y; LUT4 #(.INIT(16'h00CA)) u0(.A(d[7]),.B(d[15]),.C(k[0]),.D(f[2]),.Z(x)); LUT4 #(.INIT(16'h00CA)) u1(.A(d[23]),.B(d[31]),.C(k[0]),.D(f[2]),.Z(y));
  PFUMX p(.ALUT(y),.BLUT(x),.C0(k[1]),.Z(s));
`endif
  generate for(g=0;g<8;g=g+1) begin mux4b b(.d({d[24+g],d[16+g],d[8+g],d[g]}),.s(kb),.z(v[g])); mux4b h(.d({d[24+g],d[8+g],s,s}),.s({own,hi}),.z(v[8+g])); end endgenerate
  assign v[31:16] = f[1]?d[31:16]:{16{s}};
endmodule

module dual(input clk, output iv, input ir, output [31:0] ia, input irv, output irr, input [63:0] ird,
  output dv, input dr, output [31:0] da, dd, output [3:0] ds, output dwe, input drv, output drr, input [31:0] drd,
  output mv, input mr, output [31:0] ma, md, output [3:0] ms, output mwe, input mrv, output mrr, input [31:0] mrd);
  parameter Q=4, XB=7;
  integer i, k;
  // ---------------------------------------------------------------- fetch
  reg [29:0] pcf=0, rpc; reg redir=0;
  reg f2v=0, f2stale=0, f2k0, f2k1, f2p0, f2p1, f2h0, f2h1; reg [28:0] f2l;
  reg room=1; reg [2:0] gid=0;
  genvar gn; reg [5:0] hf=0, hr=0;
  reg [35:0] b0[0:15], b1[0:15]; reg lk0[0:127], lk1[0:127]; reg [1:0] c0[0:127], c1[0:127];
  initial begin for(k=0;k<16;k=k+1) begin b0[k]=0; b1[k]=0; end for(k=0;k<128;k=k+1) begin lk0[k]=0; lk1[k]=0; c0[k]=0; c1[k]=0; end end
  wire [5:0] nhr; wire [6:0] xp,xc;
  // the group to fetch
  wire p0_,q0_,p1_,q1_; wire t0,t1,h0,h1; wire [35:0] e0=b0[pcf[4:1]], e1=b1[pcf[4:1]]; where wp(pcf,hf,xp);
  lookup lp(pcf,e0,e1,lk0[xp],lk1[xp],t0,t1,h0,h1,p0_,q0_,p1_,q1_);
  // the group after a correction, looked up while the branch is decided
  wire [29:0] cand, look; wire viaM; wire [5:0] ch; wire ct0,ct1,ch0,ch1; wire [35:0] ce0=b0[look[4:1]], ce1=b1[look[4:1]]; where wc(look,ch,xc);
  lookup lc(look,ce0,ce1,lk0[xc],lk1[xc],ct0,ct1,ch0,ch1,,,,);
  function [5:0] push(input [5:0] h, input k0, t0, k1, t1); reg [5:0] g; begin g=k0?{h[4:0],t0}:h; push=(k1&!t0)?{g[4:0],t1}:g; end endfunction
  reg [29:0] rtx; reg [28:0] rnl; wire [5:0] rh; reg rt0,rt1,rh0,rh1; reg [29:0] rtg; reg [5:0] rhs; assign rh=push(rhs,rh0,rt0,rh1,rt1);
  wire [29:0] fa = redir?rpc:pcf; assign ia={fa[29:1],3'b0};
  wire pfree; assign irr = pfree|f2stale|redir;
  wire back = irv&irr; assign iv = !f2v|back; wire sent = iv&ir;
  wire rnew = !redir|sent|viaM;
  wire [29:0] nl = {pcf[29:1]+29'd1,1'b0}, np; wire [1:0] nsel; reg rta;
  assign nsel = redir ? {rta,1'b0} : {p0_&q0_|p1_&q1_, p0_&q0_};
  generate for(gn=0;gn<30;gn=gn+1) begin wire rl; if (gn==0) assign rl=1'b0; else assign rl=rnl[gn-1];
    mux8b m({rpc[gn],rtx[gn],rpc[gn],rl,e0[gn],e1[gn],e0[gn],nl[gn]},{redir,nsel},1'b0,np[gn]); end endgenerate
  always @(posedge clk) begin
    if (rnew) begin rta<=(ct0|ct1)&!viaM; rtx<=ct0?ce0[29:0]:ce1[29:0]; rnl<=cand[29:1]+29'd1; rhs<=ch; rt0<=ct0&!viaM; rt1<=ct1&!viaM; rh0<=ch0&!viaM; rh1<=ch1&!viaM; end
    if (redir|sent) pcf<=np; if (redir) hf<=sent?rh:rhs; else if (sent) hf<=push(hf,h0,t0,h1,t1);
    if (sent) begin f2v<=1; f2stale<=0; f2k0<=!fa[0]; f2k1<=!(redir?rt0:t0); f2p0<=redir?rt0:t0; f2p1<=redir?rt1:t1; f2h0<=redir?rh0:h0; f2h1<=redir?rh1:h1; f2l<=fa[29:1]; f2n<=redir; end
    else begin if (back) f2v<=0; if (redir) f2stale<=1; end
  end
  reg f2n; // "where the guess went" is the address that is fetched next
  wire [29:0] f2t = pcf;
  // the notes of each group: its address, and where the guess went
  reg [58:0] notes[0:7]; always @(posedge clk) if (back) begin notes[gid]<={f2l,f2t}; gid<=gid+3'd1; end
  // ---------------------------------------------------------------- P: two words, and may they run together?
  reg pv=0; reg [31:0] p0, p1; reg pk0,pk1,pp0,pp1,phh0,phh1; reg [2:0] pgid;
  assign pfree = !pv|room; wire enq = pv&room&!redir;
  always @(posedge clk) begin
    if (redir) pv<=0; else if (pfree) pv<=irv&!f2stale;
    if (pfree) begin p0<=ird[31:0]; p1<=ird[63:32]; pk0<=f2k0; pk1<=f2k1; pp0<=f2p0; pp1<=f2p1; phh0<=f2h0; phh1<=f2h1; pgid<=gid; end end
  // of an instruction: {it uses the unit for addresses, it must be alone, it must be the first}
  function [2:0] kind(input [31:0] i, input g); reg br,jal,jr,au,mem; begin br=i[6:2]==5'b11000; jal=i[6:2]==5'b11011; jr=i[6:2]==5'b11001; au=i[6:2]==5'b00101;
    mem=!i[6]&!i[4]; kind={br|jal|jr|au|g, jr|(g&!br&!jal), mem|jr|(g&!br&!jal)}; end endfunction
  function pairs(input [4:0] rd, input wr, input [2:0] ka, input [31:0] i, input [2:0] kb);
    pairs = !(wr&((!(i[2]&(i[4]|i[3]))&rd==i[19:15])|(i[5]&!i[2]&rd==i[24:20]))) & !(ka[2]&kb[2]) & !ka[1] & !kb[0]; endfunction
  function legals(input [31:0] i); reg [2:0] f; reg [4:0] o; begin f=i[14:12]; o=i[6:2];
    legals = i[1:0]==3 & (o==5'b11000&(f[2:1]!=1) | o==5'b11011 | o==5'b01101 | o==5'b00101 | o==5'b00000&(f!=3&f!=6&f!=7) | o==5'b01000&(f<3) |
      o==5'b00100&(f==1?i[31:25]==0:f==5?({i[31],i[29:25]}==0):1) | o==5'b01100&({i[31],i[29:25]}==0 & (!i[30]|f==0|f==5))); end endfunction
  function writes(input [31:0] i); writes=!(i[5]&!i[4]&!i[2])&(i[11:7]!=0); endfunction
  wire [2:0] kp0=kind(p0,pp0), kp1=kind(p1,pp1);
  reg [4:0] lrd; reg lwr; reg [2:0] lk;  // the last one that went in
  always @(posedge clk) if (enq) begin if (pk1) begin lrd<=p1[11:7]; lwr<=writes(p1); lk<=kp1; end else begin lrd<=p0[11:7]; lwr<=writes(p0); lk<=kp0; end end
  wire ok0=legals(p0)&pairs(lrd,lwr,lk,p0,kp0), ok1=legals(p1)&pk0?pairs(p0[11:7],writes(p0),kp0,p1,kp1):legals(p1)&pairs(lrd,lwr,lk,p1,kp1);
  // ---------------------------------------------------------------- queue: {unit for addresses, may join, slot, guess taken, table hit, group, insn}
  localparam QW=40; reg [QW-1:0] q[0:3]; reg [3:0] v=0;  // v[i]: there is an instruction at place i
  wire [QW-1:0] in0={kp0[2],ok0,1'b0,pp0,phh0,pgid,p0}, in1={kp1[2],ok1,1'b1,pp1,phh1,pgid,p1};
  wire adv;  // the head may leave
  wire g0_=v[0], g1_=v[1]&q[1][38];
  wire [3:0] vh=v, vs1 = g1_?{2'b0,v[3:2]}:{1'b0,v[3:1]};
  function [3:0] nxt(input [3:0] x, input e, two); reg [3:0] f; begin f={x[2:0],1'b1}&~x; nxt = x|(e?f|(two?{f[2:0],1'b0}:4'd0):4'd0); end endfunction
  wire [3:0] vn1=nxt(vs1,enq,pk0&pk1), vn0=nxt(vh,enq,pk0&pk1), vn=redir?4'd0:adv?vn1:vn0;
  wire [3:0] f1={vs1[2:0],1'b1}&~vs1, f0={vh[2:0],1'b1}&~vh;
  wire [QW-1:0] qn[0:3]; genvar gi, gj;
  generate for(gi=0;gi<4;gi=gi+1) begin
    wire [2:0] sla = vs1[gi] ? {1'b0,g1_,!g1_} : {1'b1,1'b0,!(f1[gi]&pk0)}, slh = vh[gi] ? 3'd0 : {1'b1,1'b0,!(f0[gi]&pk0)};
    wire [2:0] sl = adv ? sla : slh;
    for(gj=0;gj<QW;gj=gj+1) if (gi<2) mux8b m({in1[gj],in0[gj],in1[gj],in0[gj],q[gi+2][gj],q[gi+2][gj],q[gi+1][gj],q[gi][gj]},sl,1'b0,qn[gi][gj]);
      else mux4b m({in1[gj],in0[gj],q[3][gj],q[gi][gj]},{sl[2],sl[0]},qn[gi][gj]);
    always @(posedge clk) q[gi]<=qn[gi];
  end endgenerate
  always @(posedge clk) begin v<=vn; room<=!vn[2]; end
  // ---------------------------------------------------------------- decode
  wire [31:0] i0=q[0][31:0], i1=q[1][31:0];
  wire br0,jal0,jr0,ld0,st0,sh0,wr0,u10,u20,pc0,lui0,au0,lg0,mi0,un0,su0,le0,ri0,lf0; wire [1:0] op0; wire [31:0] im0;
  wire br1,jal1,jr1,ld1,st1,sh1,wr1,u11,u21,pc1,lui1,au1,lg1,mi1,un1,su1,le1,ri1,lf1; wire [1:0] op1; wire [31:0] im1;
  dec d0(i0,br0,jal0,jr0,ld0,st0,sh0,wr0,u10,u20,pc0,lui0,au0,lg0,im0,mi0,un0,op0,su0,le0,ri0,lf0);
  dec d1(i1,br1,jal1,jr1,ld1,st1,sh1,wr1,u11,u21,pc1,lui1,au1,lg1,im1,mi1,un1,op1,su1,le1,ri1,lf1);
  wire [2:0] f0_=i0[14:12], f1_=i1[14:12];
  wire g0=q[0][36], g1=q[1][36];
  // in flight
  reg ev0=0, ev1=0; reg ew0,ew1,elt0,elt1; reg [4:0] er0,er1;
  reg mw0=0,mw1=0; reg [4:0] mr0,mr1; reg ejr=0;
  wire advE;
  wire [4:0] a10=i0[19:15],a20=i0[24:20],a11=i1[19:15],a21=i1[24:20];
  wire [19:0] rk; ffk #(20) fk(clk,1'b1,{qn[1][24:15],qn[0][24:15]},rk); wire [4:0] k10=rk[4:0],k20=rk[9:5],k11=rk[14:10],k21=rk[19:15];
  function [2:0] src_unused(input [4:0] a); src = (ew1&er1==a)?3'd1:(ew0&er0==a)?3'd2:(mw1&mr1==a)?3'd3:(mw0&mr0==a)?{2'b10,mfm}:3'd0; endfunction
  function wt(input [4:0] a); wt = ew1&er1==a ? elt1 : ew0&er0==a&elt0; endfunction
  wire pg0=q[0][39], pg1=q[1][39];
  wire go0 = v[0], go1 = v[1]&q[1][38];
  // it has to wait in E for a load, a shift, or an indirect jump
  wire hz = (u10&wt(k10))|(u20&wt(k20))|go1&((u11&wt(k11))|(u21&wt(k21)))|ejr&(pg0|st0|go1&pg1);
  assign adv = advE;
  // registers: a bank for each write port, and a table that says which bank is the last one
  reg [31:0] ra[0:31], rb[0:31]; initial for(k=0;k<32;k=k+1) begin ra[k]=0; rb[k]=0; end
    function [1:0] byp(input [4:0] a); byp = {(ww1&wr1_==a)|(ww0&wr0_==a), ww1&wr1_==a}; endfunction
  wire [1:0] y10=byp(k10),y20=byp(k20),y11=byp(k11),y21=byp(k21);
  // one unit for addresses
  wire cs = !pg0; wire [31:0] ci = cs?i1:i0; wire [QW-1:0] cq=cs?q[1]:q[0]; wire [58:0] nt=notes[cq[34:32]];
  wire [31:0] cp={nt[58:30],cq[37],2'b0};
  wire [31:0] cim = ci[2]&!ci[3]&ci[4] ? {ci[31:12],12'b0} : ci[3] ? {{12{ci[31]}},ci[19:12],ci[20],ci[30:21],1'b0} : {{20{ci[31]}},ci[7],ci[30:25],ci[11:8],1'b0};
  // ---------------------------------------------------------------- execute
  reg [31:0] mres0,wl0;
  reg eun0,eal0,esu0,ele0,eri0,elf0,elui0,epc0,eun1,eal1,esu1,ele1,eri1,elf1,elui1,epc1; reg [1:0] eop0,eop1; reg [2:0] ef0,ef1;
  reg ehz=0; reg ecy0,ecy1; reg eld=0,est=0,emem=0,eil0=0,eil1=0; reg esent=0, ereq=0, mhold=0, mtake=0;
  reg ecs,ebr,ejal,eg,ect,ehit; reg [31:0] etg,ep4; reg [29:0] eptg,epc; reg eau;
  wire [31:0] A0,B0,C0,A1,B1;  // B0 and B1 are inverted to subtract
  wire [31:0] r0,r1,s0,s1; wire lt0,lt1,gt0,gt1,fi0,fi1; wire [31:0] pcval = eau?etg:ep4;
  exe x0(A0,B0,ecy0,eun0,eal0,eop0,esu0,ele0,eri0,elf0,elui0,epc0,pcval,ef0,r0,s0,lt0,gt0,fi0);
  exe x1(A1,B1,ecy1,eun1,eal1,eop1,esu1,ele1,eri1,elf1,elui1,epc1,pcval,ef1,r1,s1,lt1,gt1,fi1);
  // per slot: {uses "less", uses "equal", inverse}, all 0 if the slot has no branch; the inverse has the guess in it
  reg etl0,ete0,ein0,etl1,ete1,ein1;
  wire mm0 = (lt0&etl0 | (!lt0&!gt0)&ete0) ^ ein0, mm1 = (lt1&etl1 | (!lt1&!gt1)&ete1) ^ ein1;
  wire ne = etg[31:2]!=eptg;
  wire odd = ect&eg&ne&(ebr|ejal);                // the table gave a wrong address: correct it twice
  wire always_ = ealw | odd;  // odd: wrong in any case
  wire mis = mm0|mm1|always_, mis0 = mm0|(always_&!ecs);
  wire tk = ejal | ebr&(mm0^mm1^eg);
  wire live = ev0 & !redir;
  // where an operand comes from: 0 registers, 1 immediate, 2 3 the results of E, 4 5 those of M, 6 itself; with a loaded word, or a wait
  reg [1:0] wa0,wb0,wc0_,wa1,wb1; wire dl; // {it waits, for which slot}
  function [5:0] from(input [4:0] a, input use_, input go, input m, input [1:0] w); // {wait, load, select}
    if (!go) from = (w[1]&m) ? {2'b00,!w[0]&dl,w[0]?3'd5:3'd4} : {w,1'b0,3'd6};
    else if (!use_) from = 6'd1;
    else if (ew1&er1==a) from = {elt1,1'b1,1'b0,3'd3}; else if (ew0&er0==a) from = {elt0,1'b0,1'b0,3'd2};
    else if (mw1&mr1==a) from = {2'b00,1'b0,3'd5}; else if (mw0&mr0==a) from = {2'b00,dl,3'd4}; else from = 6'd0; endfunction
  wire [5:0] ka0=from(k10,!lui0,advE,advM,wa0), kb0=from(k20,u20&!st0,advE,advM,wb0), kc0=from(k20,1'b1,advE,advM,wc0_), ka1=from(k11,1'b1,advE,advM,wa1), kb1=from(k21,u21,advE,advM,wb1);
  reg emi0, emi1; // inverted: until the operand is captured
  wire ni0 = advE ? mi0 : emi0&wb0[1], ni1 = advE ? mi1 : emi1&wb1[1];
  always @(posedge clk) begin wa0<=ka0[5:4]; wb0<=kb0[5:4]; wc0_<=kc0[5:4]; wa1<=ka1[5:4]; wb1<=kb1[5:4]; emi0<=ni0; emi1<=ni1; end
  wire [31:0] wn0, wn1, wf0, wc1; assign dl=mfm;
  operand oa0(clk,ka0[2:0],y10,ra[a10],rb[a10],wf0,wc1,32'd0,r0,r1,wn0,wn1,ka0[3],1'b0,wl0,A0), ob0(clk,kb0[2:0],y20,ra[a20],rb[a20],wf0,wc1,im0,r0,r1,wn0,wn1,kb0[3],ni0,wl0,B0);
  operand oc0(clk,kc0[2:0],y20,ra[a20],rb[a20],wf0,wc1,32'd0,r0,r1,wn0,wn1,kc0[3],1'b0,wl0,C0);
  operand oa1(clk,ka1[2:0],y11,ra[a11],rb[a11],wf0,wc1,32'd0,r0,r1,wn0,wn1,ka1[3],1'b0,wl0,A1), ob1(clk,kb1[2:0],y21,ra[a21],rb[a21],wf0,wc1,im1,r0,r1,wn0,wn1,kb1[3],ni1,wl0,B1);
  // memory port
  assign dv = emem & live & !esent & !ehz; assign da={s0[31:2],2'b0}; assign dwe = est & !s0[31];
  assign ds = ef0[1]?4'hf:ef0[0]?{{2{s0[1]}},{2{!s0[1]}}}:{s0[1]&s0[0],s0[1]&!s0[0],!s0[1]&s0[0],!s0[1]&!s0[0]};
  wire [31:0] sd = {ef0[1]?C0[31:24]:s0[1]?(s0[0]?C0[7:0]:C0[15:8]):C0[31:24], ef0[1]?C0[23:16]:s0[1]?C0[7:0]:C0[23:16], (!ef0[1]&!s0[1]&s0[0])?C0[7:0]:C0[15:8], C0[7:0]};
  assign dd = sd;
  wire advM; assign advE = advM & !ehz & !(ereq&!dr);
  reg mjr=0; wire jmis; reg [29:0] mjt,mpc; reg modd=0, mtk;
  reg [29:0] ecand; reg eto, ealw=0;
  assign cand = (mjr|modd) ? mjt : ecand; assign look = ecand; assign viaM = mjr|modd; assign ch = {nhr[4:0], mjr|modd|eto};
  // ---------------------------------------------------------------- memory, write
  reg mmem=0, mld=0, mdev=0, mil=0, msent=0, mwes, mgot=0; reg [2:0] mf; reg [3:0] mn0,mn1; reg mtu0,mtu1,mx0,mx1; reg [31:0] msd,mdv; reg [3:0] mse; reg [29:0] mptg; reg mg; wire [31:0] lv0,z0,z1,dv1; align al(drd,mf,mres0[1:0],lv0); align ad(mrd,mf,mres0[1:0],dv1);
  reg [31:0] mres1; last l0(mres0,mn0,mtu0,mx0,z0); last l1(mres1,mn1,mtu1,mx1,z1);
  assign jmis = mjr & !(mg & mjt==mptg) | modd&mtk;
  assign mv = mdev&!msent; assign ma={mres0[31:2],2'b0}; assign md=msd; assign ms=mse; assign mwe=mwes; assign mrr=mdev&msent&!mgot;
  assign advM = !(mmem&!drv) & !mhold; assign drr = mtake;
  assign wn0 = z0; assign wn1=z1; wire mfm = mld&!mdev;
  reg ww0=0,ww1=0,wfm,wsame; reg [4:0] wr0_,wr1_; reg [31:0] wd0,wd1; assign wf0=wfm?wl0:wd0; assign wc1=wd1;
  // ---------------------------------------------------------------- what the branches did
  reg uv=0,utk,uhit; reg [29:0] upc,utg; reg uv2=0; reg [6:0] ux2; reg u2s,u2t; reg [1:0] u2c;
  wire up = uv&(utk|uhit); assign nhr = up?{hr[4:0],utk}:hr; wire [6:0] ux; where wu(upc,hr,ux);
  reg [1:0] nc; always @* begin nc=u2c; if (u2t) nc=(u2c==2'b11)?2'b11:u2c+2'd1; else nc=(u2c==0)?2'd0:u2c-2'd1; end
  // counters are kept as (count xor 2), so that zero is "likely, not sure"
  always @(posedge clk) begin
    uv<=0; if (advE&live&ect) begin uv<=1; utk<=tk; upc<=epc; utg<=etg[31:2]; uhit<=ehit; end
    if (advM&mjr) begin uv<=1; utk<=1; upc<=mpc; utg<=mjt; uhit<=mg|jmis; end
    if (up) hr<=nhr;
    uv2<=up; ux2<=ux; u2s<=upc[0]; u2t<=utk; u2c<=(upc[0]?c1[ux]:c0[ux])^2'b10;
    if (uv2&!u2s) begin c0[ux2]<=nc^2'b10; lk0[ux2]<=!nc[1]; end
    if (uv2& u2s) begin c1[ux2]<=nc^2'b10; lk1[ux2]<=!nc[1]; end
    if (uv&utk&!upc[0]) b0[upc[4:1]]<={~(upc[10:5]^upc[16:11]^{1'b0,upc[21:17]}),utg};
    if (uv&utk& upc[0]) b1[upc[4:1]]<={~(upc[10:5]^upc[16:11]^{1'b0,upc[21:17]}),utg};
  end
  always @(posedge clk) begin
    redir <= (advE&live&mis&!jmis)|(advM&jmis)|(redir&!sent); if (rnew) rpc<=cand;
    // decode to execute
    if (advE) begin
      ev0<=go0&!redir&!jmis; ev1<=go1&!redir&!jmis; ew0<=go0&wr0&!redir; ew1<=go1&wr1&!redir; er0<=i0[11:7]; er1<=i1[11:7]; elt0<=ld0|sh0; elt1<=sh1;
      ecy0<=mi0; ecy1<=mi1;eun0<=un0;eal0<=i0[30];esu0<=su0&!pc0;ele0<=le0;eri0<=ri0;elf0<=lf0;elui0<=lui0;epc0<=pc0;eop0<=op0;ef0<=i0[14:12];
      eun1<=un1;eal1<=i1[30];esu1<=su1&!pc1;ele1<=le1;eri1<=ri1;elf1<=lf1;elui1<=lui1;epc1<=pc1;eop1<=op1;ef1<=i1[14:12];
      ehz<=hz&go0&!redir&!jmis;
      eld<=ld0; est<=st0; emem<=(ld0|st0)&go0&!redir&!jmis; ejr<=jr0&go0&!redir; eil0<=!lg0; eil1<=!lg1; esent<=0; ereq<=(ld0|st0)&go0&!redir&!jmis;
      ecs<=cs; ebr<=cs?br1:br0; ejal<=cs?jal1:jal0; eau<=cs?au1:au0; eg<=cs?g1:g0; ehit<=cq[35]; 
      ect<=go0&!redir&!jmis&(cs?go1&(br1|jal1):!jr0&(br0|jal0|g0));
      etl0<=!cs&br0&f0_[2]; ete0<=!cs&br0&!f0_[2]; ein0<=!cs&br0&(f0_[0]^g0); etl1<=cs&go1&br1&f1_[2]; ete1<=cs&go1&br1&!f1_[2]; ein1<=cs&go1&br1&(f1_[0]^g1);
      ecand<=cp[31:2]+((cs?g1:g0)?30'd1:cim[31:2]); eto<=!(cs?g1:g0); ealw<=go0&!redir&!jmis&(cs?go1&jal1&!g1:!jr0&(jal0?!g0:g0&!br0));
      etg<=cp+cim; ep4<=cp+32'd4; eptg<=nt[29:0]; epc<=cp[31:2];
    end else begin
      if (advM) ehz<=0;
      if (dv&dr) begin esent<=1; ereq<=0; end if (redir|(advM&jmis)) begin ev0<=0; ev1<=0; ew0<=0; ew1<=0; emem<=emem&(esent|(dv&dr)); ereq<=0; ect<=0; ealw<=0; ejr<=0; end
    end
    // execute to memory
    if (advE) begin
      mw0<=live&ew0&!jmis; mw1<=live&ev1&ew1&!jmis&!mis0; mr0<=er0; mr1<=er1; mres0<=r0; mres1<=r1; mptg<=eptg; mjt<=ejr?s0[31:2]:etg[31:2]; mpc<=epc; mg<=eg;
      mmem<=(dv&dr)|(emem&esent); mld<=eld; mdev<=emem&live&s0[31]&!jmis; mil<=live&!jmis&eil0; mjr<=live&!jmis&ejr; modd<=live&!jmis&odd; mtk<=tk; msent<=0; mgot<=0; mwes<=est;
      mtake<=((dv&dr)|(emem&esent))&!(emem&live&s0[31]&!jmis);
      mhold<=(emem&live&s0[31]&!jmis)|(live&!jmis&eil0);
      mf<=ef0; mn0<=elt0&!emem?B0[3:0]:4'd0; mn1<=elt1?B1[3:0]:4'd0; mtu0<=elf0; mtu1<=elf1; mx0<=fi0; mx1<=fi1; msd<=sd; mse<=ds;
    end else if (advM) begin mw0<=0; mw1<=0; mmem<=0; mld<=0; mdev<=0; mjr<=0; modd<=0; mhold<=0; mtake<=0; mil<=0; end
    else begin if (mv&mr) msent<=1; if (mrv&mrr) begin mgot<=1; mhold<=mil; mtake<=mmem; mres0<=dv1; end end
    // write
    if (advM) begin wd0<=wn0; wd1<=wn1; wl0<=lv0; wfm<=mfm; wsame<=mw0&mw1&(mr0==mr1); wr0_<=mr0; wr1_<=mr1; end
    ww0<=advM&mw0; ww1<=advM&mw1;
    if (ww0&!wsame) ra[wr0_]<=wf0^rb[wr0_];
    if (ww1) rb[wr1_]<=wc1^ra[wr1_];
`ifdef TRACE
    $display("C pcf=%x redir=%b rpc=%x f2v=%b st=%b v=%b room=%b irv=%b ev=%b%b ejr=%b advE=%b advM=%b mmem=%b drv=%b mdev=%b mil=%b mjr=%b jmis=%b go=%b%b i0=%x",{pcf,2'b0},redir,{rpc,2'b0},f2v,f2stale,v,room,irv,ev0,ev1,ejr,advE,advM,mmem,drv,mdev,mil,mjr,jmis,go0,go1,i0);
    if (ww0) $display("%0d %x", wr0_, wf0);
    if (ww1) $display("%0d %x", wr1_, wd1);
`endif
  end
endmodule

// the same names for the ports as in the proved netlists
module top(input clk,
  output ibus_req_valid, input ibus_req_ready, output [31:0] ibus_req_addr, input ibus_resp_valid, output ibus_resp_ready, input [63:0] ibus_resp_data,
  output dbus_req_valid, input dbus_req_ready, output [31:0] dbus_req_addr, dbus_req_data, output [3:0] dbus_req_sel, output dbus_req_we,
  input dbus_resp_valid, output dbus_resp_ready, input [31:0] dbus_resp_data,
  output mmio_req_valid, input mmio_req_ready, output [31:0] mmio_req_addr, mmio_req_data, output [3:0] mmio_req_sel, output mmio_req_we,
  input mmio_resp_valid, output mmio_resp_ready, input [31:0] mmio_resp_data);
  dual core(clk, ibus_req_valid, ibus_req_ready, ibus_req_addr, ibus_resp_valid, ibus_resp_ready, ibus_resp_data,
    dbus_req_valid, dbus_req_ready, dbus_req_addr, dbus_req_data, dbus_req_sel, dbus_req_we, dbus_resp_valid, dbus_resp_ready, dbus_resp_data,
    mmio_req_valid, mmio_req_ready, mmio_req_addr, mmio_req_data, mmio_req_sel, mmio_req_we, mmio_resp_valid, mmio_resp_ready, mmio_resp_data);
endmodule
