"""limits.py DIR [WORD ...]: what clock does each structure reach on an ECP5?  Small circuits, one for each question, placed and routed by nextpnr (3 seeds).

Only those whose name has one of the WORDs, or all.  Registers are before and after each circuit, and nothing else is on the chip: a real design is slower.
YOSYS, NEXTPNR: the programs.  JOBS: how many at a time."""
import concurrent.futures as cf, os, re, subprocess, sys
Y, N = os.environ.get('YOSYS', 'yowasp-yosys'), os.environ.get('NEXTPNR', 'yowasp-nextpnr-ecp5')

def wrap(n, m, body):  # `a` (n bits) comes from registers, `z` (m bits) goes into registers
    return f'''module top(input clk, input si, output so);
(* keep *) reg [{n-1}:0] a; always @(posedge clk) a <= {{a[{n-2}:0], si}};
wire [{m-1}:0] z; (* keep *) reg [{m-1}:0] r; reg [{m-1}:0] o; assign so = o[{m-1}];
always @(posedge clk) begin r <= z; o <= {{o[{m-2}:0], 1'b0}} ^ r; end
{body}
endmodule'''

C = {}
for k in range(1, 7):  # k tables one after the other; each reads 4 bits of the 8 around it
    s, w = '', 'a'
    for j in range(k):
        s += f'(* keep *) wire [31:0] w{j};\n' + ''.join(f'(* keep *) LUT4 #(.INIT(16\'h6996)) l{j}_{i}(.A({w}[{i}]),.B({w}[{(i+1)%32}]),.C({w}[{(i+3)%32}]),.D({w}[{(i+7)%32}]),.Z(w{j}[{i}]));\n' for i in range(32)); w = f'w{j}'
    C[f'levels {k}'] = wrap(32, 32, s + f'assign z = {w};')
for w in (8, 16, 24, 32, 64): C[f'adder {w}'] = wrap(2 * w, w, f'assign z = a[{w-1}:0] + a[{2*w-1}:{w}];')
for w in (16, 32): C[f'compare {w}, equal'] = wrap(2 * w, 2, f'assign z = {{2{{a[{w-1}:0] == a[{2*w-1}:{w}]}}}};')
for n in (4, 8, 16, 32, 64, 128, 256): C[f'fan-out {n}, tables'] = wrap(n + 1, n, f'assign z = a[{n}:1] & {{{n}{{a[0]}}}};')
for n in (16, 64, 256): C[f'fan-out {n}, enable'] = wrap(n + 1, n, 'assign z = q;' + f'(* keep *) reg [{n-1}:0] q; always @(posedge clk) if (a[0]) q <= a[{n}:1];')
for k in (2, 4, 8, 16):
    s = k.bit_length() - 1; C[f'choice of {k} words'] = wrap(32 * k + s, 32, f'wire [{32*k-1}:0] d = a[{32*k+s-1}:{s}]; assign z = d[32*a[{s-1}:0] +: 32];')
for n, st in ((1, (16, 8, 4, 2, 1)), (2, (16, 8, 4)), (3, (16, 8))):
    b, w = '', 'a[31:0]'
    for i, k in enumerate((16, 8, 4, 2, 1)):
        b += f'wire [31:0] s{i} = a[{32+i}] ? {{{k}\'b0, {w if i else "a"}[31:{k}]}} : {w};\n'; w = f's{i}'
        if n == 2 and i == 2 or n == 3 and i in (1, 3): b += f'reg [31:0] p{i}; always @(posedge clk) p{i} <= s{i};\n'; w = f'p{i}'
    C[f'shifter 32, {n} stages'] = wrap(37, 32, b + f'assign z = {w};')
def block(reg, body, old=False):  # 1024 words of 18 bits: write on side A, read on side B
    pin = lambda p, n, v: ''.join(f'.{p}{i}({v(i)}),' for i in range(n)); zero = lambda i: "1'b0"
    return wrap(41, 18, f"""wire [17:0] q; DP16KD #(.DATA_WIDTH_A(18), .DATA_WIDTH_B(18), .REGMODE_B("{'OUTREG' if reg else 'NOREG'}"), .WRITEMODE_A("{'READBEFOREWRITE' if old else 'NORMAL'}"), .CSDECODE_A("0b000"), .CSDECODE_B("0b000"), .GSR("AUTO")) m (
{pin('DIA', 18, lambda i: f'a[{i}]')}{pin('ADA', 14, lambda i: f'a[{14+i}]' if i > 3 else "1'b1" if i < 2 else "1'b0")}{pin('ADB', 14, lambda i: f'a[{24+i}]' if i > 3 else "1'b0")}{pin('CSA', 3, zero)}{pin('CSB', 3, zero)}{pin('DOB', 18, lambda i: f'q[{i}]')}
.CEA(1'b1), .CEB(1'b1), .OCEA(1'b1), .OCEB(1'b1), .CLKA(clk), .CLKB(clk), .WEA(a[38]), .WEB(1'b0), .RSTA(1'b0), .RSTB(1'b0));\n""" + body)
two = "(* keep *) wire [17:0] v = q ^ {q[8:0], q[17:9]} & {18{a[39]}}; "
C['block memory'] = block(0, 'assign z = q;'); C['block memory, 2 tables'] = block(0, two + 'assign z = v ^ {v[3:0], v[17:4]} & {18{a[40]}};')
C['block memory, output register'] = block(1, 'assign z = q;'); C['block memory, output register, 2 tables'] = block(1, two + 'assign z = v ^ {v[3:0], v[17:4]} & {18{a[40]}};')
C['small memory 16 x 32'] = wrap(41, 32, '(* ram_style="distributed" *) reg [31:0] m [0:15]; always @(posedge clk) if (a[40]) m[a[3:0]] <= a[39:8]; assign z = m[a[7:4]];')
C['small memory 32 x 32'] = wrap(43, 32, '(* ram_style="distributed" *) reg [31:0] m [0:31]; always @(posedge clk) if (a[42]) m[a[4:0]] <= a[41:10]; assign z = m[a[9:5]];')
def loop(ops, ways, wide=32, stages=1):  # results that go back to the operands in the next cycle
    b = ''.join(f'(* keep *) reg [{wide-1}:0] x{i};\n' for i in range(ops)); n = (ops + 1) // 2
    b += ''.join(f'wire [{wide-1}:0] s{j} = x{2*j} + {f"x{2*j+1}" if 2*j+1 < ops else f"a[{wide-1}:0]"};\n' for j in range(n))
    if stages == 2: b += ''.join(f'reg [{wide-1}:0] t{j}; always @(posedge clk) t{j} <= s{j};\n' for j in range(n))
    r = 't' if stages == 2 else 's'
    for i in range(ops):
        c = [f'{r}{j}' for j in range(n)] + [f'{{a[{k+i}:0], a[63:{k+i+1}]}}' for k in range(ways - n)]; e = c[-1]
        for k in range(len(c) - 1): e = f'a[{64 + 2*i + k}] ? {c[k]} : ({e})'
        b += f'always @(posedge clk) x{i} <= {e};\n'
    return wrap(80, wide, b + 'assign z = ' + ' ^ '.join(f'{r}{j}' for j in range(n)) + ';')
C['loop: 32-bit sum to 1 operand'] = loop(1, 2)
C['loop: 32-bit sum to 2 operands'] = loop(2, 2)
C['loop: two 32-bit sums to 4 operands'] = loop(4, 3)
C['loop: 16-bit sum to 2 operands'] = loop(2, 2, 16)
C['no loop: two 32-bit sums, a register, 4 operands'] = loop(4, 3, 32, 2)

def core(ways):
    """The middle of a processor with two instructions per cycle: two adders and logic, 5 operands of `ways` choices with their selects from registers, and the values of each operand from its own registers."""
    # each word has its own input: with the bits of `a` alone, synthesis merges all these registers into `a`
    b = 'reg [15:0] c; always @(posedge clk) c <= a[15:0] ^ a[31:16];\n'
    b += ''.join(f'(* keep *) reg [31:0] f{i}; reg [31:0] x{i}; reg [2:0] s{i}; always @(posedge clk) begin f{i} <= {{f{i}[30:0], a[{i}] ^ a[{i+9}]}}; s{i} <= a[{20+3*i} +: 3] & a[{3*i} +: 3]; end\n' for i in range(5))
    b += '(* keep *) reg [31:0] e0, e1; always @(posedge clk) begin e0 <= {e0[30:0], a[6] ^ a[17]}; e1 <= {e1[30:0], a[7] ^ a[19]}; end\n'
    b += ''.join(f'wire [31:0] y{j} = x{p} + x{q}; wire [31:0] l{j} = c[{4*j}] ? (c[{4*j+1}] ? x{p} & x{q} : x{p} | x{q}) : c[{4*j+1}] ? x{p} ^ x{q} : e{j};\n' for j, p, q in ((0, 0, 1), (1, 3, 4)))
    for i in range(5):
        v = [f'f{i}', 'y0', 'y1', 'l0', 'l1', 'e0', 'e1', f'x{i}'][:ways] + [f'f{i}'] * (8 - ways)
        b += f'always @(posedge clk) case (s{i}) ' + ' '.join(f'3\'d{k}: x{i} <= {w};' for k, w in enumerate(v)) + ' endcase\n'
    return wrap(40, 32, b + 'assign z = y0 ^ y1 ^ x2;')
C['core: two units, 5 operands of 8 choices'] = core(8)
C['core: two units, 5 operands of 5 choices'] = core(5)

def run(name):
    f = re.sub(r'\W+', '_', name); open(f + '.v', 'w').write(C[name])
    y = subprocess.run([Y, '-q', '-p', f'read_verilog +/ecp5/cells_bb.v; read_verilog -overwrite {f}.v; synth_ecp5 -top top -json {f}.json; tee -o {f}.stat stat'], capture_output=True, text=True)
    if y.returncode: return name, [], (y.stderr + y.stdout)[-300:]
    r = []
    for s in (1, 2, 3):
        p = subprocess.run([N, *'--85k --speed 8 --freq 450 --lpf-allow-unconstrained --timing-allow-fail --seed'.split(), str(s), '--json', f + '.json'], capture_output=True, text=True)
        m = re.findall(r'Max frequency for clock.*?: ([0-9.]+) MHz', p.stderr + p.stdout)
        if not m: return name, r, (p.stderr + p.stdout)[-300:]
        r.append(float(m[-1])); open(f'{f}.{s}.log', 'w').write(p.stderr + p.stdout)
    return name, r, ''

if __name__ == '__main__':
    os.makedirs(sys.argv[1], exist_ok=True); os.chdir(sys.argv[1]); names = [n for n in C if len(sys.argv) < 3 or any(w in n for w in sys.argv[2:])]
    with cf.ThreadPoolExecutor(int(os.environ.get('JOBS', 4))) as e:
        for n, r, bad in e.map(run, names): print(f'{n:50s}', f'{max(r):6.0f} MHz at best {sorted(r)[1]:6.0f} in the middle' if len(r) == 3 else bad, flush=True)
