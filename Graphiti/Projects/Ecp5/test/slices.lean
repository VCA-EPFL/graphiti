import Graphiti.Projects.Ecp5.Slice

/-!
`lake env lean --run slices.lean COUNT SEED` writes slices with random settings as Verilog: `mine<n>` has the cells of `Slice.lean`, `gold<n>` the
models that Yosys has for its parts (`LUT4`, `CCU2C`, `PFUMX`, `L6MUX21`, `TRELLIS_DPR16X4`, `TRELLIS_FF`).  `slices.sh` proves that they are equal.  Nothing here is part of a proof.
-/

open Graphiti.Ecp5 Graphiti.RTLIL.Json

def bit : Bit → String | .net n => s!"w{n}" | .one => "1'b1" | _ => "1'b0"

def cat (l : List Bit) : String := "{" ++ ", ".intercalate (l.reverse.map bit) ++ "}"

def cell (c : Cell) : String := match c.spec with
  | .lut w t a [y] => s!"  wire [{2 ^ w - 1}:0] t{bit y} = {2 ^ w}'d{t}; assign {bit y} = t{bit y}[{cat a}];\n"
  | .sdffe 1 true true p v [c] [d] [e] [r] [q] =>
    s!"  reg r{bit q} = {v}; assign {bit q} = r{bit q}; always @(posedge {bit c}) if ({bit r}) r{bit q} <= {v}; else if ({if p then "" else "!"}{bit e}) r{bit q} <= {bit d};\n"
  | .mem 1 16 0 4 init [wr] [rd] =>
    let q := cat rd.dataBits
    let m := "m" ++ (q.drop 2).dropEnd 1
    s!"  reg [15:0] {m} = 16'd{(init.map fun b => if b.2.2 then 2 ^ b.1 else 0).sum}; assign {q} = {m}[{cat rd.addrBits}]; always @(posedge {cat wr.clkBits}) if ({cat wr.enBits}) {m}[{cat wr.addrBits}] <= {cat wr.dataBits};\n"
  | _ => "error\n"

def pick {α : Type} (a : α) (l : List α) : IO α := do return l.getD (← IO.rand 0 l.length) a

def coin (n : Nat) : IO Bool := do return (← IO.rand 0 (n - 1)) = 0

def randomReg : IO (Option Reg) := do
  let r : Reg := ⟨← coin 2, ← coin 2⟩
  return if ← coin 4 then none else some r

def randomHalf : IO Half := do
  let ones ← (List.range 4).filterM fun _ => coin 4
  let table ← IO.rand 0 65535
  let inject ← coin 4
  let reg ← randomReg
  return { table, ones, inject, reg }

def main : List String → IO Unit
  | [count, seed] => do
    IO.setRandSeed seed.toNat!
    let o := tile 0 0
    for n in List.range count.toNat! do
      let mode ← pick Mode.logic [.carry, .memory]
      let k ← IO.rand 0 (if mode = .memory then 1 else 3)
      let lo ← randomHalf
      let hi ← randomHalf
      let enable ← pick Enable.never [.always, .wire, .inverted]
      let write ← pick Enable.never [.always, .wire]
      let s : Slice := { mode, lo, hi, enable, write }
      let w := fun (n : Nat) => s!"w{n}"
      let i := 2 * k
      let ins := ((List.range 4).flatMap fun j => [pin o i j, pin o (i + 1) j]) ++ [pinM o i, pinM o (i + 1), pinF o i, pinF o (i + 1), pinCE o k, pinCLK o k,
        pinLSR o k, carryIn o k, wideA o k, wideB o k] ++ (if mode = .memory then [o + 89, o + 91] ++ (List.range 4).flatMap fun j => [pin o 4 j, pin o 5 j] else [])
      let regs := s.regs k
      let outs := [outF o i, outF o (i + 1), outX o i, outX o (i + 1)] ++ (if s.mode = .carry then [carryOut o k] else []) ++ regs.map (outQ o ·.1)
      let ports := s!"({", ".intercalate (ins.eraseDups.map ("input " ++ w ·) ++ (outs.map ("output " ++ w ·)))});\n"
      let inside := if s.mode = .carry then s!"  wire {", ".intercalate ([insideP o i, insideP o (i + 1), insideG o i, insideG o (i + 1), carryMid o k].map w)};\n" else ""
      IO.print s!"module mine{n}{ports}{inside}{String.join ((s.cells o k).map cell)}endmodule\n"
      let p := fun (h : Half) (i j : Nat) => if j ∈ h.ones then "1'b1" else w (pin o i j)
      let comb := fun (h : Half) (z i : Nat) =>
        s!"  LUT4 #(.INIT(16'd{h.table})) c{z}(.A({p h i 0}), .B({p h i 1}), .C({p h i 2}), .D({p h i 3}), .Z({w (outF o i)}));\n"
      let inj := fun (h : Half) => if h.inject then "YES" else "NO"
      let (l, h) := (s.lo, s.hi)
      let carry := s!"  CCU2C #(.INIT0(16'd{l.table}), .INIT1(16'd{h.table}), .INJECT1_0(\"{inj l}\"), .INJECT1_1(\"{inj h}\")) c(.CIN({w (carryIn o k)}), .A0({p l i 0}), .B0({p l i 1}), .C0({p l i 2}), .D0({p l i 3}), .A1({p h (i + 1) 0}), .B1({p h (i + 1) 1}), .C1({p h (i + 1) 2}), .D1({p h (i + 1) 3}), .S0({w (outF o i)}), .S1({w (outF o (i + 1))}), .COUT({w (carryOut o k)}));\n"
      let wide := s!"  PFUMX x0(.ALUT({w (outF o (i + 1))}), .BLUT({w (outF o i)}), .C0({w (pinM o i)}), .Z({w (outX o i)}));\n  L6MUX21 x1(.D0({w (wideA o k)}), .D1({w (wideB o k)}), .SD({w (pinM o (i + 1))}), .Z({w (outX o (i + 1))}));\n"
      let en := match s.enable with | .never => "0" | .always => "1" | .wire => "CE" | .inverted => "INV"
      let ff := fun (r : Nat × Reg) => s!"  TRELLIS_FF #(.GSR(\"DISABLED\"), .CEMUX(\"{en}\"), .REGSET(\"{if r.2.set then "SET" else "RESET"}\")) r{r.1}(.CLK({w (pinCLK o k)}), .LSR({w (pinLSR o k)}), .CE({w (pinCE o k)}), .DI({w (if r.2.direct then pinM o r.1 else pinF o r.1)}), .M(1'b0), .Q({w (outQ o r.1)}));\n"
      -- as nextpnr connects it: the address of a read is D, B, C, A, and a write comes through slice C; each half has its own digit of the data
      let bitOf := fun (h : Half) (a : Nat) => h.table.testBit (a / 8 % 2 + 2 * (a / 2 % 2) + 4 * (a / 4 % 2) + 8 * (a % 2))
      let we := match s.write with | .never => "0" | .always => "1" | _ => "WRE"
      let memory := fun (h : Half) (z i : Nat) =>
        s!"  wire [3:0] do{z}; assign {w (outF o i)} = do{z}[{i}]; TRELLIS_DPR16X4 #(.WREMUX(\"{we}\"), .INITVAL(64'd{((List.range 16).map fun a => if bitOf h a then 2 ^ (4 * a + i) else 0).sum})) c{z}(.DI(\{{w (pin o 5 1)}, {w (pin o 5 3)}, {w (pin o 5 0)}, {w (pin o 5 2)}}), .WAD(\{{w (pin o 4 0)}, {w (pin o 4 2)}, {w (pin o 4 1)}, {w (pin o 4 3)}}), .WRE({w (o + 91)}), .WCK({w (o + 89)}), .RAD(\{{p h i 0}, {p h i 2}, {p h i 1}, {p h i 3}}), .DO(do{z}));\n"
      let tables := if s.mode = .memory then memory l 0 i ++ memory h 1 (i + 1) else if s.mode = .carry then carry else comb l 0 i ++ comb h 1 (i + 1)
      IO.print s!"module gold{n}{ports}{tables}{wide}{String.join (regs.map ff)}endmodule\n"
  | _ => IO.eprintln "slices.lean COUNT SEED"
