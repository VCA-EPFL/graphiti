/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Core.Trace
import Graphiti.Projects.RTLIL.StreamSemantics
import Graphiti.Projects.RTLIL.DownliftRV

/-!
# Generalized RV32I Processor Specification & Wishbone Downlift

Implements a modular, pure RV32I processor specification in Graphiti (inspired by
Thomas Bourgeat's MIT thesis, *Architectural Specifications for Verifying Processors*),
with separate instruction (`ibus`) and data (`dbus`) channels, plus a cycle-accurate
Wishbone wire-level downlift (`downliftWishbone`) matching `olofk/serv`'s 11 Wishbone
bus ports:

1. **Pure RV32I Base ISA Semantics (all 37 base instructions, no CSR/MDU/C):**
   - `RV32IState`, `DMemReq`, `decodeRV32I`, `execAluOp`, `execBranch`,
     `loadSel`, `loadExtract`, `storeFormat`, `execNonMem`, `execRV32I`.
2. **Modular Graphiti `StringModule` Components:**
   - `multicycleRV32I`: clean 1-instruction-at-a-time multicycle RV32I machine.
   - `randomLdIbus`, `randomLdDbus`: speculative/prefetch read-only generators & sinks.
   - `ibusLoadBuffer` (`LB_I`), `dbusLoadBuffer` (`LB_D`): tagged architectural/speculative
     request multiplexers & response demultiplexers.
   - `dbusStoreBuffer` (`SB`): FIFO store buffer with byte-accurate store-to-load forwarding
     and asynchronous drain.
   - `generalizedRV32ISpec`: Graphiti network composing all six modules via `Module.product`
     and `Module.connect'`, exposing the same 4 external ports (`ibus_req`, `ibus_resp`,
     `dbus_req`, `dbus_resp`).
   - `multicycleRV32I_refines_generalizedSpec`:
     `multicycleRV32I initRegs ⊑ generalizedRV32ISpec initRegs` in native Graphiti `⊑`.
3. **Wishbone Wire-Level Downlift (`downliftWishbone`):**
   - Exposes SERV's exact 11 Wishbone signals (`o_ibus_adr`, `o_ibus_cyc`, `i_ibus_rdt`,
     `i_ibus_ack`, `o_dbus_adr`, `o_dbus_dat`, `o_dbus_sel`, `o_dbus_we`, `o_dbus_cyc`,
     `i_dbus_rdt`, `i_dbus_ack`).
   - `statelessIO_downliftWishbone`: `StatelessIO (downliftWishbone spec)`.
   - `downliftWishbone_monotone`:
     `spec₁ ⊑ spec₂ → downliftWishbone spec₁ ⊑_sync downliftWishbone spec₂`.
   - `multicycleRV32I_wishbone_refines_generalized`:
     `downliftWishbone (multicycleRV32I initRegs) ⊑_sync downliftWishbone (generalizedRV32ISpec initRegs)`.
-/

open Batteries (AssocList)

namespace Graphiti.RTLIL.GeneralizedRV32ISpec

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.DownliftRV

/-! ## Part 1: Pure RV32I Base ISA Semantics (37 Instructions) -/

/-- Architectural register file and program counter for pure RV32I. -/
structure RV32IState where
  pc   : BitVec 32
  regs : Fin 32 → BitVec 32

/-- Read register `r`, enforcing hardwired `x0 = 0`. -/
def readReg (regs : Fin 32 → BitVec 32) (r : BitVec 5) : BitVec 32 :=
  if r == 0#5 then 0#32 else regs ⟨r.toNat, r.isLt⟩

/-- Write value `v` to register `rd`, ignoring writes to `x0`. -/
def writeReg (regs : Fin 32 → BitVec 32) (rd : BitVec 5) (v : BitVec 32) :
    Fin 32 → BitVec 32 :=
  if rd == 0#5 then regs
  else fun idx => if idx.val == rd.toNat then v else regs idx

@[simp] theorem readReg_zero (regs : Fin 32 → BitVec 32) :
    readReg regs 0#5 = 0#32 := by
  simp [readReg]

@[simp] theorem writeReg_zero (regs : Fin 32 → BitVec 32) (v : BitVec 32) :
    writeReg regs 0#5 v = regs := by
  simp [writeReg]

theorem readReg_writeReg_eq (regs : Fin 32 → BitVec 32) (rd : BitVec 5) (v : BitVec 32)
    (hne : rd ≠ 0#5) :
    readReg (writeReg regs rd v) rd = v := by
  simp [readReg, writeReg, hne]

theorem readReg_writeReg_ne (regs : Fin 32 → BitVec 32) (rd rs : BitVec 5) (v : BitVec 32)
    (hne : rs ≠ rd) :
    readReg (writeReg regs rd v) rs = readReg regs rs := by
  have hnat : rs.toNat ≠ rd.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  by_cases h0 : rd = 0#5 <;> by_cases h1 : rs = 0#5 <;> simp [readReg, writeReg, h0, h1, hnat]

/-- Data-memory transaction request matching Wishbone `o_dbus_adr/dat/sel/we`. -/
structure DMemReq where
  addr  : BitVec 32
  wdata : BitVec 32
  sel   : BitVec 4
  we    : Bool
  deriving DecidableEq, Repr

/-- The 10 RV32I integer ALU operations (shared between `OP` and `OP-IMM`). -/
inductive AluOp where
  | add | sub | sll | slt | sltu | xor | srl | sra | or | and
  deriving DecidableEq, Repr

/-- The 6 RV32I conditional branch comparisons. -/
inductive BranchOp where
  | beq | bne | blt | bge | bltu | bgeu
  deriving DecidableEq, Repr

/-- The 5 RV32I load widths / signedness modes. -/
inductive LoadOp where
  | lb | lh | lw | lbu | lhu
  deriving DecidableEq, Repr

/-- The 3 RV32I store widths. -/
inductive StoreOp where
  | sb | sh | sw
  deriving DecidableEq, Repr

/-- Decoded representation of all 37 pure RV32I base instructions. -/
inductive RV32IInsn where
  | lui    (rd : BitVec 5) (imm : BitVec 32)
  | auipc  (rd : BitVec 5) (imm : BitVec 32)
  | jal    (rd : BitVec 5) (imm : BitVec 32)
  | jalr   (rd rs1 : BitVec 5) (imm : BitVec 32)
  | branch (op : BranchOp) (rs1 rs2 : BitVec 5) (imm : BitVec 32)
  | load   (op : LoadOp) (rd rs1 : BitVec 5) (imm : BitVec 32)
  | store  (op : StoreOp) (rs1 rs2 : BitVec 5) (imm : BitVec 32)
  | opImm  (op : AluOp) (rd rs1 : BitVec 5) (imm : BitVec 32)
  | opReg  (op : AluOp) (rd rs1 rs2 : BitVec 5)
  deriving DecidableEq, Repr

/-- Sign-extended I-type immediate (`insn[31:20]`). -/
def immI (insn : BitVec 32) : BitVec 32 :=
  (insn.extractLsb' 20 12).signExtend 32

/-- Sign-extended S-type immediate (`{insn[31:25], insn[11:7]}`). -/
def immS (insn : BitVec 32) : BitVec 32 :=
  ((insn.extractLsb' 25 7) ++ (insn.extractLsb' 7 5)).signExtend 32

/-- Sign-extended B-type immediate (`{insn[31], insn[7], insn[30:25], insn[11:8], 0}`). -/
def immB (insn : BitVec 32) : BitVec 32 :=
  ((insn.extractLsb' 31 1) ++ (insn.extractLsb' 7 1) ++
   (insn.extractLsb' 25 6) ++ (insn.extractLsb' 8 4) ++ 0#1).signExtend 32

/-- U-type upper immediate (`{insn[31:12], 12'b0}`). -/
def immU (insn : BitVec 32) : BitVec 32 :=
  (insn.extractLsb' 12 20) ++ 0#12

/-- Sign-extended J-type immediate (`{insn[31], insn[19:12], insn[20], insn[30:21], 0}`). -/
def immJ (insn : BitVec 32) : BitVec 32 :=
  ((insn.extractLsb' 31 1) ++ (insn.extractLsb' 12 8) ++
   (insn.extractLsb' 20 1) ++ (insn.extractLsb' 21 10) ++ 0#1).signExtend 32

/-- Decode a 32-bit instruction word into one of the 37 pure RV32I base instructions. -/
def decodeRV32I (insn : BitVec 32) : Option RV32IInsn :=
  let opcode : BitVec 7 := insn.extractLsb' 0 7
  let rd     : BitVec 5 := insn.extractLsb' 7 5
  let funct3 : BitVec 3 := insn.extractLsb' 12 3
  let rs1    : BitVec 5 := insn.extractLsb' 15 5
  let rs2    : BitVec 5 := insn.extractLsb' 20 5
  let funct7 : BitVec 7 := insn.extractLsb' 25 7
  match opcode with
  | 0b0110111#7 => some (.lui rd (immU insn))
  | 0b0010111#7 => some (.auipc rd (immU insn))
  | 0b1101111#7 => some (.jal rd (immJ insn))
  | 0b1100111#7 =>
    if funct3 == 0b000#3 then some (.jalr rd rs1 (immI insn)) else none
  | 0b1100011#7 =>
    match funct3 with
    | 0b000#3 => some (.branch .beq  rs1 rs2 (immB insn))
    | 0b001#3 => some (.branch .bne  rs1 rs2 (immB insn))
    | 0b100#3 => some (.branch .blt  rs1 rs2 (immB insn))
    | 0b101#3 => some (.branch .bge  rs1 rs2 (immB insn))
    | 0b110#3 => some (.branch .bltu rs1 rs2 (immB insn))
    | 0b111#3 => some (.branch .bgeu rs1 rs2 (immB insn))
    | _       => none
  | 0b0000011#7 =>
    match funct3 with
    | 0b000#3 => some (.load .lb  rd rs1 (immI insn))
    | 0b001#3 => some (.load .lh  rd rs1 (immI insn))
    | 0b010#3 => some (.load .lw  rd rs1 (immI insn))
    | 0b100#3 => some (.load .lbu rd rs1 (immI insn))
    | 0b101#3 => some (.load .lhu rd rs1 (immI insn))
    | _       => none
  | 0b0100011#7 =>
    match funct3 with
    | 0b000#3 => some (.store .sb rs1 rs2 (immS insn))
    | 0b001#3 => some (.store .sh rs1 rs2 (immS insn))
    | 0b010#3 => some (.store .sw rs1 rs2 (immS insn))
    | _       => none
  | 0b0010011#7 =>
    match funct3 with
    | 0b000#3 => some (.opImm .add  rd rs1 (immI insn))
    | 0b010#3 => some (.opImm .slt  rd rs1 (immI insn))
    | 0b011#3 => some (.opImm .sltu rd rs1 (immI insn))
    | 0b100#3 => some (.opImm .xor  rd rs1 (immI insn))
    | 0b110#3 => some (.opImm .or   rd rs1 (immI insn))
    | 0b111#3 => some (.opImm .and  rd rs1 (immI insn))
    | 0b001#3 =>
      if funct7 == 0b0000000#7 then
        some (.opImm .sll rd rs1 (rs2.zeroExtend 32))
      else none
    | 0b101#3 =>
      if funct7 == 0b0000000#7 then
        some (.opImm .srl rd rs1 (rs2.zeroExtend 32))
      else if funct7 == 0b0100000#7 then
        some (.opImm .sra rd rs1 (rs2.zeroExtend 32))
      else none
    | _ => none
  | 0b0110011#7 =>
    match funct3, funct7 with
    | 0b000#3, 0b0000000#7 => some (.opReg .add  rd rs1 rs2)
    | 0b000#3, 0b0100000#7 => some (.opReg .sub  rd rs1 rs2)
    | 0b001#3, 0b0000000#7 => some (.opReg .sll  rd rs1 rs2)
    | 0b010#3, 0b0000000#7 => some (.opReg .slt  rd rs1 rs2)
    | 0b011#3, 0b0000000#7 => some (.opReg .sltu rd rs1 rs2)
    | 0b100#3, 0b0000000#7 => some (.opReg .xor  rd rs1 rs2)
    | 0b101#3, 0b0000000#7 => some (.opReg .srl  rd rs1 rs2)
    | 0b101#3, 0b0100000#7 => some (.opReg .sra  rd rs1 rs2)
    | 0b110#3, 0b0000000#7 => some (.opReg .or   rd rs1 rs2)
    | 0b111#3, 0b0000000#7 => some (.opReg .and  rd rs1 rs2)
    | _,       _           => none
  | _ => none

/-- Execute an RV32I ALU operation (shift amounts masked to low 5 bits per RV32I spec). -/
def execAluOp (op : AluOp) (a b : BitVec 32) : BitVec 32 :=
  let shamt := (b.extractLsb' 0 5).toNat
  match op with
  | .add  => a + b
  | .sub  => a - b
  | .sll  => a <<< shamt
  | .slt  => if a.slt b then 1#32 else 0#32
  | .sltu => if a.ult b then 1#32 else 0#32
  | .xor  => a ^^^ b
  | .srl  => a >>> shamt
  | .sra  => a.sshiftRight shamt
  | .or   => a ||| b
  | .and  => a &&& b

/-- Evaluate an RV32I branch condition. -/
def execBranch (op : BranchOp) (a b : BitVec 32) : Bool :=
  match op with
  | .beq  => a == b
  | .bne  => a != b
  | .blt  => a.slt b
  | .bge  => !(a.slt b)
  | .bltu => a.ult b
  | .bgeu => !(a.ult b)

/-- Word-align a byte address for 32-bit Wishbone `o_dbus_adr` (`addr[31:2] ++ 00`). -/
def wordAlign (addr : BitVec 32) : BitVec 32 :=
  addr &&& 0xFFFFFFFC#32

/-- Wishbone byte-lane select mask for RV32I loads, matching `serv_mem_if`'s `o_wb_sel`. -/
def loadSel (op : LoadOp) (addr : BitVec 32) : BitVec 4 :=
  let off := (addr.extractLsb' 0 2).toNat
  match op with
  | .lb | .lbu => 0x1#4 <<< off
  | .lh | .lhu => 0x3#4 <<< off
  | .lw        => 0xF#4

/-- Extract and sign/zero-extend the loaded byte, halfword, or word from a 32-bit bus word
    using the low 2 address bits `addr[1:0]`. -/
def loadExtract (op : LoadOp) (addr : BitVec 32) (word : BitVec 32) : BitVec 32 :=
  let off := (addr.extractLsb' 0 2).toNat
  let shifted := word >>> (8 * off)
  match op with
  | .lb  => (shifted.truncate 8).signExtend 32
  | .lbu => (shifted.truncate 8).zeroExtend 32
  | .lh  => (shifted.truncate 16).signExtend 32
  | .lhu => (shifted.truncate 16).zeroExtend 32
  | .lw  => word

/-- Format store write data and Wishbone byte-lane select mask `(wdata, sel)` from `addr[1:0]`. -/
def storeFormat (op : StoreOp) (addr : BitVec 32) (rs2Val : BitVec 32) : BitVec 32 × BitVec 4 :=
  let off := (addr.extractLsb' 0 2).toNat
  match op with
  | .sb => ((rs2Val &&& 0xFF#32) <<< (8 * off), 0x1#4 <<< off)
  | .sh => ((rs2Val &&& 0xFFFF#32) <<< (8 * off), 0x3#4 <<< off)
  | .sw => (rs2Val, 0xF#4)

/-- Pure state transition for non-memory RV32I instructions (`none` for loads/stores). -/
def execNonMem (st : RV32IState) : RV32IInsn → Option RV32IState
  | .lui rd imm =>
    some { pc := st.pc + 4#32, regs := writeReg st.regs rd imm }
  | .auipc rd imm =>
    some { pc := st.pc + 4#32, regs := writeReg st.regs rd (st.pc + imm) }
  | .jal rd imm =>
    some { pc := st.pc + imm, regs := writeReg st.regs rd (st.pc + 4#32) }
  | .jalr rd rs1 imm =>
    let target := (readReg st.regs rs1 + imm) &&& 0xFFFFFFFE#32
    some { pc := target, regs := writeReg st.regs rd (st.pc + 4#32) }
  | .branch op rs1 rs2 imm =>
    let taken := execBranch op (readReg st.regs rs1) (readReg st.regs rs2)
    some { st with pc := if taken then st.pc + imm else st.pc + 4#32 }
  | .opImm op rd rs1 imm =>
    let res := execAluOp op (readReg st.regs rs1) imm
    some { pc := st.pc + 4#32, regs := writeReg st.regs rd res }
  | .opReg op rd rs1 rs2 =>
    let res := execAluOp op (readReg st.regs rs1) (readReg st.regs rs2)
    some { pc := st.pc + 4#32, regs := writeReg st.regs rd res }
  | .load _ _ _ _ => none
  | .store _ _ _ _ => none

/-- Pure functional single-instruction RV32I evaluator (given a data-memory response oracle),
    useful for executable sanity tests. -/
def execRV32I (st : RV32IState) (insn : BitVec 32) (dmemResp : DMemReq → BitVec 32) :
    Option RV32IState :=
  match decodeRV32I insn with
  | none => none
  | some dec =>
    match dec with
    | .load op rd rs1 imm =>
      let effAddr := readReg st.regs rs1 + imm
      let req : DMemReq := {
        addr  := wordAlign effAddr
        wdata := 0#32
        sel   := loadSel op effAddr
        we    := false
      }
      let val := loadExtract op effAddr (dmemResp req)
      some { pc := st.pc + 4#32, regs := writeReg st.regs rd val }
    | .store _ _ _ _ =>
      some { st with pc := st.pc + 4#32 }
    | other => execNonMem st other

/-! ### Executable Sanity Checks on RV32I Decode & Execute -/

-- ADDI x1, x0, 42  (0x02a00093)
#guard decodeRV32I 0x02A00093#32 == some (.opImm .add 1#5 0#5 42#32)
-- ADDI x2, x0, -5  (0xffb00113)
#guard decodeRV32I 0xFFB00113#32 == some (.opImm .add 2#5 0#5 (BitVec.ofInt 32 (-5)))
-- ADD  x3, x1, x2  (0x002081b3)
#guard decodeRV32I 0x002081B3#32 == some (.opReg .add 3#5 1#5 2#5)
-- SUB  x4, x1, x2  (0x40208233)
#guard decodeRV32I 0x40208233#32 == some (.opReg .sub 4#5 1#5 2#5)
-- LUI  x5, 0x12345 (0x123452b7)
#guard decodeRV32I 0x123452B7#32 == some (.lui 5#5 0x12345000#32)
-- AUIPC x6, 0x1    (0x00001317)
#guard decodeRV32I 0x00001317#32 == some (.auipc 6#5 0x00001000#32)
-- JAL  x1, -4      (0xffdff0ef)
#guard decodeRV32I 0xFFDFF0EF#32 == some (.jal 1#5 (BitVec.ofInt 32 (-4)))
-- JALR x1, x2, 3   (0x003100e7)
#guard decodeRV32I 0x003100E7#32 == some (.jalr 1#5 2#5 3#32)
-- BEQ  x1, x2, 8   (0x00208463)
#guard decodeRV32I 0x00208463#32 == some (.branch .beq 1#5 2#5 8#32)
-- SRAI x7, x2, 2   (0x40215393)
#guard decodeRV32I 0x40215393#32 == some (.opImm .sra 7#5 2#5 2#32)
-- LB   x8, 1(x1)   (0x00108403)
#guard decodeRV32I 0x00108403#32 == some (.load .lb 8#5 1#5 1#32)
-- SH   x2, 2(x1)   (0x00209123)
#guard decodeRV32I 0x00209123#32 == some (.store .sh 1#5 2#5 2#32)

-- Load extraction (sign/zero extension across byte lanes)
#guard loadExtract .lb  0x1001#32 0x11228044#32 == 0xFFFFFF80#32
#guard loadExtract .lbu 0x1001#32 0x11228044#32 == 0x00000080#32
#guard loadExtract .lh  0x1002#32 0x80015566#32 == 0xFFFF8001#32
#guard loadExtract .lhu 0x1002#32 0x80015566#32 == 0x00008001#32
#guard loadExtract .lw  0x1000#32 0xDEADBEEF#32 == 0xDEADBEEF#32

-- Store formatting `(wdata, sel)` across byte lanes
#guard storeFormat .sb 0x1001#32 0x123456AB#32 == (0x0000AB00#32, 0x2#4)
#guard storeFormat .sh 0x1002#32 0x1234ABCD#32 == (0xABCD0000#32, 0xC#4)
#guard storeFormat .sw 0x1000#32 0xDEADBEEF#32 == (0xDEADBEEF#32, 0xF#4)

-- End-to-end execution check: ADDI → ADDI → ADD → LB (byte lane 3 at addr 42 + 1 = 43)
#guard
  let st0 : RV32IState := { pc := 0#32, regs := fun _ => 0#32 }
  let oracle : DMemReq → BitVec 32 := fun _ => 0xFF000000#32
  match execRV32I st0 0x02A00093#32 oracle with -- x1 := 42, pc := 4
  | none => false
  | some st1 =>
    match execRV32I st1 0xFFB00113#32 oracle with -- x2 := -5, pc := 8
    | none => false
    | some st2 =>
      match execRV32I st2 0x002081B3#32 oracle with -- x3 := 37, pc := 12
      | none => false
      | some st3 =>
        match execRV32I st3 0x00108403#32 oracle with -- LB x8, 1(x1): addr 43, byte 3 = 0xFF -> -1
        | none => false
        | some st4 =>
          st4.pc == 16#32 &&
          readReg st4.regs 1#5 == 42#32 &&
          readReg st4.regs 2#5 == BitVec.ofInt 32 (-5) &&
          readReg st4.regs 3#5 == 37#32 &&
          readReg st4.regs 8#5 == 0xFFFFFFFF#32 &&
          readReg st4.regs 0#5 == 0#32

-- Additional execution sanity checks: JALR (LSB clearing), signed/unsigned branch, SRAI, x0 protection
#guard
  let st0 : RV32IState := { pc := 0x100#32, regs := writeReg (fun _ => 0#32) 2#5 0x200#32 }
  let oracle : DMemReq → BitVec 32 := fun _ => 0#32
  -- JALR x1, x2, 3 (0x003100E7): target = (0x200 + 3) & ~1 = 0x202, x1 := 0x104
  match execRV32I st0 0x003100E7#32 oracle with
  | none => false
  | some st1 =>
    st1.pc == 0x202#32 && readReg st1.regs 1#5 == 0x104#32

#guard
  let r0 : Fin 32 → BitVec 32 := fun _ => 0#32
  let r1 := writeReg (writeReg r0 1#5 (BitVec.ofInt 32 (-8))) 2#5 5#32
  let st0 : RV32IState := { pc := 0x20#32, regs := r1 }
  let oracle : DMemReq → BitVec 32 := fun _ => 0#32
  -- SRAI x7, x1, 2 (0x4020D393): -8 >>>a 2 = -2
  -- BLT  x1, x2, 8 (0x0020C463): -8 < 5 (signed) -> taken, pc += 8
  -- BLTU x1, x2, 8 (0x0020E463): 0xFFFFFFF8 < 5 (unsigned) -> not taken, pc += 4
  -- ADDI x0, x0, 42 (0x02A00013): x0 stays 0
  execAluOp .sra (BitVec.ofInt 32 (-8)) 2#32 == BitVec.ofInt 32 (-2) &&
  execBranch .blt  (BitVec.ofInt 32 (-8)) 5#32 == true &&
  execBranch .bltu (BitVec.ofInt 32 (-8)) 5#32 == false &&
  (match execRV32I st0 0x0020C463#32 oracle with
   | some st1 => st1.pc == 0x28#32
   | none => false) &&
  (match execRV32I st0 0x0020E463#32 oracle with
   | some st1 => st1.pc == 0x24#32
   | none => false) &&
  (match execRV32I st0 0x02A00013#32 oracle with
   | some st1 => readReg st1.regs 0#5 == 0#32
   | none => false)

/-! ## Part 2: Modular Graphiti `StringModule` Components -/

/-! ### Component 1: `multicycleRV32I` -/

/-- Execution phase of the 1-instruction-at-a-time multicycle RV32I reference machine. -/
inductive MulticyclePhase where
  | fetch
  | waitInsn
  | exec (insn : BitVec 32)
  | waitLoad (rd : BitVec 5) (op : LoadOp) (effAddr : BitVec 32)
  | waitStore
  deriving DecidableEq, Repr

/-- State of `multicycleRV32I`. -/
structure MulticycleState where
  arch  : RV32IState
  phase : MulticyclePhase

/-- Default initial register-file predicate: `x0 = 0`, all other registers arbitrary. -/
def defaultInitRegs : (Fin 32 → BitVec 32) → Prop :=
  fun r => r ⟨0, by omega⟩ = 0#32

/-- Internal step of `multicycleRV32I`: completes a decoded non-memory instruction. -/
def multicycleExecNonMem (s s' : MulticycleState) : Prop :=
  ∃ insn dec arch',
    s.phase = .exec insn ∧
    decodeRV32I insn = some dec ∧
    execNonMem s.arch dec = some arch' ∧
    s' = { arch := arch', phase := .fetch }

/-- Output rule for `ibus_req` on `multicycleRV32I`. -/
def multicycleIbusReq (s : MulticycleState) (addr : BitVec 32) (s' : MulticycleState) : Prop :=
  s.phase = .fetch ∧ addr = s.arch.pc ∧ s' = { s with phase := .waitInsn }

/-- Input rule for `ibus_resp` on `multicycleRV32I`. -/
def multicycleIbusResp (s : MulticycleState) (insn : BitVec 32) (s' : MulticycleState) : Prop :=
  s.phase = .waitInsn ∧ s' = { s with phase := .exec insn }

/-- Zero out unselected byte lanes of a 32-bit Wishbone data word (byte `i` kept iff `sel[i] = 1`). -/
def maskBytes (w : BitVec 32) (sel : BitVec 4) : BitVec 32 :=
  let b0 : BitVec 8 := if sel.getLsbD 0 then w.extractLsb' 0 8  else 0#8
  let b1 : BitVec 8 := if sel.getLsbD 1 then w.extractLsb' 8 8  else 0#8
  let b2 : BitVec 8 := if sel.getLsbD 2 then w.extractLsb' 16 8 else 0#8
  let b3 : BitVec 8 := if sel.getLsbD 3 then w.extractLsb' 24 8 else 0#8
  b3 ++ b2 ++ b1 ++ b0

/-- Output rule for `dbus_req` on `multicycleRV32I` (handles both loads and stores).
    Per Wishbone B4 semantics, `req.wdata` is unconstrained on loads (`we = false`) and on
    unselected byte lanes (`sel[i] = 0`) of sub-word stores (`SB`/`SH`). -/
def multicycleDbusReq (s : MulticycleState) (req : DMemReq) (s' : MulticycleState) : Prop :=
  ∃ insn, s.phase = .exec insn ∧
    ((∃ op rd rs1 imm,
        decodeRV32I insn = some (.load op rd rs1 imm) ∧
        let effAddr := readReg s.arch.regs rs1 + imm
        req.addr = wordAlign effAddr ∧
        req.sel = loadSel op effAddr ∧
        req.we = false ∧
        s' = { s with phase := .waitLoad rd op effAddr }) ∨
     (∃ op rs1 rs2 imm,
        decodeRV32I insn = some (.store op rs1 rs2 imm) ∧
        let effAddr := readReg s.arch.regs rs1 + imm
        let fmt := storeFormat op effAddr (readReg s.arch.regs rs2)
        req.addr = wordAlign effAddr ∧
        maskBytes req.wdata req.sel = fmt.1 ∧
        req.sel = fmt.2 ∧
        req.we = true ∧
        s' = { s with phase := .waitStore }))

/-- Input rule for `dbus_resp` on `multicycleRV32I` (completes loads and stores). -/
def multicycleDbusResp (s : MulticycleState) (word : BitVec 32) (s' : MulticycleState) : Prop :=
  (∃ rd op effAddr,
    s.phase = .waitLoad rd op effAddr ∧
    s' = { arch := { pc := s.arch.pc + 4#32
                     regs := writeReg s.arch.regs rd (loadExtract op effAddr word) }
           phase := .fetch }) ∨
  (s.phase = .waitStore ∧
    s' = { arch := { s.arch with pc := s.arch.pc + 4#32 }, phase := .fetch })

/-- Clean 1-instruction-at-a-time multicycle RV32I Graphiti `StringModule` with
    separate `ibus` and `dbus` transaction channels (`pc = 0` at reset). -/
def multicycleRV32I
    (initRegs : (Fin 32 → BitVec 32) → Prop := defaultInitRegs) :
    StringModule MulticycleState where
  inputs := [
    (↑"ibus_resp", ⟨BitVec 32, multicycleIbusResp⟩),
    (↑"dbus_resp", ⟨BitVec 32, multicycleDbusResp⟩)
  ].toAssocList
  outputs := [
    (↑"ibus_req", ⟨BitVec 32, multicycleIbusReq⟩),
    (↑"dbus_req", ⟨DMemReq,   multicycleDbusReq⟩)
  ].toAssocList
  internals := [multicycleExecNonMem]
  init_state := fun s => s.phase = .fetch ∧ s.arch.pc = 0#32 ∧ initRegs s.arch.regs

/-! ### Component 2: Speculative / Prefetch Generators (`randomLdIbus`, `randomLdDbus`) -/

/-- Nondeterministic instruction-fetch generator & response sink (`randomLd` for `ibus`).
    May issue arbitrary prefetch addresses and silently drops their responses. -/
def randomLdIbus : StringModule Unit where
  inputs := [
    (↑"rand_ibus_resp", ⟨BitVec 32, fun s _ s' => s' = s⟩)
  ].toAssocList
  outputs := [
    (↑"rand_ibus_req", ⟨BitVec 32, fun s _ s' => s' = s⟩)
  ].toAssocList
  internals := []
  init_state := fun _ => True

/-- Nondeterministic read-only data-load generator & response sink (`randomLd` for `dbus`).
    Strictly restricted to `we = false` so speculative loads never mutate memory. -/
def randomLdDbus : StringModule Unit where
  inputs := [
    (↑"rand_dbus_resp", ⟨BitVec 32, fun s _ s' => s' = s⟩)
  ].toAssocList
  outputs := [
    (↑"rand_dbus_req", ⟨DMemReq, fun s req s' => s' = s ∧ req.we = false⟩)
  ].toAssocList
  internals := []
  init_state := fun _ => True

/-! ### Component 3: Load Buffers (`LB_I`, `LB_D`) and Store Buffer (`SB`) -/

/-- Generic state of a tagged Load Buffer multiplexing architectural (`true`) and
    speculative (`false`) requests onto a shared ordered memory bus. -/
structure LoadBufferState (Req Resp : Type) where
  outQ         : List (Req × Bool)
  inFlightTags : List Bool
  archRespQ    : List Resp
  specRespQ    : List Resp
  deriving DecidableEq, Repr

/-- Empty initial state of a `LoadBufferState`. -/
def LoadBufferState.empty {Req Resp : Type} : LoadBufferState Req Resp :=
  { outQ := [], inFlightTags := [], archRespQ := [], specRespQ := [] }

/-- Parameterized Graphiti `StringModule` for a tagged Load Buffer (`LB_I` or `LB_D`). -/
def loadBuffer {Req Resp : Type}
    (archReqPort specReqPort memRespPort memReqPort archRespPort specRespPort : String) :
    StringModule (LoadBufferState Req Resp) where
  inputs := [
    (↑archReqPort, ⟨Req, fun s req s' =>
      s' = { s with outQ := s.outQ ++ [(req, true)] }⟩),
    (↑specReqPort, ⟨Req, fun s req s' =>
      s' = { s with outQ := s.outQ ++ [(req, false)] }⟩),
    (↑memRespPort, ⟨Resp, fun s resp s' =>
      ∃ tag rest, s.inFlightTags = tag :: rest ∧
        s' = { s with
          inFlightTags := rest
          archRespQ := if tag then s.archRespQ ++ [resp] else s.archRespQ
          specRespQ := if tag then s.specRespQ else s.specRespQ ++ [resp] }⟩)
  ].toAssocList
  outputs := [
    (↑memReqPort, ⟨Req, fun s req s' =>
      ∃ tag rest, s.outQ = (req, tag) :: rest ∧
        s' = { s with outQ := rest, inFlightTags := s.inFlightTags ++ [tag] }⟩),
    (↑archRespPort, ⟨Resp, fun s resp s' =>
      ∃ rest, s.archRespQ = resp :: rest ∧
        s' = { s with archRespQ := rest }⟩),
    (↑specRespPort, ⟨Resp, fun s resp s' =>
      ∃ rest, s.specRespQ = resp :: rest ∧
        s' = { s with specRespQ := rest }⟩)
  ].toAssocList
  internals := []
  init_state := fun s => s = LoadBufferState.empty

/-- Instruction-bus Load Buffer (`LB_I`): multiplexes architectural instruction fetches
    with speculative prefetches from `randomLdIbus`. -/
def ibusLoadBuffer : StringModule (LoadBufferState (BitVec 32) (BitVec 32)) :=
  loadBuffer "lbi_arch_req" "lbi_spec_req" "ibus_resp" "ibus_req" "lbi_arch_resp" "lbi_spec_resp"

/-- Data-bus Load Buffer (`LB_D`): multiplexes architectural memory accesses (from `SB`)
    with speculative read-only loads from `randomLdDbus`. -/
def dbusLoadBuffer : StringModule (LoadBufferState DMemReq (BitVec 32)) :=
  loadBuffer "lbd_arch_req" "lbd_spec_req" "dbus_resp" "dbus_req" "lbd_arch_resp" "lbd_spec_resp"

/-- Byte-lane merge: overwrites byte `i` of `old` with byte `i` of `new` iff `sel[i] = 1`. -/
def mergeBytes (old new : BitVec 32) (sel : BitVec 4) : BitVec 32 :=
  let b0 : BitVec 8 := if sel.getLsbD 0 then new.extractLsb' 0 8  else old.extractLsb' 0 8
  let b1 : BitVec 8 := if sel.getLsbD 1 then new.extractLsb' 8 8  else old.extractLsb' 8 8
  let b2 : BitVec 8 := if sel.getLsbD 2 then new.extractLsb' 16 8 else old.extractLsb' 16 8
  let b3 : BitVec 8 := if sel.getLsbD 3 then new.extractLsb' 24 8 else old.extractLsb' 24 8
  b3 ++ b2 ++ b1 ++ b0

/-- Walk a FIFO store buffer `sb` (oldest-first) at word address `addr`, accumulating
    `(coveredByteMask, forwardedWord)` with younger stores overriding older stores byte-by-byte. -/
def sbLookup (sb : List DMemReq) (addr : BitVec 32) : BitVec 4 × BitVec 32 :=
  sb.foldl (fun acc s =>
    if s.addr == addr then
      (acc.1 ||| s.sel, mergeBytes acc.2 s.wdata s.sel)
    else acc) (0#4, 0#32)

-- Sanity checks for byte-accurate store-to-load forwarding
#guard
  let s1 : DMemReq := { addr := 0x1000#32, wdata := 0xAABBCCDD#32, sel := 0xF#4, we := true }
  let s2 : DMemReq := { addr := 0x1000#32, wdata := 0x00001100#32, sel := 0x2#4, we := true }
  sbLookup [s1, s2] 0x1000#32 == (0xF#4, 0xAABB11DD#32)

#guard
  let s1 : DMemReq := { addr := 0x1000#32, wdata := 0x000000EE#32, sel := 0x1#4, we := true }
  sbLookup [s1] 0x1000#32 == (0x1#4, 0x000000EE#32) &&
  sbLookup [s1] 0x1004#32 == (0x0#4, 0x00000000#32)

/-- State of the data-bus Store Buffer (`SB`).
    - `sb`: FIFO queue of buffered stores awaiting drain to `LB_D`.
    - `outQ`: FIFO queue of `(req, fwdRespToCore)` awaiting issue to `LB_D`.
    - `inFlight`: FIFO tags (`true` = forward response to core, `false` = absorb drained store ack).
    - `coreRespQ`: FIFO responses/acks queued back to the core. -/
structure StoreBufferState where
  sb        : List DMemReq
  outQ      : List (DMemReq × Bool)
  inFlight  : List Bool
  coreRespQ : List (BitVec 32)
  deriving DecidableEq, Repr

/-- Empty initial state of `dbusStoreBuffer`. -/
def StoreBufferState.empty : StoreBufferState :=
  { sb := [], outQ := [], inFlight := [], coreRespQ := [] }

/-- Internal drain rule of `dbusStoreBuffer`: moves the oldest buffered store into `outQ`
    (tagged `false` because the core has already received its store ack). -/
def sbDrainRule (s s' : StoreBufferState) : Prop :=
  ∃ st rest, s.sb = st :: rest ∧
    s' = { s with sb := rest, outQ := s.outQ ++ [(st, false)] }

/-- Input rule `sb_core_req`:
    - Stores (`we = true`) enqueue into `sb` and immediately enqueue an ack in `coreRespQ`.
    - Loads (`we = false`) either:
      1. Miss all pending buffered bytes (`(mask &&& req.sel) = 0#4`) and enqueue to `outQ`, or
      2. Hit all requested bytes in `sb` (`req.sel ≠ 0#4 ∧ (mask &&& req.sel) = req.sel`, with no
         older pending loads ahead) and forward the byte-merged word directly to `coreRespQ`.
      (Partial overlaps naturally block until conflicting stores drain from `sb`.) -/
def sbCoreReqRule (s : StoreBufferState) (req : DMemReq) (s' : StoreBufferState) : Prop :=
  if req.we then
    s' = { s with sb := s.sb ++ [req], coreRespQ := s.coreRespQ ++ [0#32] }
  else
    let res := sbLookup s.sb req.addr
    ((res.1 &&& req.sel) = 0#4 ∧
      s' = { s with outQ := s.outQ ++ [(req, true)] }) ∨
    (req.sel ≠ 0#4 ∧ (res.1 &&& req.sel) = req.sel ∧
      s.outQ.all (fun x => !x.2) ∧ s.inFlight.all (fun b => !b) ∧
      s' = { s with coreRespQ := s.coreRespQ ++ [res.2] })

/-- Data-bus Store Buffer (`SB`) Graphiti `StringModule`. -/
def dbusStoreBuffer : StringModule StoreBufferState where
  inputs := [
    (↑"sb_core_req", ⟨DMemReq, sbCoreReqRule⟩),
    (↑"sb_mem_resp", ⟨BitVec 32, fun s resp s' =>
      ∃ fwd rest, s.inFlight = fwd :: rest ∧
        s' = { s with
          inFlight  := rest
          coreRespQ := if fwd then s.coreRespQ ++ [resp] else s.coreRespQ }⟩)
  ].toAssocList
  outputs := [
    (↑"sb_mem_req", ⟨DMemReq, fun s req s' =>
      ∃ fwd rest, s.outQ = (req, fwd) :: rest ∧
        s' = { s with outQ := rest, inFlight := s.inFlight ++ [fwd] }⟩),
    (↑"sb_core_resp", ⟨BitVec 32, fun s resp s' =>
      ∃ rest, s.coreRespQ = resp :: rest ∧
        s' = { s with coreRespQ := rest }⟩)
  ].toAssocList
  internals := [sbDrainRule]
  init_state := fun s => s = StoreBufferState.empty

/-! ### Composed Network: `generalizedRV32ISpec` -/

/-- Internal port renaming applied to `multicycleRV32I` inside `generalizedRV32ISpec`. -/
def corePortRename (p : InternalPort String) : InternalPort String :=
  match p.inst with
  | .top =>
    if p.name == "ibus_req" then ↑"core_ibus_req"
    else if p.name == "ibus_resp" then ↑"core_ibus_resp"
    else if p.name == "dbus_req" then ↑"core_dbus_req"
    else if p.name == "dbus_resp" then ↑"core_dbus_resp"
    else p
  | _ => p

/-- Instruction-bus subsystem: `ibusLoadBuffer` (`LB_I`) wired to `randomLdIbus`. -/
def ibusSubsystem : StringModule (LoadBufferState (BitVec 32) (BitVec 32) × Unit) :=
  ((ibusLoadBuffer.product randomLdIbus)
    |>.connect' ↑"rand_ibus_req" ↑"lbi_spec_req")
    |>.connect' ↑"lbi_spec_resp" ↑"rand_ibus_resp"

/-- Data-bus subsystem: `dbusStoreBuffer` (`SB`) wired to `dbusLoadBuffer` (`LB_D`)
    and `randomLdDbus`. -/
def dbusSubsystem : StringModule ((StoreBufferState × LoadBufferState DMemReq (BitVec 32)) × Unit) :=
  ((((dbusStoreBuffer.product dbusLoadBuffer).product randomLdDbus)
    |>.connect' ↑"sb_mem_req" ↑"lbd_arch_req")
    |>.connect' ↑"lbd_arch_resp" ↑"sb_mem_resp")
    |>.connect' ↑"rand_dbus_req" ↑"lbd_spec_req"
    |>.connect' ↑"lbd_spec_resp" ↑"rand_dbus_resp"

/-- Composite state type of `generalizedRV32ISpec`. -/
abbrev GeneralizedRV32IState :=
  MulticycleState ×
    ((LoadBufferState (BitVec 32) (BitVec 32) × Unit) ×
     ((StoreBufferState × LoadBufferState DMemReq (BitVec 32)) × Unit))

/-- **Generalized RV32I Processor Specification** (Bourgeat-style):
    Graphiti composition of `multicycleRV32I`, `ibusLoadBuffer`, `randomLdIbus`,
    `dbusStoreBuffer`, `dbusLoadBuffer`, and `randomLdDbus`, exposing the exact same
    4 external ports (`ibus_req`, `ibus_resp`, `dbus_req`, `dbus_resp`). -/
def generalizedRV32ISpec
    (initRegs : (Fin 32 → BitVec 32) → Prop := defaultInitRegs) :
    StringModule GeneralizedRV32IState :=
  (((((multicycleRV32I initRegs).mapPorts corePortRename).product
      (ibusSubsystem.product dbusSubsystem))
    |>.connect' ↑"core_ibus_req" ↑"lbi_arch_req")
    |>.connect' ↑"lbi_arch_resp" ↑"core_ibus_resp")
    |>.connect' ↑"core_dbus_req" ↑"sb_core_req"
    |>.connect' ↑"sb_core_resp" ↑"core_dbus_resp"

/-! ### Refinement Proof: `multicycleRV32I initRegs ⊑ generalizedRV32ISpec initRegs` -/

section GeneralizedRefinement

/-- Simulation embedding from `MulticycleState` into `GeneralizedRV32IState`:
    `sb = []`, `randomLd` never fires, and tag queues hold `[true]` precisely while
    the single architectural request is in flight. -/
def embedState (mc : MulticycleState) : GeneralizedRV32IState :=
  let lbi : LoadBufferState (BitVec 32) (BitVec 32) := {
    outQ         := []
    inFlightTags := match mc.phase with | .waitInsn => [true] | _ => []
    archRespQ    := []
    specRespQ    := []
  }
  let sb : StoreBufferState := {
    sb        := []
    outQ      := []
    inFlight  := match mc.phase with
                 | .waitLoad _ _ _ => [true]
                 | .waitStore      => [false]
                 | _               => []
    coreRespQ := match mc.phase with
                 | .waitStore      => [0#32]
                 | _               => []
  }
  let lbd : LoadBufferState DMemReq (BitVec 32) := {
    outQ         := []
    inFlightTags := match mc.phase with
                    | .waitLoad _ _ _ => [true]
                    | .waitStore      => [true]
                    | _               => []
    archRespQ    := []
    specRespQ    := []
  }
  (mc, ((lbi, ()), ((sb, lbd), ())))

private theorem assoc_find?_cons_local {α β : Type _} [BEq α]
    (k q : α) (v : β) (tl : AssocList α β) :
    (AssocList.cons k v tl).find? q = if k == q then some v else tl.find? q := by
  cases h : (k == q) <;> simp [AssocList.find?, h, -AssocList.find?_eq]

private theorem multicycle_inputs_eq (initRegs : (Fin 32 → BitVec 32) → Prop) :
    (multicycleRV32I initRegs).inputs =
      AssocList.cons ↑"ibus_resp" ⟨BitVec 32, multicycleIbusResp⟩
        (AssocList.cons ↑"dbus_resp" ⟨BitVec 32, multicycleDbusResp⟩ .nil) := rfl

private theorem multicycle_outputs_eq (initRegs : (Fin 32 → BitVec 32) → Prop) :
    (multicycleRV32I initRegs).outputs =
      AssocList.cons ↑"ibus_req" ⟨BitVec 32, multicycleIbusReq⟩
        (AssocList.cons ↑"dbus_req" ⟨DMemReq, multicycleDbusReq⟩ .nil) := rfl

private theorem generalized_inputs_eq (initRegs : (Fin 32 → BitVec 32) → Prop) :
    (generalizedRV32ISpec initRegs).inputs =
      AssocList.cons ↑"ibus_resp"
        (Module.liftR (Module.liftL (Module.liftL
          ⟨BitVec 32, fun s resp s' =>
            ∃ tag rest, s.inFlightTags = tag :: rest ∧
              s' = { s with
                inFlightTags := rest
                archRespQ := if tag then s.archRespQ ++ [resp] else s.archRespQ
                specRespQ := if tag then s.specRespQ else s.specRespQ ++ [resp] }⟩)))
        (AssocList.cons ↑"dbus_resp"
          (Module.liftR (Module.liftR (Module.liftL (Module.liftR
            ⟨BitVec 32, fun s resp s' =>
              ∃ tag rest, s.inFlightTags = tag :: rest ∧
                s' = { s with
                  inFlightTags := rest
                  archRespQ := if tag then s.archRespQ ++ [resp] else s.archRespQ
                  specRespQ := if tag then s.specRespQ else s.specRespQ ++ [resp] }⟩))))
          .nil) := by
  rfl

private theorem generalized_outputs_eq (initRegs : (Fin 32 → BitVec 32) → Prop) :
    (generalizedRV32ISpec initRegs).outputs =
      AssocList.cons ↑"ibus_req"
        (Module.liftR (Module.liftL (Module.liftL
          ⟨BitVec 32, fun s req s' =>
            ∃ tag rest, s.outQ = (req, tag) :: rest ∧
              s' = { s with outQ := rest, inFlightTags := s.inFlightTags ++ [tag] }⟩)))
        (AssocList.cons ↑"dbus_req"
          (Module.liftR (Module.liftR (Module.liftL (Module.liftR
            ⟨DMemReq, fun s req s' =>
              ∃ tag rest, s.outQ = (req, tag) :: rest ∧
                s' = { s with outQ := rest, inFlightTags := s.inFlightTags ++ [tag] }⟩))))
          .nil) := by
  rfl

private theorem port_ibus_resp_ne_dbus_resp :
    (↑"ibus_resp" : InternalPort String) ≠ ↑"dbus_resp" := by
  decide

private theorem port_ibus_req_ne_dbus_req :
    (↑"ibus_req" : InternalPort String) ≠ ↑"dbus_req" := by
  decide

/-- Interface match between `multicycleRV32I` and `generalizedRV32ISpec`. -/
instance matchInterface_multicycle_generalized
    (initRegs : (Fin 32 → BitVec 32) → Prop := defaultInitRegs) :
    MatchInterface (multicycleRV32I initRegs) (generalizedRV32ISpec initRegs) := by
  apply MatchInterface_simpler <;> intro ident
  · rw [AssocList.find?_mapVal, AssocList.find?_mapVal,
        multicycle_inputs_eq, generalized_inputs_eq]
    rw [assoc_find?_cons_local, assoc_find?_cons_local,
        assoc_find?_cons_local, assoc_find?_cons_local]
    by_cases h1 : ident = ↑"ibus_resp"
    · subst h1; simp [Module.liftL, Module.liftR]
    · by_cases h2 : ident = ↑"dbus_resp"
      · subst h2; simp [Module.liftL, Module.liftR]
      · simp [beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2),
              AssocList.find?, -AssocList.find?_eq]
  · rw [AssocList.find?_mapVal, AssocList.find?_mapVal,
        multicycle_outputs_eq, generalized_outputs_eq]
    rw [assoc_find?_cons_local, assoc_find?_cons_local,
        assoc_find?_cons_local, assoc_find?_cons_local]
    by_cases h1 : ident = ↑"ibus_req"
    · subst h1; simp [Module.liftL, Module.liftR]
    · by_cases h2 : ident = ↑"dbus_req"
      · subst h2; simp [Module.liftL, Module.liftR]
      · simp [beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2),
              AssocList.find?, -AssocList.find?_eq]

private theorem multicycle_getIO_ibus_resp (initRegs : (Fin 32 → BitVec 32) → Prop) :
    (multicycleRV32I initRegs).inputs.getIO ↑"ibus_resp" = ⟨BitVec 32, multicycleIbusResp⟩ := rfl

private theorem multicycle_getIO_dbus_resp (initRegs : (Fin 32 → BitVec 32) → Prop) :
    (multicycleRV32I initRegs).inputs.getIO ↑"dbus_resp" = ⟨BitVec 32, multicycleDbusResp⟩ := rfl

private theorem multicycle_getIO_ibus_req (initRegs : (Fin 32 → BitVec 32) → Prop) :
    (multicycleRV32I initRegs).outputs.getIO ↑"ibus_req" = ⟨BitVec 32, multicycleIbusReq⟩ := rfl

private theorem multicycle_getIO_dbus_req (initRegs : (Fin 32 → BitVec 32) → Prop) :
    (multicycleRV32I initRegs).outputs.getIO ↑"dbus_req" = ⟨DMemReq, multicycleDbusReq⟩ := rfl

private theorem generalized_getIO_ibus_resp (initRegs : (Fin 32 → BitVec 32) → Prop) :
    (generalizedRV32ISpec initRegs).inputs.getIO ↑"ibus_resp" =
      Module.liftR (Module.liftL (Module.liftL
        ⟨BitVec 32, fun s resp s' =>
          ∃ tag rest, s.inFlightTags = tag :: rest ∧
            s' = { s with
              inFlightTags := rest
              archRespQ := if tag then s.archRespQ ++ [resp] else s.archRespQ
              specRespQ := if tag then s.specRespQ else s.specRespQ ++ [resp] }⟩)) := rfl

private theorem generalized_getIO_dbus_resp (initRegs : (Fin 32 → BitVec 32) → Prop) :
    (generalizedRV32ISpec initRegs).inputs.getIO ↑"dbus_resp" =
      Module.liftR (Module.liftR (Module.liftL (Module.liftR
        ⟨BitVec 32, fun s resp s' =>
          ∃ tag rest, s.inFlightTags = tag :: rest ∧
            s' = { s with
              inFlightTags := rest
              archRespQ := if tag then s.archRespQ ++ [resp] else s.archRespQ
              specRespQ := if tag then s.specRespQ else s.specRespQ ++ [resp] }⟩))) := rfl

private theorem generalized_getIO_ibus_req (initRegs : (Fin 32 → BitVec 32) → Prop) :
    (generalizedRV32ISpec initRegs).outputs.getIO ↑"ibus_req" =
      Module.liftR (Module.liftL (Module.liftL
        ⟨BitVec 32, fun s req s' =>
          ∃ tag rest, s.outQ = (req, tag) :: rest ∧
            s' = { s with outQ := rest, inFlightTags := s.inFlightTags ++ [tag] }⟩)) := rfl

private theorem generalized_getIO_dbus_req (initRegs : (Fin 32 → BitVec 32) → Prop) :
    (generalizedRV32ISpec initRegs).outputs.getIO ↑"dbus_req" =
      Module.liftR (Module.liftR (Module.liftL (Module.liftR
        ⟨DMemReq, fun s req s' =>
          ∃ tag rest, s.outQ = (req, tag) :: rest ∧
            s' = { s with outQ := rest, inFlightTags := s.inFlightTags ++ [tag] }⟩))) := rfl

private theorem gen_step_nth {initRegs : (Fin 32 → BitVec 32) → Prop}
    {s s' : GeneralizedRV32IState} (n : Nat)
    (h : ∃ r, (generalizedRV32ISpec initRegs).internals[n]? = some r ∧ r s s') :
    existSR (generalizedRV32ISpec initRegs).internals s s' := by
  obtain ⟨r, hn, hr⟩ := h
  apply existSR_single_step _ s s' r (List.mem_of_getElem? hn) hr

private theorem gen_step_sb_to_core {initRegs : (Fin 32 → BitVec 32) → Prop}
    {c c' : MulticycleState} {lbi : LoadBufferState (BitVec 32) (BitVec 32)}
    {sb : StoreBufferState} {lbd : LoadBufferState DMemReq (BitVec 32)}
    {resp : BitVec 32} {rest : List (BitVec 32)}
    (hsb : sb.coreRespQ = resp :: rest)
    (hc : multicycleDbusResp c resp c') :
    existSR (generalizedRV32ISpec initRegs).internals
      (c, ((lbi, ()), ((sb, lbd), ())))
      (c', ((lbi, ()), (({ sb with coreRespQ := rest }, lbd), ()))) := by
  apply gen_step_nth 0
  refine ⟨_, rfl, ?_⟩
  refine ⟨fun _ => ?_, fun hne => hne rfl⟩
  refine ⟨(c, ((lbi, ()), (({ sb with coreRespQ := rest }, lbd), ()))), resp, ?_, ?_⟩
  · refine ⟨⟨⟨⟨⟨rest, hsb, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · refine ⟨hc, rfl⟩

private theorem gen_step_core_to_sb {initRegs : (Fin 32 → BitVec 32) → Prop}
    {c c' : MulticycleState} {lbi : LoadBufferState (BitVec 32) (BitVec 32)}
    {sb sb' : StoreBufferState} {lbd : LoadBufferState DMemReq (BitVec 32)}
    {req : DMemReq}
    (hc : multicycleDbusReq c req c')
    (hsb : sbCoreReqRule sb req sb') :
    existSR (generalizedRV32ISpec initRegs).internals
      (c, ((lbi, ()), ((sb, lbd), ())))
      (c', ((lbi, ()), ((sb', lbd), ()))) := by
  apply gen_step_nth 1
  refine ⟨_, rfl, ?_⟩
  refine ⟨fun _ => ?_, fun hne => hne rfl⟩
  refine ⟨(c', ((lbi, ()), ((sb, lbd), ()))), req, ?_, ?_⟩
  · refine ⟨hc, rfl⟩
  · refine ⟨⟨⟨⟨hsb, rfl⟩, rfl⟩, rfl⟩, rfl⟩

private theorem gen_step_lbi_to_core {initRegs : (Fin 32 → BitVec 32) → Prop}
    {c c' : MulticycleState} {lbi : LoadBufferState (BitVec 32) (BitVec 32)}
    {sb : StoreBufferState} {lbd : LoadBufferState DMemReq (BitVec 32)}
    {resp : BitVec 32} {rest : List (BitVec 32)}
    (hlbi : lbi.archRespQ = resp :: rest)
    (hc : multicycleIbusResp c resp c') :
    existSR (generalizedRV32ISpec initRegs).internals
      (c, ((lbi, ()), ((sb, lbd), ())))
      (c', (({ lbi with archRespQ := rest }, ()), ((sb, lbd), ()))) := by
  apply gen_step_nth 2
  refine ⟨_, rfl, ?_⟩
  refine ⟨fun _ => ?_, fun hne => hne rfl⟩
  refine ⟨(c, (({ lbi with archRespQ := rest }, ()), ((sb, lbd), ()))), resp, ?_, ?_⟩
  · refine ⟨⟨⟨⟨rest, hlbi, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · refine ⟨hc, rfl⟩

private theorem gen_step_core_to_lbi {initRegs : (Fin 32 → BitVec 32) → Prop}
    {c c' : MulticycleState} {lbi : LoadBufferState (BitVec 32) (BitVec 32)}
    {sb : StoreBufferState} {lbd : LoadBufferState DMemReq (BitVec 32)}
    {addr : BitVec 32}
    (hc : multicycleIbusReq c addr c') :
    existSR (generalizedRV32ISpec initRegs).internals
      (c, ((lbi, ()), ((sb, lbd), ())))
      (c', (({ lbi with outQ := lbi.outQ ++ [(addr, true)] }, ()), ((sb, lbd), ()))) := by
  apply gen_step_nth 3
  refine ⟨_, rfl, ?_⟩
  refine ⟨fun _ => ?_, fun hne => hne rfl⟩
  refine ⟨(c', ((lbi, ()), ((sb, lbd), ()))), addr, ?_, ?_⟩
  · refine ⟨hc, rfl⟩
  · refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

private theorem gen_step_core_nonMem {initRegs : (Fin 32 → BitVec 32) → Prop}
    {c c' : MulticycleState} {lbi : LoadBufferState (BitVec 32) (BitVec 32)}
    {sb : StoreBufferState} {lbd : LoadBufferState DMemReq (BitVec 32)}
    (hc : multicycleExecNonMem c c') :
    existSR (generalizedRV32ISpec initRegs).internals
      (c, ((lbi, ()), ((sb, lbd), ())))
      (c', ((lbi, ()), ((sb, lbd), ()))) := by
  apply gen_step_nth 4
  refine ⟨_, rfl, ?_⟩
  refine ⟨hc, rfl⟩

private theorem gen_step_lbd_to_sb {initRegs : (Fin 32 → BitVec 32) → Prop}
    {c : MulticycleState} {lbi : LoadBufferState (BitVec 32) (BitVec 32)}
    {sb : StoreBufferState} {lbd : LoadBufferState DMemReq (BitVec 32)}
    {resp : BitVec 32} {restLbd : List (BitVec 32)} {fwd : Bool} {restSb : List Bool}
    (hlbd : lbd.archRespQ = resp :: restLbd)
    (hsb : sb.inFlight = fwd :: restSb) :
    existSR (generalizedRV32ISpec initRegs).internals
      (c, ((lbi, ()), ((sb, lbd), ())))
      (c, ((lbi, ()),
        (({ sb with
            inFlight  := restSb
            coreRespQ := if fwd then sb.coreRespQ ++ [resp] else sb.coreRespQ },
          { lbd with archRespQ := restLbd }), ()))) := by
  apply gen_step_nth 9
  refine ⟨_, rfl, ?_⟩
  refine ⟨⟨⟨fun _ => ?_, fun hne => hne rfl⟩, rfl⟩, rfl⟩
  refine ⟨((sb, { lbd with archRespQ := restLbd }), ()), resp, ?_, ?_⟩
  · refine ⟨⟨⟨restLbd, hlbd, rfl⟩, rfl⟩, rfl⟩
  · refine ⟨⟨⟨fwd, restSb, hsb, rfl⟩, rfl⟩, rfl⟩

private theorem gen_step_sb_to_lbd {initRegs : (Fin 32 → BitVec 32) → Prop}
    {c : MulticycleState} {lbi : LoadBufferState (BitVec 32) (BitVec 32)}
    {sb : StoreBufferState} {lbd : LoadBufferState DMemReq (BitVec 32)}
    {req : DMemReq} {fwd : Bool} {rest : List (DMemReq × Bool)}
    (hsb : sb.outQ = (req, fwd) :: rest) :
    existSR (generalizedRV32ISpec initRegs).internals
      (c, ((lbi, ()), ((sb, lbd), ())))
      (c, ((lbi, ()),
        (({ sb with outQ := rest, inFlight := sb.inFlight ++ [fwd] },
          { lbd with outQ := lbd.outQ ++ [(req, true)] }), ()))) := by
  apply gen_step_nth 10
  refine ⟨_, rfl, ?_⟩
  refine ⟨⟨⟨fun _ => ?_, fun hne => hne rfl⟩, rfl⟩, rfl⟩
  refine ⟨(({ sb with outQ := rest, inFlight := sb.inFlight ++ [fwd] }, lbd), ()), req, ?_, ?_⟩
  · refine ⟨⟨⟨fwd, rest, hsb, rfl⟩, rfl⟩, rfl⟩
  · refine ⟨⟨rfl, rfl⟩, rfl⟩

private theorem gen_step_sb_drain {initRegs : (Fin 32 → BitVec 32) → Prop}
    {c : MulticycleState} {lbi : LoadBufferState (BitVec 32) (BitVec 32)}
    {sb : StoreBufferState} {lbd : LoadBufferState DMemReq (BitVec 32)}
    {st : DMemReq} {rest : List DMemReq}
    (hsb : sb.sb = st :: rest) :
    existSR (generalizedRV32ISpec initRegs).internals
      (c, ((lbi, ()), ((sb, lbd), ())))
      (c, ((lbi, ()),
        (({ sb with sb := rest, outQ := sb.outQ ++ [(st, false)] }, lbd), ()))) := by
  apply gen_step_nth 11
  refine ⟨_, rfl, ?_⟩
  refine ⟨⟨⟨⟨⟨st, rest, hsb, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- **Core Architectural Refinement Theorem:**
    The simple 1-instruction-at-a-time multicycle RV32I machine refines the full
    Bourgeat-style Generalized RV32I Specification (`LB_I` + `randomLdIbus` + `SB` +
    `LB_D` + `randomLdDbus`) in native Graphiti `⊑`. -/
theorem multicycleRV32I_refines_generalizedSpec
    (initRegs : (Fin 32 → BitVec 32) → Prop := defaultInitRegs) :
    multicycleRV32I initRegs ⊑ generalizedRV32ISpec initRegs := by
  let mm := matchInterface_multicycle_generalized initRegs
  refine ⟨mm, fun mc gs => gs = embedState mc, ?_, ?_⟩
  · intro mc gs hφ
    subst hφ
    refine ⟨?_, ?_, ?_⟩
    · -- Inputs: `ibus_resp`, `dbus_resp`
      intro ident mc' v hrule
      by_cases hi : ident = ↑"ibus_resp"
      · subst hi
        change BitVec 32 at v
        change multicycleIbusResp mc v mc' at hrule
        obtain ⟨hph, rfl⟩ := hrule
        dsimp only [embedState]
        rw [hph]
        refine ⟨
          (mc, (({ outQ := [], inFlightTags := [], archRespQ := [v], specRespQ := [] }, ()),
            ((StoreBufferState.empty, LoadBufferState.empty), ()))),
          embedState { mc with phase := .exec v },
          ?_, ?_, rfl⟩
        · rw [PortMap.rw_rule_execution (generalized_getIO_ibus_resp initRegs)]
          simp [Module.liftL, Module.liftR, StoreBufferState.empty, LoadBufferState.empty]
          rfl
        · simpa [embedState, StoreBufferState.empty, LoadBufferState.empty] using
            gen_step_lbi_to_core (initRegs := initRegs)
              (c := mc) (c' := { mc with phase := .exec v })
              (lbi := { outQ := [], inFlightTags := [], archRespQ := [v], specRespQ := [] })
              (sb := StoreBufferState.empty) (lbd := LoadBufferState.empty)
              rfl ⟨hph, rfl⟩
      · by_cases hd : ident = ↑"dbus_resp"
        · subst hd
          change BitVec 32 at v
          change multicycleDbusResp mc v mc' at hrule
          rcases hrule with ⟨rd, op, effAddr, hph, rfl⟩ | ⟨hph, rfl⟩
          · -- Load response
            dsimp only [embedState]
            rw [hph]
            let s1 : GeneralizedRV32IState :=
              (mc, ((LoadBufferState.empty, ()),
                (({ sb := [], outQ := [], inFlight := [true], coreRespQ := [] },
                  { outQ := [], inFlightTags := [], archRespQ := [v], specRespQ := [] }), ())))
            let s2 : GeneralizedRV32IState :=
              (mc, ((LoadBufferState.empty, ()),
                (({ sb := [], outQ := [], inFlight := [], coreRespQ := [v] },
                  LoadBufferState.empty), ())))
            refine ⟨s1, embedState { arch := { pc := mc.arch.pc + 4#32,
                                               regs := writeReg mc.arch.regs rd (loadExtract op effAddr v) }
                                     phase := .fetch }, ?_, ?_, rfl⟩
            · rw [PortMap.rw_rule_execution (generalized_getIO_dbus_resp initRegs)]
              simp [Module.liftL, Module.liftR, LoadBufferState.empty, s1]
              rfl
            · apply existSR_transitive _ s1 s2 _
              · simpa [s1, s2, LoadBufferState.empty] using
                  gen_step_lbd_to_sb (initRegs := initRegs)
                    (c := mc) (lbi := LoadBufferState.empty)
                    (sb := { sb := [], outQ := [], inFlight := [true], coreRespQ := [] })
                    (lbd := { outQ := [], inFlightTags := [], archRespQ := [v], specRespQ := [] })
                    rfl rfl
              · simpa [s2, embedState, StoreBufferState.empty, LoadBufferState.empty] using
                  gen_step_sb_to_core (initRegs := initRegs)
                    (c := mc)
                    (c' := { arch := { pc := mc.arch.pc + 4#32
                                       regs := writeReg mc.arch.regs rd (loadExtract op effAddr v) }
                             phase := .fetch })
                    (lbi := LoadBufferState.empty)
                    (sb := { sb := [], outQ := [], inFlight := [], coreRespQ := [v] })
                    (lbd := LoadBufferState.empty)
                    rfl (Or.inl ⟨rd, op, effAddr, hph, rfl⟩)
          · -- Store response (external ack absorbed by SB; queued core ack delivered to core)
            dsimp only [embedState]
            rw [hph]
            let s1 : GeneralizedRV32IState :=
              (mc, ((LoadBufferState.empty, ()),
                (({ sb := [], outQ := [], inFlight := [false], coreRespQ := [0#32] },
                  { outQ := [], inFlightTags := [], archRespQ := [v], specRespQ := [] }), ())))
            let s2 : GeneralizedRV32IState :=
              (mc, ((LoadBufferState.empty, ()),
                (({ sb := [], outQ := [], inFlight := [], coreRespQ := [0#32] },
                  LoadBufferState.empty), ())))
            refine ⟨s1, embedState { arch := { mc.arch with pc := mc.arch.pc + 4#32 }, phase := .fetch },
              ?_, ?_, rfl⟩
            · rw [PortMap.rw_rule_execution (generalized_getIO_dbus_resp initRegs)]
              simp [Module.liftL, Module.liftR, LoadBufferState.empty, s1]
              rfl
            · apply existSR_transitive _ s1 s2 _
              · simpa [s1, s2, LoadBufferState.empty] using
                  gen_step_lbd_to_sb (initRegs := initRegs)
                    (c := mc) (lbi := LoadBufferState.empty)
                    (sb := { sb := [], outQ := [], inFlight := [false], coreRespQ := [0#32] })
                    (lbd := { outQ := [], inFlightTags := [], archRespQ := [v], specRespQ := [] })
                    rfl rfl
              · simpa [s2, embedState, StoreBufferState.empty, LoadBufferState.empty] using
                  gen_step_sb_to_core (initRegs := initRegs)
                    (c := mc)
                    (c' := { arch := { mc.arch with pc := mc.arch.pc + 4#32 }, phase := .fetch })
                    (lbi := LoadBufferState.empty)
                    (sb := { sb := [], outQ := [], inFlight := [], coreRespQ := [0#32] })
                    (lbd := LoadBufferState.empty)
                    rfl (Or.inr ⟨hph, rfl⟩)
        · exfalso
          have hnone : (multicycleRV32I initRegs).inputs.find? ident = none := by
            rw [multicycle_inputs_eq, assoc_find?_cons_local, assoc_find?_cons_local]
            simp [beq_false_of_ne (Ne.symm hi), beq_false_of_ne (Ne.symm hd),
                  AssocList.find?, -AssocList.find?_eq]
          rw [PortMap.rw_rule_execution (PortMap.getIO_none _ _ hnone)] at hrule
          cases hrule
    · -- Outputs: `ibus_req`, `dbus_req`
      intro ident mc' v hrule
      by_cases hi : ident = ↑"ibus_req"
      · subst hi
        change BitVec 32 at v
        change multicycleIbusReq mc v mc' at hrule
        obtain ⟨hph, hv, rfl⟩ := hrule
        dsimp only [embedState]
        rw [hph]
        let s1 : GeneralizedRV32IState :=
          ({ mc with phase := .waitInsn },
            (({ outQ := [(v, true)], inFlightTags := [], archRespQ := [], specRespQ := [] }, ()),
             ((StoreBufferState.empty, LoadBufferState.empty), ())))
        refine ⟨s1, embedState { mc with phase := .waitInsn }, ?_, ?_, rfl⟩
        · simpa [s1, StoreBufferState.empty, LoadBufferState.empty] using
            gen_step_core_to_lbi (initRegs := initRegs)
              (c := mc) (c' := { mc with phase := .waitInsn })
              (lbi := LoadBufferState.empty) (sb := StoreBufferState.empty)
              (lbd := LoadBufferState.empty) ⟨hph, hv, rfl⟩
        · rw [PortMap.rw_rule_execution (generalized_getIO_ibus_req initRegs)]
          simp [Module.liftL, Module.liftR, StoreBufferState.empty, LoadBufferState.empty,
                s1, embedState]
          rfl
      · by_cases hd : ident = ↑"dbus_req"
        · subst hd
          change DMemReq at v
          change multicycleDbusReq mc v mc' at hrule
          obtain ⟨insn, hph, hbranch⟩ := hrule
          rcases hbranch with
            ⟨op, rd, rs1, imm, hdec, haddr, hsel, hwe, rfl⟩ |
            ⟨op, rs1, rs2, imm, hdec, haddr, hwdata, hsel, hwe, rfl⟩
          · -- Load request
            dsimp only [embedState]
            rw [hph]
            let mc' : MulticycleState := { mc with phase := .waitLoad rd op (readReg mc.arch.regs rs1 + imm) }
            let s1 : GeneralizedRV32IState :=
              (mc', ((LoadBufferState.empty, ()),
                (({ sb := [], outQ := [(v, true)], inFlight := [], coreRespQ := [] },
                  LoadBufferState.empty), ())))
            let s2 : GeneralizedRV32IState :=
              (mc', ((LoadBufferState.empty, ()),
                (({ sb := [], outQ := [], inFlight := [true], coreRespQ := [] },
                  { outQ := [(v, true)], inFlightTags := [], archRespQ := [], specRespQ := [] }), ())))
            refine ⟨s2, embedState mc', ?_, ?_, rfl⟩
            · apply existSR_transitive _ _ s1 s2
              · have hsbRule : sbCoreReqRule StoreBufferState.empty v
                    { sb := [], outQ := [(v, true)], inFlight := [], coreRespQ := [] } := by
                  simp [sbCoreReqRule, StoreBufferState.empty, sbLookup, hwe]
                simpa [s1, StoreBufferState.empty, LoadBufferState.empty] using
                  gen_step_core_to_sb (initRegs := initRegs)
                    (c := mc) (c' := mc') (lbi := LoadBufferState.empty)
                    (sb := StoreBufferState.empty)
                    (sb' := { sb := [], outQ := [(v, true)], inFlight := [], coreRespQ := [] })
                    (lbd := LoadBufferState.empty)
                    ⟨insn, hph, Or.inl ⟨op, rd, rs1, imm, hdec, haddr, hsel, hwe, rfl⟩⟩ hsbRule
              · simpa [s1, s2, LoadBufferState.empty] using
                  gen_step_sb_to_lbd (initRegs := initRegs)
                    (c := mc') (lbi := LoadBufferState.empty)
                    (sb := { sb := [], outQ := [(v, true)], inFlight := [], coreRespQ := [] })
                    (lbd := LoadBufferState.empty) rfl
            · rw [PortMap.rw_rule_execution (generalized_getIO_dbus_req initRegs)]
              simp [Module.liftL, Module.liftR, LoadBufferState.empty, s2, embedState, mc']
              rfl
          · -- Store request: enqueue into SB + drain to outQ + forward to LB_D + emit
            dsimp only [embedState]
            rw [hph]
            let mc' : MulticycleState := { mc with phase := .waitStore }
            let s1 : GeneralizedRV32IState :=
              (mc', ((LoadBufferState.empty, ()),
                (({ sb := [v], outQ := [], inFlight := [], coreRespQ := [0#32] },
                  LoadBufferState.empty), ())))
            let s2 : GeneralizedRV32IState :=
              (mc', ((LoadBufferState.empty, ()),
                (({ sb := [], outQ := [(v, false)], inFlight := [], coreRespQ := [0#32] },
                  LoadBufferState.empty), ())))
            let s3 : GeneralizedRV32IState :=
              (mc', ((LoadBufferState.empty, ()),
                (({ sb := [], outQ := [], inFlight := [false], coreRespQ := [0#32] },
                  { outQ := [(v, true)], inFlightTags := [], archRespQ := [], specRespQ := [] }), ())))
            refine ⟨s3, embedState mc', ?_, ?_, rfl⟩
            · apply existSR_transitive _ _ s1 s3
              · have hsbRule : sbCoreReqRule StoreBufferState.empty v
                    { sb := [v], outQ := [], inFlight := [], coreRespQ := [0#32] } := by
                  simp [sbCoreReqRule, StoreBufferState.empty, hwe]
                simpa [s1, StoreBufferState.empty, LoadBufferState.empty] using
                  gen_step_core_to_sb (initRegs := initRegs)
                    (c := mc) (c' := mc') (lbi := LoadBufferState.empty)
                    (sb := StoreBufferState.empty)
                    (sb' := { sb := [v], outQ := [], inFlight := [], coreRespQ := [0#32] })
                    (lbd := LoadBufferState.empty)
                    ⟨insn, hph, Or.inr ⟨op, rs1, rs2, imm, hdec, haddr, hwdata, hsel, hwe, rfl⟩⟩ hsbRule
              · apply existSR_transitive _ s1 s2 s3
                · simpa [s1, s2, LoadBufferState.empty] using
                    gen_step_sb_drain (initRegs := initRegs)
                      (c := mc') (lbi := LoadBufferState.empty)
                      (sb := { sb := [v], outQ := [], inFlight := [], coreRespQ := [0#32] })
                      (lbd := LoadBufferState.empty) rfl
                · simpa [s2, s3, LoadBufferState.empty] using
                    gen_step_sb_to_lbd (initRegs := initRegs)
                      (c := mc') (lbi := LoadBufferState.empty)
                      (sb := { sb := [], outQ := [(v, false)], inFlight := [], coreRespQ := [0#32] })
                      (lbd := LoadBufferState.empty) rfl
            · rw [PortMap.rw_rule_execution (generalized_getIO_dbus_req initRegs)]
              simp [Module.liftL, Module.liftR, LoadBufferState.empty, s3, embedState, mc']
              rfl
        · exfalso
          have hnone : (multicycleRV32I initRegs).outputs.find? ident = none := by
            rw [multicycle_outputs_eq, assoc_find?_cons_local, assoc_find?_cons_local]
            simp [beq_false_of_ne (Ne.symm hi), beq_false_of_ne (Ne.symm hd),
                  AssocList.find?, -AssocList.find?_eq]
          rw [PortMap.rw_rule_execution (PortMap.getIO_none _ _ hnone)] at hrule
          cases hrule
    · -- Internal rule: non-memory instruction execution
      intro rule mc' hmem hrule
      simp only [multicycleRV32I, List.mem_singleton] at hmem
      subst hmem
      obtain ⟨insn, dec, arch', hph, hdec, hexec, rfl⟩ := hrule
      refine ⟨embedState { arch := arch', phase := .fetch }, ?_, rfl⟩
      dsimp only [embedState]
      rw [hph]
      simpa [StoreBufferState.empty, LoadBufferState.empty] using
        gen_step_core_nonMem (initRegs := initRegs)
          (c := mc) (c' := { arch := arch', phase := .fetch })
          (lbi := LoadBufferState.empty) (sb := StoreBufferState.empty)
          (lbd := LoadBufferState.empty) ⟨insn, dec, arch', hph, hdec, hexec, rfl⟩
  · -- Initial states
    intro mc ⟨hph, hpc, hregs⟩
    refine ⟨embedState mc, ?_, rfl⟩
    simp [generalizedRV32ISpec, ibusSubsystem, dbusSubsystem, multicycleRV32I,
          ibusLoadBuffer, dbusLoadBuffer, dbusStoreBuffer, randomLdIbus, randomLdDbus, loadBuffer,
          Module.connect', Module.product, Module.mapPorts, Module.mapInputPorts,
          Module.mapOutputPorts, embedState, LoadBufferState.empty, StoreBufferState.empty,
          hph, hpc, hregs]

end GeneralizedRefinement

/-! ## Part 3: Wishbone Wire-Level Downlift (`downliftWishbone`) -/

/-- Cycle-indexed Wishbone wire state paired with the transaction-level state trace
    `stateSeq : Nat → S` of a Graphiti processor specification. -/
structure WishboneDownliftState (S : Type _) where
  stateSeq   : Nat → S
  o_ibus_adr : BVSignal 32
  o_ibus_cyc : BVSignal 1
  i_ibus_rdt : BVSignal 32
  i_ibus_ack : BVSignal 1
  o_dbus_adr : BVSignal 32
  o_dbus_dat : BVSignal 32
  o_dbus_sel : BVSignal 4
  o_dbus_we  : BVSignal 1
  o_dbus_cyc : BVSignal 1
  i_dbus_rdt : BVSignal 32
  i_dbus_ack : BVSignal 1

/-- Reconstruct the `DMemReq` driven on the Wishbone `dbus` wires at cycle `t`. -/
def dbusReqAt {S : Type _} (st : WishboneDownliftState S) (t : Nat) : DMemReq :=
  { addr  := st.o_dbus_adr t
    wdata := st.o_dbus_dat t
    sel   := st.o_dbus_sel t
    we    := st.o_dbus_we t == 1#1 }

/-- Whether an `ibus` Wishbone transaction from cycle `t - 1` is still awaiting ack entering `t`. -/
def ibusPendingPrev {S : Type _} (st : WishboneDownliftState S) : Nat → Bool
  | 0     => false
  | t + 1 => (st.o_ibus_cyc t == 1#1) && (st.i_ibus_ack t != 1#1)

/-- Whether a `dbus` Wishbone transaction from cycle `t - 1` is still awaiting ack entering `t`. -/
def dbusPendingPrev {S : Type _} (st : WishboneDownliftState S) : Nat → Bool
  | 0     => false
  | t + 1 => (st.o_dbus_cyc t == 1#1) && (st.i_dbus_ack t != 1#1)

/-- Whether a new `ibus` Wishbone transaction begins on cycle `t`. -/
def ibusStart {S : Type _} (st : WishboneDownliftState S) (t : Nat) : Bool :=
  (!ibusPendingPrev st t) && (st.o_ibus_cyc t == 1#1)

/-- Whether an active `ibus` Wishbone transaction completes (is acked) on cycle `t`. -/
def ibusAck {S : Type _} (st : WishboneDownliftState S) (t : Nat) : Bool :=
  (st.o_ibus_cyc t == 1#1) && (st.i_ibus_ack t == 1#1)

/-- Whether a new `dbus` Wishbone transaction begins on cycle `t`. -/
def dbusStart {S : Type _} (st : WishboneDownliftState S) (t : Nat) : Bool :=
  (!dbusPendingPrev st t) && (st.o_dbus_cyc t == 1#1)

/-- Whether an active `dbus` Wishbone transaction completes (is acked) on cycle `t`. -/
def dbusAck {S : Type _} (st : WishboneDownliftState S) (t : Nat) : Bool :=
  (st.o_dbus_cyc t == 1#1) && (st.i_dbus_ack t == 1#1)

/-- Wishbone bus stability invariant: while `cyc = 1` and `ack ≠ 1`, the active request
    remains asserted and unchanged on the next cycle. -/
def WishboneHold {S : Type _} (st : WishboneDownliftState S) (t : Nat) : Prop :=
  (st.o_ibus_cyc t = 1#1 → st.i_ibus_ack t ≠ 1#1 →
    st.o_ibus_cyc (t + 1) = 1#1 ∧ st.o_ibus_adr (t + 1) = st.o_ibus_adr t) ∧
  (st.o_dbus_cyc t = 1#1 → st.i_dbus_ack t ≠ 1#1 →
    st.o_dbus_cyc (t + 1) = 1#1 ∧
    st.o_dbus_adr (t + 1) = st.o_dbus_adr t ∧
    st.o_dbus_dat (t + 1) = st.o_dbus_dat t ∧
    st.o_dbus_sel (t + 1) = st.o_dbus_sel t ∧
    st.o_dbus_we  (t + 1) = st.o_dbus_we  t)

/-- Cycle-`t` correspondence between Wishbone wire events and a Graphiti `Trace String`
    of `spec`:
    - `ibus_req` fires iff `ibusStart st t`, carrying `o_ibus_adr t`.
    - `ibus_resp` fires iff `ibusAck st t`, carrying `i_ibus_rdt t`.
    - `dbus_req` fires iff `dbusStart st t`, carrying `dbusReqAt st t`.
    - `dbus_resp` fires iff `dbusAck st t`, carrying `i_dbus_rdt t`.
    - Silent cycles (`tr = []`) allow any finite sequence of `existSR spec.internals` steps. -/
def MatchesWishboneCycle {S : Type _} (st : WishboneDownliftState S) (t : Nat)
    (tr : Trace String) : Prop :=
  (tr.countP (isOutputEvent ↑"ibus_req")  = if ibusStart st t then 1 else 0) ∧
  (tr.countP (isInputEvent  ↑"ibus_resp") = if ibusAck   st t then 1 else 0) ∧
  (tr.countP (isOutputEvent ↑"dbus_req")  = if dbusStart st t then 1 else 0) ∧
  (tr.countP (isInputEvent  ↑"dbus_resp") = if dbusAck   st t then 1 else 0) ∧
  (∀ p v, .output p v ∈ tr →
    (p = ↑"ibus_req" ∧ v = ⟨BitVec 32, st.o_ibus_adr t⟩) ∨
    (p = ↑"dbus_req" ∧ v = ⟨DMemReq, dbusReqAt st t⟩)) ∧
  (∀ p v, .input p v ∈ tr →
    (p = ↑"ibus_resp" ∧ v = ⟨BitVec 32, st.i_ibus_rdt t⟩) ∨
    (p = ↑"dbus_resp" ∧ v = ⟨BitVec 32, st.i_dbus_rdt t⟩))

/-- An empty-trace `star` run of `spec` is equivalent to `existSR spec.internals`
    (so bit-serial internal cycles collapse cleanly into silent `existSR` steps). -/
theorem existSR_iff_star_nil {S : Type _} (spec : StringModule S) (s₁ s₂ : S) :
    existSR spec.internals s₁ s₂ ↔
      @star _ _ (Module.state_transition spec) ⟨s₁, spec⟩ [] ⟨s₂, spec⟩ := by
  constructor
  · apply Module.existSR_implies_empty_steps
  · intro hStar
    generalize hA : (⟨s₁, spec⟩ : Module.State String S) = stA at hStar
    generalize hB : (⟨s₂, spec⟩ : Module.State String S) = stB at hStar
    generalize hE : ([] : Trace String) = tr at hStar
    induction hStar generalizing s₁ s₂ with
    | refl =>
      subst hA
      cases hB
      apply existSR.done
    | step st1 st2 st3 e1 e2 hstep _ ih =>
      subst hA
      have hNil : e1 = [] ∧ e2 = [] := List.append_eq_nil_iff.mp hE.symm
      obtain ⟨rfl, rfl⟩ := hNil
      obtain ⟨mid, mMid⟩ := st2
      have hmEq : mMid = spec := Module.step_preserve_mod spec hstep
      subst hmEq
      cases hstep with
      | internal hmem hrule =>
        apply existSR.step _ mid _ _ hmem hrule (ih mid s₂ rfl hB rfl)

/-- Downlift any transaction-level Wishbone processor `StringModule S` into a Layer-1
    cycle-accurate `StringModule` exposing SERV's exact 11 Wishbone wire signals. -/
def downliftWishbone {S : Type _} (spec : StringModule S) :
    StringModule (WishboneDownliftState S) where
  inputs := [
    (↑"i_ibus_rdt", ⟨BVSignal 32, fun st tok st' => st' = st ∧ tok = st.i_ibus_rdt⟩),
    (↑"i_ibus_ack", ⟨BVSignal 1,  fun st tok st' => st' = st ∧ tok = st.i_ibus_ack⟩),
    (↑"i_dbus_rdt", ⟨BVSignal 32, fun st tok st' => st' = st ∧ tok = st.i_dbus_rdt⟩),
    (↑"i_dbus_ack", ⟨BVSignal 1,  fun st tok st' => st' = st ∧ tok = st.i_dbus_ack⟩)
  ].toAssocList
  outputs := [
    (↑"o_ibus_adr", ⟨BVSignal 32, fun st tok st' => st' = st ∧ tok = st.o_ibus_adr⟩),
    (↑"o_ibus_cyc", ⟨BVSignal 1,  fun st tok st' => st' = st ∧ tok = st.o_ibus_cyc⟩),
    (↑"o_dbus_adr", ⟨BVSignal 32, fun st tok st' => st' = st ∧ tok = st.o_dbus_adr⟩),
    (↑"o_dbus_dat", ⟨BVSignal 32, fun st tok st' => st' = st ∧ tok = st.o_dbus_dat⟩),
    (↑"o_dbus_sel", ⟨BVSignal 4,  fun st tok st' => st' = st ∧ tok = st.o_dbus_sel⟩),
    (↑"o_dbus_we",  ⟨BVSignal 1,  fun st tok st' => st' = st ∧ tok = st.o_dbus_we⟩),
    (↑"o_dbus_cyc", ⟨BVSignal 1,  fun st tok st' => st' = st ∧ tok = st.o_dbus_cyc⟩)
  ].toAssocList
  internals := []
  init_state := fun st =>
    spec.init_state (st.stateSeq 0) ∧
    (∀ t : Nat, WishboneHold st t) ∧
    (∀ t : Nat, ∃ tr : Trace String,
      MatchesWishboneCycle st t tr ∧
      @star _ _ (Module.state_transition spec) ⟨st.stateSeq t, spec⟩ tr ⟨st.stateSeq (t + 1), spec⟩)

instance statelessIO_downliftWishbone {S : Type _} (spec : StringModule S) :
    StatelessIO (downliftWishbone spec) where
  inputs_stateless := stateless_of_assoc _ (by simp [downliftWishbone])
  outputs_stateless := stateless_of_assoc _ (by simp [downliftWishbone])

/-- `downliftWishbone` always exposes the same 11-wire Wishbone interface. -/
instance matchInterface_downliftWishbone {S₁ S₂ : Type _}
    (spec₁ : StringModule S₁) (spec₂ : StringModule S₂) :
    MatchInterface (downliftWishbone spec₁) (downliftWishbone spec₂) := by
  apply MatchInterface_simpler <;> intro ident
  · simp only [downliftWishbone, List.toAssocList, AssocList.find?_mapVal,
               assoc_find?_cons_local, apply_ite (Option.map Sigma.fst), Option.map_some]
    rfl
  · simp only [downliftWishbone, List.toAssocList, AssocList.find?_mapVal,
               assoc_find?_cons_local, apply_ite (Option.map Sigma.fst), Option.map_some]
    rfl

private theorem portIn_transfer_wb {S₁ S₂ T : Type _}
    {m₁ : StringModule S₁} {m₂ : StringModule S₂} {s₁ : S₁} {s₂ : S₂}
    {p : InternalPort String} {v : Σ U : Type, U}
    {f₁ : S₁ → T} {f₂ : S₂ → T}
    (hg1 : m₁.inputs.getIO p = ⟨T, fun s tok s' => s' = s ∧ tok = f₁ s⟩)
    (hg2 : m₂.inputs.getIO p = ⟨T, fun s tok s' => s' = s ∧ tok = f₂ s⟩)
    (hf : f₂ s₂ = f₁ s₁)
    (hp : portIn m₁ s₁ p v) :
    portIn m₂ s₂ p v := by
  rw [portIn_of_getIO_eq hg1] at hp
  rw [portIn_of_getIO_eq hg2]
  obtain ⟨hEq, _, htok⟩ := hp
  refine ⟨hEq, rfl, by rw [htok, hf]⟩

private theorem portOut_transfer_wb {S₁ S₂ T : Type _}
    {m₁ : StringModule S₁} {m₂ : StringModule S₂} {s₁ : S₁} {s₂ : S₂}
    {p : InternalPort String} {v : Σ U : Type, U}
    {f₁ : S₁ → T} {f₂ : S₂ → T}
    (hg1 : m₁.outputs.getIO p = ⟨T, fun s tok s' => s' = s ∧ tok = f₁ s⟩)
    (hg2 : m₂.outputs.getIO p = ⟨T, fun s tok s' => s' = s ∧ tok = f₂ s⟩)
    (hf : f₂ s₂ = f₁ s₁)
    (hp : portOut m₁ s₁ p v) :
    portOut m₂ s₂ p v := by
  rw [portOut_of_getIO_eq hg1] at hp
  rw [portOut_of_getIO_eq hg2]
  obtain ⟨hEq, _, htok⟩ := hp
  refine ⟨hEq, rfl, by rw [htok, hf]⟩

/-- Transfer observational `portIn` across two `downliftWishbone` states sharing identical
    wire signals. -/
private theorem downliftWishbone_portIn_transfer {S₁ S₂ : Type _}
    (spec₁ : StringModule S₁) (spec₂ : StringModule S₂)
    (st₁ : WishboneDownliftState S₁) (st₂ : WishboneDownliftState S₂)
    (h1 : st₂.i_ibus_rdt = st₁.i_ibus_rdt)
    (h2 : st₂.i_ibus_ack = st₁.i_ibus_ack)
    (h3 : st₂.i_dbus_rdt = st₁.i_dbus_rdt)
    (h4 : st₂.i_dbus_ack = st₁.i_dbus_ack)
    (p : InternalPort String) (v : Σ T : Type, T)
    (hp : portIn (downliftWishbone spec₁) st₁ p v) :
    portIn (downliftWishbone spec₂) st₂ p v := by
  by_cases hp1 : p = ↑"i_ibus_rdt"
  · subst hp1; apply portIn_transfer_wb rfl rfl h1 hp
  · by_cases hp2 : p = ↑"i_ibus_ack"
    · subst hp2; apply portIn_transfer_wb rfl rfl h2 hp
    · by_cases hp3 : p = ↑"i_dbus_rdt"
      · subst hp3; apply portIn_transfer_wb rfl rfl h3 hp
      · by_cases hp4 : p = ↑"i_dbus_ack"
        · subst hp4; apply portIn_transfer_wb rfl rfl h4 hp
        · exfalso
          have hnone : (downliftWishbone spec₁).inputs.find? p = none := by
            simp only [downliftWishbone, List.toAssocList, assoc_find?_cons_local]
            simp [beq_false_of_ne (Ne.symm hp1), beq_false_of_ne (Ne.symm hp2),
                  beq_false_of_ne (Ne.symm hp3), beq_false_of_ne (Ne.symm hp4),
                  AssocList.find?, -AssocList.find?_eq]
          rw [portIn_of_getIO_eq (PortMap.getIO_none _ _ hnone)] at hp
          cases hp.2

/-- Transfer observational `portOut` across two `downliftWishbone` states sharing identical
    wire signals. -/
private theorem downliftWishbone_portOut_transfer {S₁ S₂ : Type _}
    (spec₁ : StringModule S₁) (spec₂ : StringModule S₂)
    (st₁ : WishboneDownliftState S₁) (st₂ : WishboneDownliftState S₂)
    (h1 : st₂.o_ibus_adr = st₁.o_ibus_adr)
    (h2 : st₂.o_ibus_cyc = st₁.o_ibus_cyc)
    (h3 : st₂.o_dbus_adr = st₁.o_dbus_adr)
    (h4 : st₂.o_dbus_dat = st₁.o_dbus_dat)
    (h5 : st₂.o_dbus_sel = st₁.o_dbus_sel)
    (h6 : st₂.o_dbus_we  = st₁.o_dbus_we)
    (h7 : st₂.o_dbus_cyc = st₁.o_dbus_cyc)
    (p : InternalPort String) (v : Σ T : Type, T)
    (hp : portOut (downliftWishbone spec₁) st₁ p v) :
    portOut (downliftWishbone spec₂) st₂ p v := by
  by_cases hp1 : p = ↑"o_ibus_adr"
  · subst hp1; apply portOut_transfer_wb rfl rfl h1 hp
  · by_cases hp2 : p = ↑"o_ibus_cyc"
    · subst hp2; apply portOut_transfer_wb rfl rfl h2 hp
    · by_cases hp3 : p = ↑"o_dbus_adr"
      · subst hp3; apply portOut_transfer_wb rfl rfl h3 hp
      · by_cases hp4 : p = ↑"o_dbus_dat"
        · subst hp4; apply portOut_transfer_wb rfl rfl h4 hp
        · by_cases hp5 : p = ↑"o_dbus_sel"
          · subst hp5; apply portOut_transfer_wb rfl rfl h5 hp
          · by_cases hp6 : p = ↑"o_dbus_we"
            · subst hp6; apply portOut_transfer_wb rfl rfl h6 hp
            · by_cases hp7 : p = ↑"o_dbus_cyc"
              · subst hp7; apply portOut_transfer_wb rfl rfl h7 hp
              · exfalso
                have hnone : (downliftWishbone spec₁).outputs.find? p = none := by
                  simp only [downliftWishbone, List.toAssocList, assoc_find?_cons_local]
                  simp [beq_false_of_ne (Ne.symm hp1), beq_false_of_ne (Ne.symm hp2),
                        beq_false_of_ne (Ne.symm hp3), beq_false_of_ne (Ne.symm hp4),
                        beq_false_of_ne (Ne.symm hp5), beq_false_of_ne (Ne.symm hp6),
                        beq_false_of_ne (Ne.symm hp7),
                        AssocList.find?, -AssocList.find?_eq]
                rw [portOut_of_getIO_eq (PortMap.getIO_none _ _ hnone)] at hp
                cases hp.2

/-- **Wishbone Downlift Monotonicity Theorem:**
    Any Graphiti token-level refinement `spec₁ ⊑ spec₂` automatically downlifts to a
    Layer-1 cycle-accurate Wishbone wire-level refinement
    `downliftWishbone spec₁ ⊑_sync downliftWishbone spec₂`. -/
theorem downliftWishbone_monotone {S₁ S₂ : Type _}
    {spec₁ : StringModule S₁} {spec₂ : StringModule S₂}
    (hRef : spec₁ ⊑ spec₂) :
    downliftWishbone spec₁ ⊑_sync downliftWishbone spec₂ := by
  obtain ⟨mm, φ, hφ_step, hφ_init⟩ := hRef
  refine ⟨matchInterface_downliftWishbone spec₁ spec₂, fun st₁ hv₁ => ?_⟩
  simp only [syncValid, downliftWishbone, List.not_mem_nil, IsEmpty.forall_iff,
             implies_true, and_true] at hv₁
  obtain ⟨hInit₁, hHold₁, hSteps₁⟩ := hv₁
  have hStepEx : ∀ t (s₂ : S₂), φ (st₁.stateSeq t) s₂ →
      ∃ s₂', φ (st₁.stateSeq (t + 1)) s₂' ∧
        ∃ tr, MatchesWishboneCycle st₁ t tr ∧
          @star _ _ (Module.state_transition spec₂) ⟨s₂, spec₂⟩ tr ⟨s₂', spec₂⟩ := by
    intro t s₂ hφt
    obtain ⟨tr, hMatch, hStar₁⟩ := hSteps₁ t
    obtain ⟨⟨s₂', m₂'⟩, hStar₂, hφ'⟩ :=
      Module.refines_implies_star_preservation spec₁ spec₂ hφ_step
        ⟨st₁.stateSeq t, spec₁⟩ s₂ ⟨st₁.stateSeq (t + 1), spec₁⟩ tr hStar₁ rfl hφt
    have hmEq : m₂' = spec₂ := Module.steps_preserve_mod spec₂ hStar₂
    subst hmEq
    refine ⟨s₂', hφ', tr, hMatch, hStar₂⟩
  let s0Pair : { s : S₂ // spec₂.init_state s ∧ φ (st₁.stateSeq 0) s } :=
    ⟨Classical.choose (hφ_init (st₁.stateSeq 0) hInit₁),
     Classical.choose_spec (hφ_init (st₁.stateSeq 0) hInit₁)⟩
  let seqPair : ∀ t : Nat, { s : S₂ // φ (st₁.stateSeq t) s } :=
    Nat.rec ⟨s0Pair.1, s0Pair.2.2⟩ fun t ih =>
      ⟨Classical.choose (hStepEx t ih.1 ih.2),
       (Classical.choose_spec (hStepEx t ih.1 ih.2)).1⟩
  let st₂ : WishboneDownliftState S₂ := {
    stateSeq   := fun t => (seqPair t).1
    o_ibus_adr := st₁.o_ibus_adr
    o_ibus_cyc := st₁.o_ibus_cyc
    i_ibus_rdt := st₁.i_ibus_rdt
    i_ibus_ack := st₁.i_ibus_ack
    o_dbus_adr := st₁.o_dbus_adr
    o_dbus_dat := st₁.o_dbus_dat
    o_dbus_sel := st₁.o_dbus_sel
    o_dbus_we  := st₁.o_dbus_we
    o_dbus_cyc := st₁.o_dbus_cyc
    i_dbus_rdt := st₁.i_dbus_rdt
    i_dbus_ack := st₁.i_dbus_ack
  }
  have hIbusPend : ∀ t, ibusPendingPrev st₂ t = ibusPendingPrev st₁ t := by
    intro t; cases t <;> rfl
  have hDbusPend : ∀ t, dbusPendingPrev st₂ t = dbusPendingPrev st₁ t := by
    intro t; cases t <;> rfl
  refine ⟨st₂, ?_, ?_, ?_⟩
  · simp only [syncValid, downliftWishbone, List.not_mem_nil, IsEmpty.forall_iff,
               implies_true, and_true]
    refine ⟨s0Pair.2.1, fun t => hHold₁ t, fun t => ?_⟩
    obtain ⟨tr, hMatch, hStar₂⟩ := (Classical.choose_spec (hStepEx t (seqPair t).1 (seqPair t).2)).2
    refine ⟨tr, ?_, hStar₂⟩
    obtain ⟨hC1, hC2, hC3, hC4, hOut, hIn⟩ := hMatch
    have hIS : ibusStart st₂ t = ibusStart st₁ t := by
      simp only [ibusStart, hIbusPend, st₂]
    have hIA : ibusAck st₂ t = ibusAck st₁ t := rfl
    have hDS : dbusStart st₂ t = dbusStart st₁ t := by
      simp only [dbusStart, hDbusPend, st₂]
    have hDA : dbusAck st₂ t = dbusAck st₁ t := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [hIS]
    · rwa [hIA]
    · rwa [hDS]
    · rwa [hDA]
    · simpa only [dbusReqAt, st₂] using hOut
    · simpa only [st₂] using hIn
  · intro p v hp
    apply downliftWishbone_portIn_transfer spec₁ spec₂ st₁ st₂ rfl rfl rfl rfl p v hp
  · intro p v hp
    apply downliftWishbone_portOut_transfer spec₁ spec₂ st₁ st₂ rfl rfl rfl rfl rfl rfl rfl p v hp

/-- **End-to-End Wishbone Wire-Level Corollary:**
    The Wishbone-downlifted multicycle RV32I machine refines the Wishbone-downlifted
    Generalized RV32I Specification in Layer-1 `⊑_sync`. -/
theorem multicycleRV32I_wishbone_refines_generalized
    (initRegs : (Fin 32 → BitVec 32) → Prop := defaultInitRegs) :
    downliftWishbone (multicycleRV32I initRegs) ⊑_sync
      downliftWishbone (generalizedRV32ISpec initRegs) :=
  downliftWishbone_monotone (multicycleRV32I_refines_generalizedSpec initRegs)

/-! ## Part 4: Axiom Audit -/

#print axioms multicycleRV32I_refines_generalizedSpec
#print axioms existSR_iff_star_nil
#print axioms downliftWishbone_monotone
#print axioms multicycleRV32I_wishbone_refines_generalized

end Graphiti.RTLIL.GeneralizedRV32ISpec
