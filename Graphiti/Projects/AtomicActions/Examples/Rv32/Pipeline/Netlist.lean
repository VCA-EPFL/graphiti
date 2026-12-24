/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Datapath
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Rules

/-!
# The netlist of the pipelined RV32I processor

`glue` has the ports, the control computed from the rules, the datapath of the first
processor, and the gates between the stages.  `rtl` adds the seven parts.
-/

namespace Graphiti.AtomicActions.Rv32.Pipeline

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open Datapath hiding cells

/-! ## The nets between the stages -/

/-- What `ib.recv` gives: the address, then the instruction. -/
abbrev got := 8100
/-- The two words that `x.rd` gives. -/
abbrev read1 := 8200
abbrev read2 := 8232

/-- What is on top of `e`: the bits of `todoOf`.  The last ten are where the datapath reads
what to do with the answer of a load. -/
abbrev top := 7300
def topBits : List Bit := bus 70 top ++ bus 10 (todo + 32)

/-- The request that the datapath computes. -/
def askBits : List Bit := reqAddr ++ bus 32 reqData ++ bus 4 reqSel ++ [.net isStore]

/-- What goes into `e`. -/
def newBits : List Bit := [.net 7412] ++ reqAddr ++ bus 32 7500 ++ bus 4 reqSel ++ [.net isStore] ++
  bus 5 7440 ++ bus 3 (insn + 12) ++ bus 2 addr

/-! ## The gates -/

/-- `rd`: 0 for a branch or a store. -/
def decodeGates : List Cell := [
  ⟨"no_rd", .binary .eq false false 6 6 1 (bus 6 (got + 32)) (constBits 6 0x23) [.net 7413]⟩,
  ⟨"dst", .mux 5 (bus 5 (got + 39)) (constBits 5 0) [.net 7413] (bus 5 7460)⟩]

/-- Which rule may take the instruction, and what is left to do.  On the wrong path, net
7206 is 1, and nothing is left: a write to `x0`. -/
def runGates : List Cell := [
  not1 7206 7404, not1 isStore 7405, not1 (addr + 31) 7406,
  and1 isMem 7405 7407, and1 7407 7406 7408,
  or1 isExec isMem 7409, not1 7408 7410, and1 7409 7410 7411,
  and1 isMem 7404 7412,
  ⟨"new_rd", .mux 5 (constBits 5 0) (bus 5 Datapath.rd) [.net 7404] (bus 5 7440)⟩,
  ⟨"new_data", .mux 32 (bus 32 value) (bus 32 reqData) [.net isMem] (bus 32 7500)⟩]

/-- Which rule may finish the oldest instruction, what it writes, and what it sends. -/
def commitGates : List Cell := [
  not1 top 7401, not1 (top + 69) 7402, not1 (top + 32) 7403,
  ⟨"answer", .mux 32 (bus 32 7700) (bus 32 7800) [.net (top + 32)] (bus 32 answer)⟩,
  ⟨"wr_addr", .mux 5 (bus 5 (todo + 32)) (constBits 5 0) [.net 7234] (bus 5 7450)⟩,
  ⟨"wr_data", .mux 32 (bus 32 (top + 33)) (bus 32 Datapath.loaded) [.net top] (bus 32 7600)⟩,
  -- `store` and `load` both send to the data memory
  ⟨"send_data", .mux 69 askBits (bus 69 (top + 1)) [.net 7234] (bus 69 7900)⟩]

/-- The ports `dbus_req` and `mmio_req` show the bits `bus 69 900` and `bus 69 7000`. -/
def glue : YosysModule where
  name := "rv32i_pipeline"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"ibus_req_valid", .output, [.net 3]⟩,
    ⟨"ibus_req_ready", .input, [.net 4]⟩, ⟨"ibus_req_addr", .output, bus 32 700⟩,
    ⟨"ibus_resp_valid", .input, [.net 5]⟩, ⟨"ibus_resp_ready", .output, [.net 6]⟩,
    ⟨"ibus_resp_data", .input, bus 32 800⟩, ⟨"dbus_req_valid", .output, [.net 7]⟩,
    ⟨"dbus_req_ready", .input, [.net 8]⟩, ⟨"dbus_req_addr", .output, bus 32 900⟩,
    ⟨"dbus_req_data", .output, bus 32 932⟩, ⟨"dbus_req_sel", .output, bus 4 964⟩,
    ⟨"dbus_req_we", .output, [.net 968]⟩, ⟨"dbus_resp_valid", .input, [.net 9]⟩,
    ⟨"dbus_resp_ready", .output, [.net 10]⟩, ⟨"dbus_resp_data", .input, bus 32 2000⟩,
    ⟨"mmio_req_valid", .output, [.net 11]⟩, ⟨"mmio_req_ready", .input, [.net 12]⟩,
    ⟨"mmio_req_addr", .output, bus 32 7000⟩, ⟨"mmio_req_data", .output, bus 32 7032⟩,
    ⟨"mmio_req_sel", .output, bus 4 7064⟩, ⟨"mmio_req_we", .output, [.net 7068]⟩,
    ⟨"mmio_resp_valid", .input, [.net 13]⟩, ⟨"mmio_resp_ready", .output, [.net 14]⟩,
    ⟨"mmio_resp_data", .input, bus 32 7100⟩]
  cells := control.gates ++ Datapath.cells ++ (decodeGates ++ runGates ++ commitGates)
  inits := []
  netnames := []

/-! ## The parts -/

def uX : Instance := ⟨"x", Board.rtl, 20000, [("clk", [.net 2]), ("rd_valid", [.net 7201]),
  ("rd_ready", [.net 7246]), ("rd_addr1", bus 5 (got + 47)), ("rd_addr2", bus 5 (got + 52)),
  ("rd_dst", bus 5 7460), ("rd_data1", bus 32 read1), ("rd_data2", bus 32 read2),
  ("wr_valid", [.net 7203]), ("wr_ready", [.net 7202]), ("wr_addr", bus 5 7450),
  ("wr_data", bus 32 7600)]⟩

def uP : Instance := ⟨"p", PcUnit.rtl, 22000, [("clk", [.net 2]), ("run_valid", [.net 7205]),
  ("run_ready", [.net 7204]), ("skip_valid", [.net 7240]), ("skip_ready", [.net 7206]),
  ("pc", bus 32 pc), ("next", bus 32 Datapath.next), ("guess_ready", [.net 7248]),
  ("guess", bus 32 8000)]⟩

def uIb : Instance := ⟨"ib", Loader.rtl 32 32 32 0 false, 30000, [("clk", [.net 2]),
  ("send_valid", [.net 7248]), ("send_ready", [.net 7208]), ("send_data", bus 32 8000),
  ("req_valid", [.net 3]), ("req_ready", [.net 4]), ("req_data", bus 32 700),
  ("resp_valid", [.net 5]), ("resp_ready", [.net 6]), ("resp_data", bus 32 800),
  ("recv_valid", [.net 7207]), ("recv_ready", [.net 7246]), ("recv_data", bus 64 got)]⟩

def uDb : Instance := ⟨"db", Loader.rtl 69 1 0 68 true, 40000, [("clk", [.net 2]),
  ("send_valid", [.net 7211]), ("send_ready", [.net 7210]), ("send_data", bus 69 7900),
  ("req_valid", [.net 7]), ("req_ready", [.net 8]), ("req_data", bus 69 900),
  ("resp_valid", [.net 9]), ("resp_ready", [.net 10]), ("resp_data", bus 32 2000),
  ("recv_valid", [.net 7209]), ("recv_ready", [.net 7232]), ("recv_data", bus 32 7700)]⟩

def uMm : Instance := ⟨"mm", Client.rtl 69 1 32, 50000, [("clk", [.net 2]),
  ("send_valid", [.net 7238]), ("send_ready", [.net 7213]), ("send_ask", bus 69 (top + 1)),
  ("send_note", [.zero]), ("req_valid", [.net 11]), ("req_ready", [.net 12]),
  ("req_ask", bus 69 7000), ("resp_valid", [.net 13]), ("resp_ready", [.net 14]),
  ("resp_data", bus 32 7100), ("recv_valid", [.net 7212]), ("recv_ready", [.net 7230]),
  ("recv_note", [.net 7832]), ("recv_data", bus 32 7800)]⟩

def uD : Instance := ⟨"d", Queue.rtl 128, 52000, [("clk", [.net 2]), ("enq_valid", [.net 7246]),
  ("enq_ready", [.net 7216]), ("enq_data", bus 64 got ++ (bus 32 read1 ++ bus 32 read2)),
  ("deq_valid", [.net 7214]), ("deq_ready", [.net 7215]),
  ("deq_data", bus 32 pc ++ (bus 32 insn ++ (bus 32 v1 ++ bus 32 v2)))]⟩

def uE : Instance := ⟨"e", Todos.rtl, 54000, [("clk", [.net 2]), ("enq_valid", [.net 7220]),
  ("enq_ready", [.net 7219]), ("enq_data", newBits), ("deq_valid", [.net 7217]),
  ("deq_ready", [.net 7218]), ("first_ready", [.net 7238]), ("deq_data", topBits)]⟩

set_option maxRecDepth 100000 in
def rtl : YosysModule := yosys_eval% assemble glue [uX, uP, uIb, uDb, uMm, uD, uE]

end Graphiti.AtomicActions.Rv32.Pipeline
