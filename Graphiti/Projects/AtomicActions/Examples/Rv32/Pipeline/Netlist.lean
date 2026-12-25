/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Decode
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Execute
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Rules

/-!
# The netlist of the pipelined RV32I processor

`glue` has the ports, the control computed from the rules, and the gates of each stage.  `rtl`
adds the seven parts.
-/

namespace Graphiti.AtomicActions.Rv32.Pipeline

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open Datapath (pc insn v1 v2 answer todo not1 and1)

/-! ## The commit stage -/

/-- What is on top of `e`: the bits of `todoOf`.  The last five are where `Datapath.loads` reads
what to do with the answer of a load. -/
abbrev top := 7300
def topBits : List Bit := bus 70 top ++ bus 5 (todo + 37)

/-- What `store` and `load` send to the data memory.  The data are always those of `store`: a
load has none. -/
def sendBits : List Bit := bus 32 7900 ++ bus 32 (top + 33) ++ bus 4 7940 ++ [.net 7234]

/-- Which rule may run the instruction in `d`, and which one may finish the oldest in `e`. -/
def stageGates : List Cell := [
  not1 Execute.isSt 7406, and1 Execute.isReq 7406 7405, not1 7405 7404, not1 Execute.isReq 7407,
  not1 top 7401, not1 (top + 69) 7402, not1 (top + 32) 7403,
  ⟨"answer", .mux 32 (bus 32 7700) (bus 32 7800) [.net (top + 32)] (bus 32 answer)⟩,
  ⟨"send_addr", .mux 32 Execute.address (bus 32 (top + 1)) [.net 7234] (bus 32 7900)⟩,
  ⟨"send_sel", .mux 4 (bus 4 Execute.lane) (bus 4 (top + 65)) [.net 7234] (bus 4 7940)⟩]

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
  cells := control.gates ++ Decode.cells ++ Execute.cells ++ (Datapath.loads ++ stageGates)
  inits := []
  netnames := []

/-! ## The parts -/

def uX : Instance := ⟨"x", Board.rtl, 20000, [("clk", [.net 2]), ("wr_valid", [.net 7203]),
  ("wr_ready", [.net 7202]), ("wr_data", bus 32 Datapath.loaded), ("fill_valid", [.net 7222]),
  ("fill_ready", [.net 7221]), ("fill_known", [.net 7407]), ("fill_data", bus 32 Execute.value),
  ("skip_valid", [.net 7240]), ("skip_ready", [.net 7223]), ("rd_valid", [.net 7201]),
  ("rd_ready", [.net 7246]), ("rd_use1", [.net Decode.use1]), ("rd_use2", [.net Decode.use2]),
  ("rd_addr1", bus 5 (insn + 15)), ("rd_addr2", bus 5 (insn + 20)), ("rd_dst", bus 5 Decode.dst),
  ("rd_data1", bus 32 v1), ("rd_data2", bus 32 v2)]⟩

def uP : Instance := ⟨"p", PcUnit.rtl, 22000, [("clk", [.net 2]), ("come_valid", [.net 7246]),
  ("come_ready", [.net 7224]), ("come_pc", bus 32 pc), ("run_valid", [.net 7205]),
  ("run_ready", [.net 7204]), ("indirect", [.net (Execute.d + 134)]), ("jump", [.net Execute.jump]),
  ("ptr", Execute.pointer), ("target", bus 32 (Execute.d + 64)), ("next4", bus 32 (Execute.d + 96)),
  ("skip_valid", [.net 7240]), ("skip_ready", [.net 7206]), ("guess_ready", [.net 7248]),
  ("guess", bus 32 8000)]⟩

def uIb : Instance := ⟨"ib", Loader.rtl 32 32 32 [] (bus 32 100) false, 30000, [("clk", [.net 2]),
  ("send_valid", [.net 7248]), ("send_ready", [.net 7208]), ("send_data", bus 32 8000),
  ("req_valid", [.net 3]), ("req_ready", [.net 4]), ("req_data", bus 32 700),
  ("resp_valid", [.net 5]), ("resp_ready", [.net 6]), ("resp_data", bus 32 800),
  ("recv_valid", [.net 7207]), ("recv_ready", [.net 7246]), ("recv_data", bus 32 pc ++ bus 32 insn)]⟩

def uDb : Instance := ⟨"db", Loader.rtl 69 1 0 Loader.droppedGates [.net 20] true, 40000,
  [("clk", [.net 2]), ("send_valid", [.net 7211]), ("send_ready", [.net 7210]),
    ("send_data", sendBits), ("req_valid", [.net 7]), ("req_ready", [.net 8]),
    ("req_data", bus 69 900), ("resp_valid", [.net 9]), ("resp_ready", [.net 10]),
    ("resp_data", bus 32 2000), ("recv_valid", [.net 7209]), ("recv_ready", [.net 7232]),
    ("recv_data", bus 32 7700)]⟩

def uMm : Instance := ⟨"mm", Client.rtl 69 1 32, 50000, [("clk", [.net 2]),
  ("send_valid", [.net 7238]), ("send_ready", [.net 7213]), ("send_ask", bus 69 (top + 1)),
  ("send_note", [.zero]), ("req_valid", [.net 11]), ("req_ready", [.net 12]),
  ("req_ask", bus 69 7000), ("resp_valid", [.net 13]), ("resp_ready", [.net 14]),
  ("resp_data", bus 32 7100), ("recv_valid", [.net 7212]), ("recv_ready", [.net 7230]),
  ("recv_note", [.net 7832]), ("recv_data", bus 32 7800)]⟩

def uD : Instance := ⟨"d", Queue.rtl 140, 52000, [("clk", [.net 2]), ("enq_valid", [.net 7246]),
  ("enq_ready", [.net 7216]), ("enq_data", Decode.bits), ("deq_valid", [.net 7214]),
  ("deq_ready", [.net 7215]), ("deq_data", bus 140 Execute.d)]⟩

def uE : Instance := ⟨"e", Todos.rtl, 54000, [("clk", [.net 2]), ("enq_valid", [.net 7220]),
  ("enq_ready", [.net 7219]), ("enq_data", Execute.newBits), ("deq_valid", [.net 7217]),
  ("deq_ready", [.net 7218]), ("first_ready", [.net 7238]), ("deq_data", topBits)]⟩

set_option maxRecDepth 100000 in
def rtl : YosysModule := yosys_eval% assemble glue [uX, uP, uIb, uDb, uMm, uD, uE]

end Graphiti.AtomicActions.Rv32.Pipeline
