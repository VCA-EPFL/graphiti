/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Commit
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Rules
import Graphiti.Projects.AtomicActions.Lowering.Stage

/-!
# The netlist of the pipelined RV32I processor

`glue` has the ports, the gates that fire the rules, and the gates of each stage.  `rtl` adds the
seven parts.
-/

namespace Graphiti.AtomicActions.Rv32.Pipeline

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open Datapath (pc insn v1 v2 todo)
open Commit (top topBits dev isSt kept)

/-! ## The control

Each rule looks at the data that says if it applies, and at the parts that can refuse.  `run` is
net 7222: the instruction in `d` runs, with the rule `exec` or `load`.  Net 7203 is "the oldest thing
to do is done". -/

/-- "The instruction in `ib` is on the wrong path": it was noted with another epoch.  -/
def stale := 7320

def controlGates : List Cell := open Gate in [
  -- the commit stage
  not top 7310, not dev 7311,
  all [7217, top] 7236, all [7217, isSt, 7311, 7210] 7234, all [7217, top + 43, 7311, 7209] 7232,
  all [7217, 7310, dev, 7212] 7230, all [7217, 7310, dev, 7213] 7238,
  any [7236, 7234, 7232, 7230] 7203, any [7236, 7234, 7238] 7228,
  -- the execute stage
  not Execute.isLd 7312, any [7312, 7210] 7313,
  all [7214, Execute.legal, 7204, 7221, 7219, 7313] 7222,
  all [7222, 7312] 7242, all [7222, Execute.isLd] 7244,
  all [7214, 7206, 7223] 7240, any [7222, 7240] 7215, any [7234, 7244] 7211,
  -- the decode stage
  xor 1 [.net 7321] [.net 7322] stale, not stale 7314,
  all [7207, 7314, 7201, 7224, 7216] 7246, all [7207, stale] 7250, any [7246, 7250] 7252,
  all [7208] 7248]

/-- The word that the execute stage computes, for the instruction that is decoded now.  The rest of
the circuit takes the parts of this choice. -/
def filling : List Cell := open Gate in [
  mux 32 (bus 32 Execute.bitwise) (bus 32 Execute.far) (Execute.m + 296) 7400,
  ⟨"filling", .mux 32 (bus 32 7400) (bus 32 Execute.result) [.net (Execute.d + 272)]
    ([.net 7440] ++ bus 31 (Decode.filling + 1))⟩,
  mux 1 [.net 7440] [.net Execute.isLess] (Execute.d + 271) Decode.filling]

/-- What `store` and `load` send to the data memory.  The data are always those of `store`: a
load has none. -/
def sends : List Cell := open Gate in [
  mux 30 (bus 30 (Execute.result + 2)) (bus 30 (top + 1)) 7234 7602, mux 4 (bus 4 Commit.loadLane) (bus 4 Commit.lane) 7234 7640]
def sendBits : List Bit := constBits 2 0 ++ (bus 30 7602 ++ (bus 32 Commit.data ++ (bus 4 7640 ++ [.net 7234])))

/-- What `device` sends. -/
def askBits : List Bit := constBits 2 0 ++ (bus 30 (top + 1) ++ (bus 32 Commit.data ++ (bus 4 Commit.lane ++ [.net isSt])))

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
  cells := controlGates ++ filling ++ sends ++ Decode.cells ++ Execute.cells ++ Commit.cells
  inits := []
  netnames := []

/-! ## The parts -/

def uX : Instance := ⟨"x", Board.rtl, 20000, [("clk", [.net 2]), ("wr_valid", [.net 7203]),
  ("wr_ready", [.net 7202]), ("wr_data", bus 32 Decode.writing), ("first_ready", [.net 7228]),
  ("first_data", bus 32 kept), ("fill_valid", [.net 7222]), ("fill_ready", [.net 7221]),
  ("fill_late", [.net Execute.late]), ("fill_sum", [.net (Execute.d + 272)]),
  ("fill_shift", [.net (Execute.m + 296)]), ("fill_less", [.net (Execute.d + 271)]),
  ("fill_x", bus 32 Execute.result), ("fill_y", bus 32 Execute.far), ("fill_z", bus 32 Execute.bitwise),
  ("fill_test", [.net Execute.isLess]), ("skip_valid", [.net 7240]), ("skip_ready", [.net 7223]),
  ("rd_valid", [.net 7201]), ("rd_ready", [.net 7246]), ("rd_use2", [.net (insn + 5)]),
  ("rd_addr1", bus 5 (insn + 15)), ("rd_addr2", bus 5 (insn + 20)), ("rd_dst", bus 5 (insn + 7)),
  ("rd_no_dst", [.net Decode.noDst]), ("rd_word1", bus 32 v1), ("rd_filled1", [.net Decode.filled₁]),
  ("rd_written1", [.net Decode.written₁]), ("rd_word2", bus 32 v2), ("rd_filled2", [.net Decode.filled₂]),
  ("rd_written2", [.net Decode.written₂])]⟩

def uIb : Instance := ⟨"ib", Loader.rtl 34 34 34 (bus 34 100) false, 30000, [("clk", [.net 2]),
  ("send_valid", [.net 7248]), ("send_ready", [.net 7208]), ("send_data", bus 32 7560 ++ [.net 7323, .net 7324]),
  ("req_valid", [.net 3]), ("req_ready", [.net 4]), ("req_data", bus 32 700 ++ [.net 7325, .net 7326]),
  ("resp_valid", [.net 5]), ("resp_ready", [.net 6]), ("resp_data", bus 32 800),
  ("recv_valid", [.net 7207]), ("recv_ready", [.net 7252]),
  ("recv_data", bus 32 pc ++ ([.net 7321, .net Decode.tag] ++ bus 32 insn))]⟩

def uDb : Instance := ⟨"db", Loader.rtl 69 2 0 [.net 131, .net 168] true, 40000,
  [("clk", [.net 2]), ("send_valid", [.net 7211]), ("send_ready", [.net 7210]),
    ("send_data", sendBits), ("req_valid", [.net 7]), ("req_ready", [.net 8]),
    ("req_data", bus 69 900), ("resp_valid", [.net 9]), ("resp_ready", [.net 10]),
    ("resp_data", bus 32 2000), ("recv_valid", [.net 7209]), ("recv_ready", [.net 7232]),
    ("recv_data", bus 32 Commit.fromMemory)]⟩

def uMm : Instance := ⟨"mm", Client.rtl 69 1 32, 50000, [("clk", [.net 2]),
  ("send_valid", [.net 7238]), ("send_ready", [.net 7213]), ("send_ask", askBits),
  ("send_note", [.zero]), ("req_valid", [.net 11]), ("req_ready", [.net 12]),
  ("req_ask", bus 69 7000), ("resp_valid", [.net 13]), ("resp_ready", [.net 14]),
  ("resp_data", bus 32 7100), ("recv_valid", [.net 7212]), ("recv_ready", [.net 7230]),
  ("recv_note", [.net 7832]), ("recv_data", bus 32 Commit.fromDevice)]⟩

def uD : Instance := ⟨"d", Stage.rtl 284, 52000, [("clk", [.net 2]), ("enq_valid", [.net 7246]),
  ("enq_ready", [.net 7216]), ("enq_data", Decode.bits), ("deq_valid", [.net 7214]),
  ("run", [.net 7222]), ("drop", [.net 7240]), ("deq_data", bus 284 Execute.d)]⟩

def uE : Instance := ⟨"e", Todos.rtl, 54000, [("clk", [.net 2]), ("enq_valid", [.net 7222]),
  ("enq_ready", [.net 7219]), ("enq_data", Execute.bits), ("deq_valid", [.net 7217]),
  ("deq_ready", [.net 7203]), ("first_ready", [.net 7238]), ("deq_data", topBits)]⟩

/-- The last one: its nets have the largest numbers. -/
def uP : Instance := ⟨"p", PcUnit.rtl, 60000, [("clk", [.net 2]), ("come_valid", [.net 7246]),
  ("come_ready", [.net 7224]), ("come_pc", bus 32 pc), ("run_valid", [.net 7222]),
  ("run_ready", [.net 7204]), ("jump", [.net Execute.taken]), ("indirect", [.net (Execute.d + 262)]),
  ("target", bus 32 (Execute.d + 224)), ("ptr", Execute.pointer), ("next4", bus 32 (Execute.d + 192)),
  ("skip_valid", [.net 7240]), ("skip_ready", [.net 7206]), ("lose_valid", [.net 7250]),
  ("insn", bus 32 insn), ("guess_ready", [.net 7248]), ("guess", bus 32 7560),
  ("epoch", [.net 7322]), ("tags", [.net 7323, .net 7324]), ("run_hit", [.net (Execute.d + 283)])]⟩

set_option maxRecDepth 100000 in
def rtl : YosysModule := yosys_eval% assemble glue [uX, uP, uIb, uDb, uMm, uD, uE]

end Graphiti.AtomicActions.Rv32.Pipeline
