/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Datapath
import Graphiti.Projects.AtomicActions.Examples.Rv32.RegisterFile
import Graphiti.Projects.AtomicActions.Examples.Rv32.Rules

/-!
# The netlist of the RV32I processor

`glue` has the ports, the control computed from the rules, the datapath, and three
multiplexers for what two rules write.  `rtl` adds the four parts.
-/

namespace Graphiti.AtomicActions.Rv32

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering

namespace Core

open Datapath

/-- The request to the data memory, and what to do with the answer. -/
def askBits : List Bit := reqAddr ++ bus 32 reqData ++ bus 4 reqSel ++ [.net isStore]

def noteBits : List Bit := bus 32 pc4 ++ bus 5 rd ++ bus 3 (insn + 12) ++ bus 2 addr

/-- The port `dbus_req` shows the bits `bus 69 900`. -/
def glue : YosysModule where
  name := "rv32i"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"ibus_req_valid", .output, [.net 3]⟩,
    ⟨"ibus_req_ready", .input, [.net 4]⟩, ⟨"ibus_req_addr", .output, bus 32 700⟩,
    ⟨"ibus_resp_valid", .input, [.net 5]⟩, ⟨"ibus_resp_ready", .output, [.net 6]⟩,
    ⟨"ibus_resp_data", .input, bus 32 800⟩, ⟨"dbus_req_valid", .output, [.net 7]⟩,
    ⟨"dbus_req_ready", .input, [.net 8]⟩, ⟨"dbus_req_addr", .output, bus 32 900⟩,
    ⟨"dbus_req_data", .output, bus 32 932⟩, ⟨"dbus_req_sel", .output, bus 4 964⟩,
    ⟨"dbus_req_we", .output, [.net 968]⟩, ⟨"dbus_resp_valid", .input, [.net 9]⟩,
    ⟨"dbus_resp_ready", .output, [.net 10]⟩, ⟨"dbus_resp_data", .input, bus 32 2000⟩]
  cells := control.gates ++ Datapath.cells ++ [
    -- `finish` and `exec` both write a register and the next program counter
    ⟨"wr_addr", .mux 5 (bus 5 rd) (bus 5 (todo + 32)) [.net 2126] (bus 5 2130)⟩,
    ⟨"wr_data", .mux 32 (bus 32 value) (bus 32 loaded) [.net 2126] (bus 32 2300)⟩,
    ⟨"next_pc", .mux 32 (bus 32 Datapath.next) (bus 32 todo) [.net 2126] (bus 32 2400)⟩]
  inits := []
  netnames := []

def counter : Instance := ⟨"p", Queue.rtl 32 (some 0#32), 10000, [("clk", [.net 2]),
  ("enq_valid", [.net 2101]), ("enq_ready", [.net 2102]), ("enq_data", bus 32 2400),
  ("deq_valid", [.net 2103]), ("deq_ready", [.net 2120]), ("deq_data", bus 32 2200)]⟩

def registers : Instance := ⟨"x", RegisterFile.rtl, 11000, [("clk", [.net 2]),
  ("rd_en", [.net 2109]), ("rd_addr1", bus 5 (insn + 15)), ("rd_addr2", bus 5 (insn + 20)),
  ("rd_data1", bus 32 v1), ("rd_data2", bus 32 v2), ("wr_en", [.net 2110]),
  ("wr_addr", bus 5 2130), ("wr_data", bus 32 2300)]⟩

def ibus : Instance := ⟨"ib", Client.rtl 32 32 32, 12000, [("clk", [.net 2]),
  ("send_valid", [.net 2120]), ("send_ready", [.net 2104]), ("send_ask", bus 32 2200),
  ("send_note", bus 32 2200), ("req_valid", [.net 3]), ("req_ready", [.net 4]),
  ("req_ask", bus 32 700), ("resp_valid", [.net 5]), ("resp_ready", [.net 6]),
  ("resp_data", bus 32 800), ("recv_valid", [.net 2105]), ("recv_ready", [.net 2106]),
  ("recv_note", bus 32 pc), ("recv_data", bus 32 insn)]⟩

def dbus : Instance := ⟨"db", Client.rtl 69 42 32, 13000, [("clk", [.net 2]),
  ("send_valid", [.net 2124]), ("send_ready", [.net 2107]), ("send_ask", askBits),
  ("send_note", noteBits), ("req_valid", [.net 7]), ("req_ready", [.net 8]),
  ("req_ask", bus 69 900), ("resp_valid", [.net 9]), ("resp_ready", [.net 10]),
  ("resp_data", bus 32 2000), ("recv_valid", [.net 2108]), ("recv_ready", [.net 2126]),
  ("recv_note", bus 42 todo), ("recv_data", bus 32 answer)]⟩

set_option maxRecDepth 100000 in
def rtl : YosysModule := yosys_eval% assemble glue [counter, registers, ibus, dbus]

end Core

end Graphiti.AtomicActions.Rv32
