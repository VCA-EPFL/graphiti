/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickAlone
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickChip

/-! # What the kernel checks about `alone` and `quick` -/

namespace Graphiti.AtomicActions.Rv32.Dual

open Lowering Ecp5
open Graphiti.RTLIL.Json hiding Cell

/-- The ports for what is inside the memories. -/
def insides : List String := ["ibus_resp_data", "dbus_resp_data", "unused"]

theorem onePass : alone.onePass = true := by decide +kernel

theorem insides_ports : (insides.all fun s => alone.ports.any fun p => p.name == s && decide (alone.portBits s = p.bits)) = true := by decide +kernel

/-- Each register that is not in `alone` is one of `loaders`. -/
theorem gone_loaders : (quickNet.cells.all fun c => !isLoader c.spec || loaders.any fun d => decide (d = c.spec)) = true := by decide +kernel

/-- What the ports of `alone` are in `quick`. -/
structure Wiring (net : YosysModule) : Prop where
  same : ∀ s ∈ pads ++ ["ibus_resp_data", "dbus_resp_data"], alone.portBits s = net.portBits s
  answer : net.portBits "ibus_resp_data" = wiresOf irespD
  loaded : net.portBits "dbus_resp_data" = wiresOf drespD
  unused : alone.portBits "unused" = bus 4 (spare + 4)
  words : alone.portBits "words" = wiresOf word0 ++ wiresOf word1
  putLoad : alone.portBits "loaded" = wiresOf putLoad
  fetch : alone.portBits "rom_enable" = [.net spare]
  address : alone.portBits "rom_address" = (List.range 9).map fun k => (net.portBits "ibus_req_addr").getD (3 + k) .zero
  free : alone.portBits "rom_load" = wiresOf free
  take : alone.portBits "ram_enable" = [.net (spare + 2)]
  write : alone.portBits "ram_write" = [(net.portBits "dbus_req_we").getD 0 .zero]
  lanes : alone.portBits "ram_lanes" = net.portBits "dbus_req_sel"
  row : alone.portBits "ram_address" = (List.range 10).map fun k => (net.portBits "dbus_req_addr").getD (2 + k) .zero
  data : alone.portBits "ram_data" = net.portBits "dbus_req_data"
  moves : alone.portBits "ram_load" = wiresOf moves
  fetchShake : [net.portBits "clk", net.portBits "ibus_req_valid", net.portBits "ibus_req_ready", net.portBits "ibus_resp_valid", net.portBits "ibus_resp_ready"] =
    [[.net 2], wiresOf ireqV, wiresOf ireqR, wiresOf irespV, wiresOf irespR]
  loadShake : [net.portBits "dbus_req_valid", net.portBits "dbus_req_ready", net.portBits "dbus_resp_valid", net.portBits "dbus_resp_ready"] =
    [wiresOf dreqV, wiresOf dreqR, wiresOf drespV, wiresOf drespR]

theorem wiring : Wiring quick := by
  rw [← quickNet.same]
  constructor <;> decide +kernel

end Graphiti.AtomicActions.Rv32.Dual
