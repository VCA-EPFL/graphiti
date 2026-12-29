/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchAlone
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchChip

/-! # What the kernel checks about `Prefetch.alone` and `prefetch` -/

namespace Graphiti.AtomicActions.Rv32.Dual.Prefetch

open Lowering Ecp5
open Graphiti.RTLIL.Json hiding Cell

/-- The ports for what is inside the memories. -/
def insides : List String := ["ibus_resp_data", "dbus_resp_data"]

theorem onePass : alone.onePass = true := by decide +kernel

theorem insides_ports : (insides.all fun s => alone.ports.any fun p => p.name == s && decide (alone.portBits s = p.bits)) = true := by decide +kernel

/-- Each register that is not in `alone` is one of `loaders`. -/
theorem gone_loaders : (prefetchNet.cells.all fun c => !isLoader c.spec || loaders.any fun d => decide (d = c.spec)) = true := by decide +kernel

/-- What the ports of `alone` are in `prefetch`. -/
structure Wiring (net : YosysModule) : Prop where
  same : ∀ s ∈ pads ++ ["ibus_resp_data", "dbus_resp_data"], alone.portBits s = net.portBits s
  answer : net.portBits "ibus_resp_data" = wiresOf irespD
  loaded : net.portBits "dbus_resp_data" = wiresOf drespD
  words : alone.portBits "words" = wiresOf word0 ++ wiresOf word1
  putLoad : alone.portBits "loaded" = wiresOf putLoad
  fetch : alone.portBits "rom_enable" = [.net spare]
  address : alone.portBits "rom_address" = (List.range 11).map fun k => (net.portBits "ibus_req_addr").getD (3 + k) .zero
  free : alone.portBits "rom_load" = wiresOf free
  take : alone.portBits "ram_enable" = [.net (spare + 2)]
  writes : alone.portBits "ram_writes" = wiresOf puts
  off : alone.portBits "ram_off" = [(wiresOf dreqA).getD 31 .zero]
  row : alone.portBits "ram_address" = (List.range 12).map fun k => (net.portBits "dbus_req_addr").getD (2 + k) .zero
  data : alone.portBits "ram_data" = net.portBits "dbus_req_data"
  moves : alone.portBits "ram_load" = wiresOf moves
  request : [net.portBits "dbus_req_addr", net.portBits "dbus_req_sel", net.portBits "dbus_req_we"] = [wiresOf dreqA, wiresOf dreqS, wiresOf dreqW]
  fetchShake : [net.portBits "clk", net.portBits "ibus_req_valid", net.portBits "ibus_req_ready", net.portBits "ibus_resp_valid", net.portBits "ibus_resp_ready"] =
    [[.net 2], wiresOf ireqV, wiresOf ireqR, wiresOf irespV, wiresOf irespR]
  loadShake : [net.portBits "dbus_req_valid", net.portBits "dbus_req_ready", net.portBits "dbus_resp_valid", net.portBits "dbus_resp_ready"] =
    [wiresOf dreqV, wiresOf dreqR, wiresOf drespV, wiresOf drespR]

theorem wiring : Wiring prefetch := by
  rw [← prefetchNet.same]
  constructor <;> decide +kernel

end Graphiti.AtomicActions.Rv32.Dual.Prefetch
