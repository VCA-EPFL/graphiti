/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.JsonImport
import Graphiti.Projects.RTLIL.JsonExport
import Graphiti.Projects.RTLIL.JsonSemantics

/-!
# End-to-End Examples on Imported Yosys RTLIL JSON (Including `$mem_v2`)

Demonstrates importing real Yosys `write_json` netlists via `yosys_module%` and
using the helpers in `JsonSemantics.lean`:
1. **Circuit property verification:** 4-bit synchronous `$sdffe` counter with
   `netnames.*.attributes.init`.
2. **Optimization equivalence checking:** proving `before.toStreamModule ≃_sync after.toStreamModule`
   on two Yosys JSON netlists with different internal net IDs (`mux(S, A+C, B+C)` vs `mux(S, A, B)+C`).
3. **Memories (`$mem_v2`):** read-after-write & non-interference on an async-read 16×8 RAM,
   and same-cycle write-first forwarding on a transparent sync-read 16×8 RAM.
-/

namespace Graphiti.RTLIL.JsonExamples

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json

/-! ## Example 1: Real Yosys JSON 4-Bit Counter (`$add` + `$sdffe` + `init`) -/

/-- Exact Yosys `write_json` format for a 4-bit counter with `en`, `srst`, and `q = 4'd0`. -/
def yosys_counter : YosysModule := yosys_module% "counter" "{
  \"creator\": \"Yosys 0.45\",
  \"modules\": {
    \"counter\": {
      \"ports\": {
        \"clk\":  { \"direction\": \"input\",  \"bits\": [ 2 ] },
        \"en\":   { \"direction\": \"input\",  \"bits\": [ 3 ] },
        \"srst\": { \"direction\": \"input\",  \"bits\": [ 4 ] },
        \"q\":    { \"direction\": \"output\", \"bits\": [ 5, 6, 7, 8 ] }
      },
      \"cells\": {
        \"$add$counter.v:10$1\": {
          \"type\": \"$add\",
          \"parameters\": {
            \"A_SIGNED\": \"00000000000000000000000000000000\",
            \"A_WIDTH\":  \"00000000000000000000000000000100\",
            \"B_SIGNED\": \"00000000000000000000000000000000\",
            \"B_WIDTH\":  \"00000000000000000000000000000100\",
            \"Y_WIDTH\":  \"00000000000000000000000000000100\"
          },
          \"connections\": {
            \"A\": [ 5, 6, 7, 8 ],
            \"B\": [ \"1\", \"0\", \"0\", \"0\" ],
            \"Y\": [ 9, 10, 11, 12 ]
          }
        },
        \"$sdffe$counter.v:8$2\": {
          \"type\": \"$sdffe\",
          \"parameters\": {
            \"CLK_POLARITY\":  \"1\",
            \"EN_POLARITY\":   \"1\",
            \"SRST_POLARITY\": \"1\",
            \"SRST_VALUE\":    \"0000\",
            \"WIDTH\":         \"00000000000000000000000000000100\"
          },
          \"connections\": {
            \"CLK\":  [ 2 ],
            \"D\":    [ 9, 10, 11, 12 ],
            \"EN\":   [ 3 ],
            \"SRST\": [ 4 ],
            \"Q\":    [ 5, 6, 7, 8 ]
          }
        }
      },
      \"netnames\": {
        \"q\": {
          \"bits\": [ 5, 6, 7, 8 ],
          \"attributes\": { \"init\": \"0000\" }
        }
      }
    }
  }
}"

theorem yosys_counter_recurrence (env : NetEnv) (hv : yosys_counter.valid env) :
    let q    := yosys_counter.portSig env "q" 4
    let en   := yosys_counter.portSig env "en" 1
    let srst := yosys_counter.portSig env "srst" 1
    q 0 = 0#4 ∧
    ∀ t, q (t + 1) =
      if srst t == 1#1 then 0#4
      else if en t == 1#1 then q t + 1#4
      else q t := by
  have hq0 : yosys_counter.portSig env "q" 4 0 = 0#4 :=
    evalBitsW_zero_of_inits (yosys_counter.portBits "q") (0#4) hv
  have hAdd := hv.cell "$add$counter.v:10$1"
  have hReg := hv.cell "$sdffe$counter.v:8$2"
  yosys_simp [yosys_counter] at hAdd hReg
  refine ⟨hq0, fun t => ?_⟩
  yosys_simp [yosys_counter]
  simpa [hAdd t] using hReg t

theorem yosys_counter_free_running (env : NetEnv) (hv : yosys_counter.valid env)
    (hen  : ∀ t, yosys_counter.portSig env "en" 1 t = 1#1)
    (hrst : ∀ t, yosys_counter.portSig env "srst" 1 t = 0#1) :
    ∀ t, yosys_counter.portSig env "q" 4 t = BitVec.ofNat 4 t := by
  obtain ⟨hq0, hrec⟩ := yosys_counter_recurrence env hv
  intro t
  induction t with
  | zero => simpa using hq0
  | succ t ih => simp [hrec t, hen t, hrst t, ih, BitVec.ofNat_add]

/-! ## Example 2: Formal Equivalence of Two Imported Yosys JSON Netlists (`share`) -/

/-- Unoptimized Yosys JSON: `y = s ? (b + c) : (a + c)` (2 adders + 1 mux). -/
def yosys_mux_add_before : YosysModule := yosys_module% "mux_add" "{
  \"modules\": {
    \"mux_add\": {
      \"ports\": {
        \"a\": { \"direction\": \"input\",  \"bits\": [ 2, 3, 4, 5 ] },
        \"b\": { \"direction\": \"input\",  \"bits\": [ 6, 7, 8, 9 ] },
        \"c\": { \"direction\": \"input\",  \"bits\": [ 10, 11, 12, 13 ] },
        \"s\": { \"direction\": \"input\",  \"bits\": [ 14 ] },
        \"y\": { \"direction\": \"output\", \"bits\": [ 15, 16, 17, 18 ] }
      },
      \"cells\": {
        \"$add$1\": {
          \"type\": \"$add\",
          \"parameters\": { \"A_SIGNED\": 0, \"B_SIGNED\": 0, \"A_WIDTH\": 4, \"B_WIDTH\": 4, \"Y_WIDTH\": 4 },
          \"connections\": { \"A\": [ 2, 3, 4, 5 ], \"B\": [ 10, 11, 12, 13 ], \"Y\": [ 20, 21, 22, 23 ] }
        },
        \"$add$2\": {
          \"type\": \"$add\",
          \"parameters\": { \"A_SIGNED\": 0, \"B_SIGNED\": 0, \"A_WIDTH\": 4, \"B_WIDTH\": 4, \"Y_WIDTH\": 4 },
          \"connections\": { \"A\": [ 6, 7, 8, 9 ], \"B\": [ 10, 11, 12, 13 ], \"Y\": [ 24, 25, 26, 27 ] }
        },
        \"$mux$3\": {
          \"type\": \"$mux\",
          \"parameters\": { \"WIDTH\": 4 },
          \"connections\": { \"A\": [ 20, 21, 22, 23 ], \"B\": [ 24, 25, 26, 27 ], \"S\": [ 14 ], \"Y\": [ 15, 16, 17, 18 ] }
        }
      }
    }
  }
}"

/-- Optimized Yosys JSON (after `share`): `y = (s ? b : a) + c` (1 mux + 1 adder, fresh net 30..33). -/
def yosys_mux_add_after : YosysModule := yosys_module% "mux_add" "{
  \"modules\": {
    \"mux_add\": {
      \"ports\": {
        \"a\": { \"direction\": \"input\",  \"bits\": [ 2, 3, 4, 5 ] },
        \"b\": { \"direction\": \"input\",  \"bits\": [ 6, 7, 8, 9 ] },
        \"c\": { \"direction\": \"input\",  \"bits\": [ 10, 11, 12, 13 ] },
        \"s\": { \"direction\": \"input\",  \"bits\": [ 14 ] },
        \"y\": { \"direction\": \"output\", \"bits\": [ 15, 16, 17, 18 ] }
      },
      \"cells\": {
        \"$mux$1\": {
          \"type\": \"$mux\",
          \"parameters\": { \"WIDTH\": 4 },
          \"connections\": { \"A\": [ 2, 3, 4, 5 ], \"B\": [ 6, 7, 8, 9 ], \"S\": [ 14 ], \"Y\": [ 30, 31, 32, 33 ] }
        },
        \"$add$2\": {
          \"type\": \"$add\",
          \"parameters\": { \"A_SIGNED\": 0, \"B_SIGNED\": 0, \"A_WIDTH\": 4, \"B_WIDTH\": 4, \"Y_WIDTH\": 4 },
          \"connections\": { \"A\": [ 30, 31, 32, 33 ], \"B\": [ 10, 11, 12, 13 ], \"Y\": [ 15, 16, 17, 18 ] }
        }
      }
    }
  }
}"

/-- End-to-end equivalence proof between two real Yosys JSON netlists lifted into Graphiti
    Layer-1 `Module`s, using `toStreamModule_syncRefines` and `NetEnv.writeBits`. -/
theorem yosys_share_equiv :
    yosys_mux_add_before.toStreamModule ≃_sync yosys_mux_add_after.toStreamModule := by
  have hcomm : ∀ (a b c : BitVec 4) (sel : BitVec 1),
      evalMux (a + c) (b + c) sel = evalMux a b sel + c := by
    intro a b c sel; simp [evalMux]; split <;> rfl
  constructor
  · apply toStreamModule_syncRefines (hIface := by rfl)
    intro env₁ hv₁
    have hA1 := hv₁.cell "$add$1"
    have hA2 := hv₁.cell "$add$2"
    have hM  := hv₁.cell "$mux$3"
    yosys_simp [yosys_mux_add_before] at hA1 hA2 hM
    let midBits : List Bit := [.net 30, .net 31, .net 32, .net 33]
    let midSig : BVSignal 4 := fun t =>
      evalMux (evalBitsW env₁ t 4 [.net 2, .net 3, .net 4, .net 5])
              (evalBitsW env₁ t 4 [.net 6, .net 7, .net 8, .net 9])
              (evalBitsW env₁ t 1 [.net 14])
    refine ⟨env₁.writeBits midBits midSig, ?_, ?_, ?_⟩
    · refine ⟨by simp [yosys_mux_add_after], ?_⟩
      yosys_simp [yosys_mux_add_after]
      refine ⟨fun t => by simp_writeBits; rw [hM t, hA1 t, hA2 t, hcomm],
              fun t => by simp_writeBits⟩
    · yosys_simp [yosys_mux_add_before, yosys_mux_add_after]
      repeat' (first | constructor | (intro t; simp_writeBits))
    · yosys_simp [yosys_mux_add_before, yosys_mux_add_after]
      intro t; simp_writeBits
  · apply toStreamModule_syncRefines (hIface := by rfl)
    intro env₁ hv₁
    have hM := hv₁.cell "$mux$1"
    have hA := hv₁.cell "$add$2"
    yosys_simp [yosys_mux_add_after] at hM hA
    let b1 : List Bit := [.net 20, .net 21, .net 22, .net 23]
    let b2 : List Bit := [.net 24, .net 25, .net 26, .net 27]
    let s1 : BVSignal 4 := fun t =>
      evalBitsW env₁ t 4 [.net 2, .net 3, .net 4, .net 5] +
      evalBitsW env₁ t 4 [.net 10, .net 11, .net 12, .net 13]
    let s2 : BVSignal 4 := fun t =>
      evalBitsW env₁ t 4 [.net 6, .net 7, .net 8, .net 9] +
      evalBitsW env₁ t 4 [.net 10, .net 11, .net 12, .net 13]
    let env₂ := (env₁.writeBits b1 s1).writeBits b2 s2
    refine ⟨env₂, ?_, ?_, ?_⟩
    · refine ⟨by simp [yosys_mux_add_before], ?_⟩
      yosys_simp [yosys_mux_add_before]
      refine ⟨fun t => by simp_writeBits,
              fun t => by simp_writeBits,
              fun t => by simp_writeBits; rw [hA t, hM t, hcomm]⟩
    · yosys_simp [yosys_mux_add_before, yosys_mux_add_after]
      repeat' (first | constructor | (intro t; simp_writeBits))
    · yosys_simp [yosys_mux_add_before, yosys_mux_add_after]
      intro t; simp_writeBits

/-! ## Example 3: Real Yosys JSON Memories (`$mem_v2`) -/

/-- 16×8 RAM with 1 sync write port and 1 async read port (`RD_CLK_ENABLE = "0"`). -/
def yosys_ram_async : YosysModule := yosys_module% "ram_async" "{
  \"modules\": {
    \"ram_async\": {
      \"ports\": {
        \"clk\":     { \"direction\": \"input\",  \"bits\": [ 2 ] },
        \"wr_addr\": { \"direction\": \"input\",  \"bits\": [ 3, 4, 5, 6 ] },
        \"wr_data\": { \"direction\": \"input\",  \"bits\": [ 7, 8, 9, 10, 11, 12, 13, 14 ] },
        \"wr_en\":   { \"direction\": \"input\",  \"bits\": [ 15, 16, 17, 18, 19, 20, 21, 22 ] },
        \"rd_addr\": { \"direction\": \"input\",  \"bits\": [ 23, 24, 25, 26 ] },
        \"rd_data\": { \"direction\": \"output\", \"bits\": [ 27, 28, 29, 30, 31, 32, 33, 34 ] }
      },
      \"cells\": {
        \"$mem$1\": {
          \"type\": \"$mem_v2\",
          \"parameters\": {
            \"ABITS\":         4,
            \"WIDTH\":         8,
            \"SIZE\":          16,
            \"OFFSET\":        0,
            \"RD_PORTS\":      1,
            \"WR_PORTS\":      1,
            \"RD_CLK_ENABLE\": \"0\",
            \"WR_CLK_ENABLE\": \"1\"
          },
          \"connections\": {
            \"WR_CLK\":  [ 2 ],
            \"WR_ADDR\": [ 3, 4, 5, 6 ],
            \"WR_DATA\": [ 7, 8, 9, 10, 11, 12, 13, 14 ],
            \"WR_EN\":   [ 15, 16, 17, 18, 19, 20, 21, 22 ],
            \"RD_CLK\":  [ \"x\" ],
            \"RD_EN\":   [ \"1\" ],
            \"RD_SRST\": [ \"0\" ],
            \"RD_ADDR\": [ 23, 24, 25, 26 ],
            \"RD_DATA\": [ 27, 28, 29, 30, 31, 32, 33, 34 ]
          }
        }
      }
    }
  }
}"

/-- Read-after-write on imported Yosys `$mem_v2` (async read): a full-word write to `addr` at
    cycle `t` is immediately readable at cycle `t + 1`. -/
theorem yosys_ram_async_read_after_write (env : NetEnv) (hv : yosys_ram_async.valid env) (t : Nat)
    (hFullMask : yosys_ram_async.portSig env "wr_en" 8 t = BitVec.allOnes 8)
    (hSameAddr : yosys_ram_async.portSig env "rd_addr" 4 (t + 1) =
                 yosys_ram_async.portSig env "wr_addr" 4 t) :
    yosys_ram_async.portSig env "rd_data" 8 (t + 1) =
    yosys_ram_async.portSig env "wr_data" 8 t := by
  have hMem := hv.cell "$mem$1"
  yosys_simp [yosys_ram_async] at hMem hFullMask hSameAddr ⊢
  obtain ⟨mem, hWr, hRd⟩ := hMem
  have hLt : (evalBitsW env t 4 [.net 3, .net 4, .net 5, .net 6]).toNat < 16 :=
    (evalBitsW env t 4 [.net 3, .net 4, .net 5, .net 6]).isLt
  simp [-BitVec.reduceAllOnes, hRd (t + 1), hWr t, hSameAddr, hFullMask, hLt]

/-- Non-interference on imported Yosys `$mem_v2`: writing to a different address at cycle `t`
    preserves the word read at cycle `t + 1`. -/
theorem yosys_ram_async_read_other (env : NetEnv) (hv : yosys_ram_async.valid env) (t : Nat)
    (hKeepAddr : yosys_ram_async.portSig env "rd_addr" 4 (t + 1) =
                 yosys_ram_async.portSig env "rd_addr" 4 t)
    (hDiffAddr : yosys_ram_async.portSig env "rd_addr" 4 t ≠
                 yosys_ram_async.portSig env "wr_addr" 4 t) :
    yosys_ram_async.portSig env "rd_data" 8 (t + 1) =
    yosys_ram_async.portSig env "rd_data" 8 t := by
  have hMem := hv.cell "$mem$1"
  yosys_simp [yosys_ram_async] at hMem hKeepAddr hDiffAddr ⊢
  obtain ⟨mem, hWr, hRd⟩ := hMem
  have hNeNat : (evalBitsW env t 4 [.net 23, .net 24, .net 25, .net 26]).toNat ≠
                (evalBitsW env t 4 [.net 3, .net 4, .net 5, .net 6]).toNat := by
    intro h; apply hDiffAddr; apply BitVec.eq_of_toNat_eq; assumption
  simp [hRd (t + 1), hRd t, hWr t, hKeepAddr, hNeNat]

/-- 16×8 RAM with 1 sync write port and 1 transparent sync read port
    (`RD_CLK_ENABLE = "1"`, `RD_TRANSPARENCY_MASK = "1"`). -/
def yosys_ram_sync_transp : YosysModule := yosys_module% "ram_sync" "{
  \"modules\": {
    \"ram_sync\": {
      \"ports\": {
        \"clk\":     { \"direction\": \"input\",  \"bits\": [ 2 ] },
        \"wr_addr\": { \"direction\": \"input\",  \"bits\": [ 3, 4, 5, 6 ] },
        \"wr_data\": { \"direction\": \"input\",  \"bits\": [ 7, 8, 9, 10, 11, 12, 13, 14 ] },
        \"wr_en\":   { \"direction\": \"input\",  \"bits\": [ 15, 16, 17, 18, 19, 20, 21, 22 ] },
        \"rd_addr\": { \"direction\": \"input\",  \"bits\": [ 23, 24, 25, 26 ] },
        \"rd_en\":   { \"direction\": \"input\",  \"bits\": [ 35 ] },
        \"rd_data\": { \"direction\": \"output\", \"bits\": [ 27, 28, 29, 30, 31, 32, 33, 34 ] }
      },
      \"cells\": {
        \"$mem$1\": {
          \"type\": \"$mem_v2\",
          \"parameters\": {
            \"ABITS\":                4,
            \"WIDTH\":                8,
            \"SIZE\":                 16,
            \"OFFSET\":               0,
            \"RD_PORTS\":             1,
            \"WR_PORTS\":             1,
            \"RD_CLK_ENABLE\":        \"1\",
            \"WR_CLK_ENABLE\":        \"1\",
            \"RD_TRANSPARENCY_MASK\": \"1\",
            \"RD_CE_OVER_SRST\":      \"0\",
            \"RD_SRST_VALUE\":        \"00000000\"
          },
          \"connections\": {
            \"WR_CLK\":  [ 2 ],
            \"WR_ADDR\": [ 3, 4, 5, 6 ],
            \"WR_DATA\": [ 7, 8, 9, 10, 11, 12, 13, 14 ],
            \"WR_EN\":   [ 15, 16, 17, 18, 19, 20, 21, 22 ],
            \"RD_CLK\":  [ 2 ],
            \"RD_EN\":   [ 35 ],
            \"RD_SRST\": [ \"0\" ],
            \"RD_ADDR\": [ 23, 24, 25, 26 ],
            \"RD_DATA\": [ 27, 28, 29, 30, 31, 32, 33, 34 ]
          }
        }
      }
    }
  }
}"

/-- Write-first transparency on imported Yosys `$mem_v2` (sync read): writing and reading
    the same address on cycle `t` forwards `wr_data t` directly to `rd_data (t + 1)`. -/
theorem yosys_ram_sync_transparent_forward (env : NetEnv) (hv : yosys_ram_sync_transp.valid env)
    (t : Nat)
    (hFullMask : yosys_ram_sync_transp.portSig env "wr_en" 8 t = BitVec.allOnes 8)
    (hRdEn     : yosys_ram_sync_transp.portSig env "rd_en" 1 t = 1#1)
    (hSameAddr : yosys_ram_sync_transp.portSig env "rd_addr" 4 t =
                 yosys_ram_sync_transp.portSig env "wr_addr" 4 t) :
    yosys_ram_sync_transp.portSig env "rd_data" 8 (t + 1) =
    yosys_ram_sync_transp.portSig env "wr_data" 8 t := by
  have hMem := hv.cell "$mem$1"
  yosys_simp [yosys_ram_sync_transp] at hMem hFullMask hRdEn hSameAddr ⊢
  obtain ⟨mem, hWr, hRd⟩ := hMem
  have hLt : (evalBitsW env t 4 [.net 3, .net 4, .net 5, .net 6]).toNat < 16 :=
    (evalBitsW env t 4 [.net 3, .net 4, .net 5, .net 6]).isLt
  simp [-BitVec.reduceAllOnes, hRd t, hWr t, hSameAddr, hFullMask, hRdEn, hLt]

/-! ## Example 4: Exporting Back to Yosys JSON (Round-Trip Verification) -/

-- Exact round-trip checks: exporting each module to Yosys `read_json` format and
-- re-parsing recovers the identical `YosysModule` (ports, cells, clocks, `$mem_v2`, and `inits`).
#guard parseYosysModule yosys_counter.toJsonString "counter" == .ok yosys_counter
#guard parseYosysModule yosys_mux_add_before.toJsonString "mux_add" == .ok yosys_mux_add_before
#guard parseYosysModule yosys_mux_add_after.toJsonString "mux_add" == .ok yosys_mux_add_after
#guard parseYosysModule yosys_ram_async.toJsonString "ram_async" == .ok yosys_ram_async
#guard parseYosysModule yosys_ram_sync_transp.toJsonString "ram_sync" == .ok yosys_ram_sync_transp

-- `nextFreeBitId` allocates wire IDs strictly past all existing nets in a module.
#guard yosys_mux_add_before.nextFreeBitId == 28
#guard freshNetBits yosys_mux_add_before.nextFreeBitId 4 == [.net 28, .net 29, .net 30, .net 31]

/-- Example of programmatically constructing a module in Lean (using `freshNetBits`) and
    verifying it round-trips through Yosys `read_json` JSON. -/
def constructed_inc4 : YosysModule :=
  let clk := freshNetBits 2 1
  let d   := freshNetBits 3 4
  let inc := freshNetBits 7 4
  let q   := freshNetBits 11 4
  { name  := "inc4"
    ports := [
      { name := "clk", direction := .input,  bits := clk },
      { name := "d",   direction := .input,  bits := d },
      { name := "q",   direction := .output, bits := q }
    ]
    cells := [
      { name := "$add$1"
        spec := .binary .add false false 4 4 4 d [.one, .zero, .zero, .zero] inc },
      { name := "$dff$2"
        spec := .dff 4 true clk inc q }
    ]
    inits := q.filterMap fun | .net nid => some (nid, false) | _ => none }

#guard parseYosysModule constructed_inc4.toJsonString "inc4" == .ok constructed_inc4

end Graphiti.RTLIL.JsonExamples
