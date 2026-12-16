/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.JsonImport
import Graphiti.Projects.RTLIL.JsonExport
import Graphiti.Projects.RTLIL.JsonSemantics
import Graphiti.Projects.RTLIL.RVBridge
import Graphiti.Projects.RTLIL.DownliftRV
import Graphiti.Projects.RTLIL.DownliftRVKPN
import Graphiti.Projects.RTLIL.KPNSemantics

/-!
# End-to-End Example: Pipelined Ready/Valid Pair-Adder Service

Exercises the complete Graphiti RTLIL flow across all layers:
1. **Ingested Yosys RTLIL JSON (`pipe_adder`)** with explicit `netnames`, single-clock check,
   channel validation, and causal reactivity (`pipe_adder_reactive`, killing vacuity).
2. **RTLIL interface properties** (`init_interface`, `full_throughput`, `out_valid_stable`,
   `two_cycle_latency`) proved over named internal nets (`netSig`) and transferred to
   `pipe_adder_opt` via `pipe_adder_opt_equiv`.
3. **Graphiti specifications (`adderBoundedSpec ⊑ adderServiceSpec`)**: tight 2-slot bounded
   service refining the unbounded nondeterministic pair-adder service.
4. **Layer-1 Ready/Valid Downlift (`downliftRV`) & 3-Wire Composition (`rvConnect`)**:
   - `toRVStreamModule pipe_adder pipeAdderRV ⊑_sync downliftRV adderBoundedSpec ⊑_sync downliftRV adderServiceSpec`
   - Automatic transfer to `pipe_adder_opt` via `syncRefines_toRVStreamModule` + `downliftRV_monotone`.
   - 3-wire `rvConnect` composition of `pipe_adder_opt` with a second downlifted Graphiti service
     `incServiceSpec` (`(a + b) + 1`), refining `downliftRV ((adderServiceSpec.product incServiceSpec).connect' ...)`.
   - Uplift (`rvToGraphiti`) retained alongside downlift for direct comparison.
5. **RTLIL Graph Optimization (`foldFeedbackMuxPass`)** with full soundness side conditions
   (unique cell names, `bitsDistinctNets`, `m.inits`/`m.netnames`/port disjointness, fresh cell
   names), verified `≃_sync` to `pipe_adder`, plus JSON round-trip export.
6. **Layer-2 Causal KPN Ready/Valid Downlift (`downliftRV_KPN`) & Bridge 1**:
   - Causal finite-register KPN module `pipe_adder_kpn` (zero prophecy!) refining
     `downliftRV_KPN adderBoundedSpec` and `downliftRV_KPN adderServiceSpec` in native Graphiti `⊑`.
   - Bridge 1 (`pipe_adder_kpn_trace_sound`): every finite KPN trace of `pipe_adder_kpn` is a
     `PrefixOf` Layer-1 `pipe_adder` (`pipe_adder_exec`, satisfying `pipe_adder.valid`) and matches
     a valid `downliftRV adderServiceSpec` run.

## Source Verilog (`pipe_adder.v`)

```verilog
module pipe_adder (
  input  wire       clk,
  input  wire       in_valid,
  output wire       in_ready,
  input  wire [7:0] in_a,
  input  wire [7:0] in_b,
  output wire       out_valid,
  input  wire       out_ready,
  output wire [7:0] out_y
);
  reg       s1_valid = 1'b0;
  reg [7:0] s1_a;
  reg [7:0] s1_b;
  reg       s2_valid = 1'b0;
  reg [7:0] s2_sum;

  wire s2_ready = ~s2_valid | out_ready;
  assign in_ready  = ~s1_valid | s2_ready;
  assign out_valid = s2_valid;
  assign out_y     = s2_sum;

  always @(posedge clk) begin
    if (in_ready) begin
      s1_valid <= in_valid;
      s1_a     <= in_valid ? in_a : s1_a;
      s1_b     <= in_valid ? in_b : s1_b;
    end
    if (s2_ready) begin
      s2_valid <= s1_valid;
      s2_sum   <= s1_valid ? (s1_a + s1_b) : s2_sum;
    end
  end
endmodule
```

Netlist represents a `$dffe`-mapped post-`proc` Yosys JSON netlist with explicit `netnames`
and un-folded data-path feedback muxes (ready for `opt_dff` / `foldFeedbackMuxPass`).
-/

open Batteries (AssocList)

namespace Graphiti.RTLIL.PipeAdderExample

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.RV
open Graphiti.RTLIL.DownliftRV
open Graphiti.RTLIL.KPN

/-! ## Part 1: Ingested Yosys RTLIL JSON (`pipe_adder`) -/

/-- Yosys `write_json` netlist for `pipe_adder.v` (`$dffe`-mapped post-`proc`: 13 cells,
    2 pipeline stages, ready/valid on both input and output, explicit internal `netnames`). -/
def pipe_adder : YosysModule := yosys_module% "pipe_adder" "{
  \"creator\": \"Yosys 0.45\",
  \"modules\": {
    \"pipe_adder\": {
      \"ports\": {
        \"clk\":       { \"direction\": \"input\",  \"bits\": [ 2 ] },
        \"in_valid\":  { \"direction\": \"input\",  \"bits\": [ 3 ] },
        \"in_ready\":  { \"direction\": \"output\", \"bits\": [ 4 ] },
        \"in_a\":      { \"direction\": \"input\",  \"bits\": [ 5, 6, 7, 8, 9, 10, 11, 12 ] },
        \"in_b\":      { \"direction\": \"input\",  \"bits\": [ 13, 14, 15, 16, 17, 18, 19, 20 ] },
        \"out_valid\": { \"direction\": \"output\", \"bits\": [ 21 ] },
        \"out_ready\": { \"direction\": \"input\",  \"bits\": [ 22 ] },
        \"out_y\":     { \"direction\": \"output\", \"bits\": [ 23, 24, 25, 26, 27, 28, 29, 30 ] }
      },
      \"cells\": {
        \"$not$s2_valid\": {
          \"type\": \"$not\",
          \"parameters\": { \"A_SIGNED\": 0, \"A_WIDTH\": 1, \"Y_WIDTH\": 1 },
          \"connections\": { \"A\": [ 21 ], \"Y\": [ 48 ] }
        },
        \"$or$s2_ready\": {
          \"type\": \"$or\",
          \"parameters\": { \"A_SIGNED\": 0, \"B_SIGNED\": 0, \"A_WIDTH\": 1, \"B_WIDTH\": 1, \"Y_WIDTH\": 1 },
          \"connections\": { \"A\": [ 48 ], \"B\": [ 22 ], \"Y\": [ 49 ] }
        },
        \"$not$s1_valid\": {
          \"type\": \"$not\",
          \"parameters\": { \"A_SIGNED\": 0, \"A_WIDTH\": 1, \"Y_WIDTH\": 1 },
          \"connections\": { \"A\": [ 31 ], \"Y\": [ 50 ] }
        },
        \"$or$in_ready\": {
          \"type\": \"$or\",
          \"parameters\": { \"A_SIGNED\": 0, \"B_SIGNED\": 0, \"A_WIDTH\": 1, \"B_WIDTH\": 1, \"Y_WIDTH\": 1 },
          \"connections\": { \"A\": [ 50 ], \"B\": [ 49 ], \"Y\": [ 4 ] }
        },
        \"$dffe$s1_valid\": {
          \"type\": \"$dffe\",
          \"parameters\": { \"CLK_POLARITY\": \"1\", \"EN_POLARITY\": \"1\", \"WIDTH\": 1 },
          \"connections\": { \"CLK\": [ 2 ], \"D\": [ 3 ], \"EN\": [ 4 ], \"Q\": [ 31 ] }
        },
        \"$mux$s1_a\": {
          \"type\": \"$mux\",
          \"parameters\": { \"WIDTH\": 8 },
          \"connections\": {
            \"A\": [ 32, 33, 34, 35, 36, 37, 38, 39 ],
            \"B\": [ 5, 6, 7, 8, 9, 10, 11, 12 ],
            \"S\": [ 3 ],
            \"Y\": [ 51, 52, 53, 54, 55, 56, 57, 58 ]
          }
        },
        \"$dffe$s1_a\": {
          \"type\": \"$dffe\",
          \"parameters\": { \"CLK_POLARITY\": \"1\", \"EN_POLARITY\": \"1\", \"WIDTH\": 8 },
          \"connections\": {
            \"CLK\": [ 2 ],
            \"D\":   [ 51, 52, 53, 54, 55, 56, 57, 58 ],
            \"EN\":  [ 4 ],
            \"Q\":   [ 32, 33, 34, 35, 36, 37, 38, 39 ]
          }
        },
        \"$mux$s1_b\": {
          \"type\": \"$mux\",
          \"parameters\": { \"WIDTH\": 8 },
          \"connections\": {
            \"A\": [ 40, 41, 42, 43, 44, 45, 46, 47 ],
            \"B\": [ 13, 14, 15, 16, 17, 18, 19, 20 ],
            \"S\": [ 3 ],
            \"Y\": [ 59, 60, 61, 62, 63, 64, 65, 66 ]
          }
        },
        \"$dffe$s1_b\": {
          \"type\": \"$dffe\",
          \"parameters\": { \"CLK_POLARITY\": \"1\", \"EN_POLARITY\": \"1\", \"WIDTH\": 8 },
          \"connections\": {
            \"CLK\": [ 2 ],
            \"D\":   [ 59, 60, 61, 62, 63, 64, 65, 66 ],
            \"EN\":  [ 4 ],
            \"Q\":   [ 40, 41, 42, 43, 44, 45, 46, 47 ]
          }
        },
        \"$add$sum\": {
          \"type\": \"$add\",
          \"parameters\": { \"A_SIGNED\": 0, \"B_SIGNED\": 0, \"A_WIDTH\": 8, \"B_WIDTH\": 8, \"Y_WIDTH\": 8 },
          \"connections\": {
            \"A\": [ 32, 33, 34, 35, 36, 37, 38, 39 ],
            \"B\": [ 40, 41, 42, 43, 44, 45, 46, 47 ],
            \"Y\": [ 67, 68, 69, 70, 71, 72, 73, 74 ]
          }
        },
        \"$dffe$s2_valid\": {
          \"type\": \"$dffe\",
          \"parameters\": { \"CLK_POLARITY\": \"1\", \"EN_POLARITY\": \"1\", \"WIDTH\": 1 },
          \"connections\": { \"CLK\": [ 2 ], \"D\": [ 31 ], \"EN\": [ 49 ], \"Q\": [ 21 ] }
        },
        \"$mux$s2_sum\": {
          \"type\": \"$mux\",
          \"parameters\": { \"WIDTH\": 8 },
          \"connections\": {
            \"A\": [ 23, 24, 25, 26, 27, 28, 29, 30 ],
            \"B\": [ 67, 68, 69, 70, 71, 72, 73, 74 ],
            \"S\": [ 31 ],
            \"Y\": [ 75, 76, 77, 78, 79, 80, 81, 82 ]
          }
        },
        \"$dffe$s2_sum\": {
          \"type\": \"$dffe\",
          \"parameters\": { \"CLK_POLARITY\": \"1\", \"EN_POLARITY\": \"1\", \"WIDTH\": 8 },
          \"connections\": {
            \"CLK\": [ 2 ],
            \"D\":   [ 75, 76, 77, 78, 79, 80, 81, 82 ],
            \"EN\":  [ 49 ],
            \"Q\":   [ 23, 24, 25, 26, 27, 28, 29, 30 ]
          }
        }
      },
      \"netnames\": {
        \"out_valid\": { \"bits\": [ 21 ], \"attributes\": { \"init\": \"0\" } },
        \"s1_valid\":  { \"bits\": [ 31 ], \"attributes\": { \"init\": \"0\" } },
        \"s1_a\":      { \"bits\": [ 32, 33, 34, 35, 36, 37, 38, 39 ] },
        \"s1_b\":      { \"bits\": [ 40, 41, 42, 43, 44, 45, 46, 47 ] },
        \"s2_ready\":  { \"bits\": [ 49 ] }
      }
    }
  }
}"

/-- Ready/valid channel binding for `pipe_adder` (maps 7 RTLIL ports onto `"in" : BitVec 8 × BitVec 8`
    and `"out" : BitVec 8`). -/
def pipeAdderRV : RVChannelSpec (BitVec 8 × BitVec 8) (BitVec 8) where
  inValidPort  := "in_valid"
  inReadyPort  := "in_ready"
  outValidPort := "out_valid"
  outReadyPort := "out_ready"
  readIn  := fun sig t => (sig "in_a" 8 t, sig "in_b" 8 t)
  readOut := fun sig t => sig "out_y" 8 t

-- Static well-formedness checks on the ingested Yosys JSON netlist.
#guard pipe_adder.isSingleClockDomain == true
#guard pipeAdderRV.validFor pipe_adder == true

/-! ## Part 2: RTLIL-Level Equations, Interface Properties, & Causal Reactivity -/

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  revert x; decide

private theorem bv1_and_eq_one (a b : BitVec 1) :
    ((a &&& b) == 1#1) = ((a == 1#1) && (b == 1#1)) := by
  revert a b; decide

@[simp] private theorem bv1_one_or (x : BitVec 1) : 1#1 ||| x = 1#1 := by revert x; decide
@[simp] private theorem bv1_or_one (x : BitVec 1) : x ||| 1#1 = 1#1 := by revert x; decide

/-- Named internal signals of `pipe_adder`, looked up by Yosys `netnames` (no hardcoded net IDs). -/
abbrev s1ValidSig (env : NetEnv) (t : Nat) : BitVec 1 := pipe_adder.netSig env "s1_valid" 1 t
abbrev s1ASig     (env : NetEnv) (t : Nat) : BitVec 8 := pipe_adder.netSig env "s1_a"     8 t
abbrev s1BSig     (env : NetEnv) (t : Nat) : BitVec 8 := pipe_adder.netSig env "s1_b"     8 t
abbrev s2ReadySig (env : NetEnv) (t : Nat) : BitVec 1 := pipe_adder.netSig env "s2_ready" 1 t

/-- Clean cycle-level equations extracted once from `pipe_adder.valid env`. -/
structure PipeEqs (env : NetEnv) : Prop where
  s1v0    : s1ValidSig env 0 = 0#1
  outv0   : pipe_adder.portSig env "out_valid" 1 0 = 0#1
  s2r_eq  : ∀ t, s2ReadySig env t = ~~~(pipe_adder.portSig env "out_valid" 1 t) |||
                                     pipe_adder.portSig env "out_ready" 1 t
  inr_eq  : ∀ t, pipe_adder.portSig env "in_ready" 1 t =
                   ~~~(s1ValidSig env t) ||| s2ReadySig env t
  s1v_nxt : ∀ t, s1ValidSig env (t + 1) =
                   if pipe_adder.portSig env "in_ready" 1 t == 1#1 then
                     pipe_adder.portSig env "in_valid" 1 t
                   else s1ValidSig env t
  s1a_nxt : ∀ t, s1ASig env (t + 1) =
                   if pipe_adder.portSig env "in_ready" 1 t == 1#1 then
                     if pipe_adder.portSig env "in_valid" 1 t == 1#1 then
                       pipe_adder.portSig env "in_a" 8 t
                     else s1ASig env t
                   else s1ASig env t
  s1b_nxt : ∀ t, s1BSig env (t + 1) =
                   if pipe_adder.portSig env "in_ready" 1 t == 1#1 then
                     if pipe_adder.portSig env "in_valid" 1 t == 1#1 then
                       pipe_adder.portSig env "in_b" 8 t
                     else s1BSig env t
                   else s1BSig env t
  s2v_nxt : ∀ t, pipe_adder.portSig env "out_valid" 1 (t + 1) =
                   if s2ReadySig env t == 1#1 then s1ValidSig env t
                   else pipe_adder.portSig env "out_valid" 1 t
  s2y_nxt : ∀ t, pipe_adder.portSig env "out_y" 8 (t + 1) =
                   if s2ReadySig env t == 1#1 then
                     if s1ValidSig env t == 1#1 then s1ASig env t + s1BSig env t
                     else pipe_adder.portSig env "out_y" 8 t
                   else pipe_adder.portSig env "out_y" 8 t

theorem pipe_adder_equations {env : NetEnv} (hv : pipe_adder.valid env) : PipeEqs env := by
  have hs1v0  : s1ValidSig env 0 = 0#1 :=
    evalBitsW_zero_of_inits (pipe_adder.netBits "s1_valid") 0#1 hv
  have houtv0 : pipe_adder.portSig env "out_valid" 1 0 = 0#1 :=
    evalBitsW_zero_of_inits (pipe_adder.portBits "out_valid") 0#1 hv
  have hNot2 := hv.cell "$not$s2_valid"
  have hOr2  := hv.cell "$or$s2_ready"
  have hNot1 := hv.cell "$not$s1_valid"
  have hOr1  := hv.cell "$or$in_ready"
  have hS1v  := hv.cell "$dffe$s1_valid"
  have hM1a  := hv.cell "$mux$s1_a"
  have hS1a  := hv.cell "$dffe$s1_a"
  have hM1b  := hv.cell "$mux$s1_b"
  have hS1b  := hv.cell "$dffe$s1_b"
  have hAdd  := hv.cell "$add$sum"
  have hS2v  := hv.cell "$dffe$s2_valid"
  have hM2y  := hv.cell "$mux$s2_sum"
  have hS2y  := hv.cell "$dffe$s2_sum"
  yosys_simp [pipe_adder] at hNot2 hOr2 hNot1 hOr1 hS1v hM1a hS1a hM1b hS1b hAdd hS2v hM2y hS2y
  refine ⟨hs1v0, houtv0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; yosys_simp [pipe_adder, s2ReadySig]; rw [hOr2 t, hNot2 t]
  · intro t; yosys_simp [pipe_adder, s1ValidSig, s2ReadySig]; rw [hOr1 t, hNot1 t]
  · intro t; yosys_simp [pipe_adder, s1ValidSig]; simpa using hS1v t
  · intro t; yosys_simp [pipe_adder, s1ASig]; simpa [evalMux, hM1a t] using hS1a t
  · intro t; yosys_simp [pipe_adder, s1BSig]; simpa [evalMux, hM1b t] using hS1b t
  · intro t; yosys_simp [pipe_adder, s1ValidSig, s2ReadySig]; simpa using hS2v t
  · intro t; yosys_simp [pipe_adder, s1ValidSig, s1ASig, s1BSig, s2ReadySig]
    simpa [evalMux, hM2y t, hAdd t] using hS2y t

/-- **Interface Property 1 (Reset / Initial State):**
    At cycle 0, the pipeline is silent (`out_valid = 0`) and ready to accept (`in_ready = 1`). -/
theorem pipe_adder_init_interface {env : NetEnv} (hv : pipe_adder.valid env) :
    pipe_adder.portSig env "out_valid" 1 0 = 0#1 ∧
    pipe_adder.portSig env "in_ready"  1 0 = 1#1 := by
  have eqs := pipe_adder_equations hv
  refine ⟨eqs.outv0, ?_⟩
  rw [eqs.inr_eq 0, eqs.s1v0]
  simp

/-- **Interface Property 2 (Zero-Bubble Full Throughput):**
    Whenever downstream asserts `out_ready`, the input side is immediately ready (`in_ready = 1`),
    allowing 1 request/cycle throughput with zero stalls. -/
theorem pipe_adder_full_throughput {env : NetEnv} (hv : pipe_adder.valid env) (t : Nat)
    (hOutR : pipe_adder.portSig env "out_ready" 1 t = 1#1) :
    pipe_adder.portSig env "in_ready" 1 t = 1#1 := by
  have eqs := pipe_adder_equations hv
  rw [eqs.inr_eq t, eqs.s2r_eq t, hOutR]
  rcases bv1_cases (s1ValidSig env t) with h1 | h1 <;>
  rcases bv1_cases (pipe_adder.portSig env "out_valid" 1 t) with h2 | h2 <;>
  simp [h1, h2]

/-- **Interface Property 3 (Ready/Valid Backpressure Stability):**
    Once `out_valid` is asserted while `out_ready = 0` (downstream stall), `out_valid` stays high
    and `out_y` holds its exact value on the next cycle. -/
theorem pipe_adder_out_valid_stable {env : NetEnv} (hv : pipe_adder.valid env) (t : Nat)
    (hVal : pipe_adder.portSig env "out_valid" 1 t = 1#1)
    (hStall : pipe_adder.portSig env "out_ready" 1 t = 0#1) :
    pipe_adder.portSig env "out_valid" 1 (t + 1) = 1#1 ∧
    pipe_adder.portSig env "out_y" 8 (t + 1) = pipe_adder.portSig env "out_y" 8 t := by
  have eqs := pipe_adder_equations hv
  have hs2r : s2ReadySig env t = 0#1 := by simp [eqs.s2r_eq t, hVal, hStall]
  refine ⟨?_, ?_⟩
  · simp [eqs.s2v_nxt t, hs2r, hVal]
  · simp [eqs.s2y_nxt t, hs2r]

/-- **Interface Property 4 (2-Cycle Pipeline Latency):**
    If the pipeline starts empty at cycle `t` (`s1_valid = 0, out_valid = 0`) and a request
    `(in_a t, in_b t)` arrives (`in_valid t = 1`), then exactly 2 cycles later `out_valid (t + 2) = 1`
    and `out_y (t + 2) = in_a t + in_b t`. -/
theorem pipe_adder_two_cycle_latency {env : NetEnv} (hv : pipe_adder.valid env) (t : Nat)
    (hEmpty1 : s1ValidSig env t = 0#1)
    (hEmpty2 : pipe_adder.portSig env "out_valid" 1 t = 0#1)
    (hReq    : pipe_adder.portSig env "in_valid" 1 t = 1#1) :
    pipe_adder.portSig env "out_valid" 1 (t + 2) = 1#1 ∧
    pipe_adder.portSig env "out_y" 8 (t + 2) =
      pipe_adder.portSig env "in_a" 8 t + pipe_adder.portSig env "in_b" 8 t := by
  have eqs := pipe_adder_equations hv
  have hs2r0 : s2ReadySig env t = 1#1 := by simp [eqs.s2r_eq t, hEmpty2]
  have hinr0 : pipe_adder.portSig env "in_ready" 1 t = 1#1 := by simp [eqs.inr_eq t, hEmpty1]
  have hs1v1 : s1ValidSig env (t + 1) = 1#1 := by simp [eqs.s1v_nxt t, hinr0, hReq]
  have hs1a1 : s1ASig env (t + 1) = pipe_adder.portSig env "in_a" 8 t := by
    simp [eqs.s1a_nxt t, hinr0, hReq]
  have hs1b1 : s1BSig env (t + 1) = pipe_adder.portSig env "in_b" 8 t := by
    simp [eqs.s1b_nxt t, hinr0, hReq]
  have hs2v1 : pipe_adder.portSig env "out_valid" 1 (t + 1) = 0#1 := by
    simp [eqs.s2v_nxt t, hs2r0, hEmpty1]
  have hs2r1 : s2ReadySig env (t + 1) = 1#1 := by simp [eqs.s2r_eq (t + 1), hs2v1]
  refine ⟨?_, ?_⟩
  · simp [eqs.s2v_nxt (t + 1), hs2r1, hs1v1]
  · simp [eqs.s2y_nxt (t + 1), hs2r1, hs1v1, hs1a1, hs1b1]

/-! ### Causal Hardware State Model & Non-Vacuous Reactivity -/

/-- Exact 5-register hardware state of `pipe_adder` (shared between causal reactivity,
    Layer-1 refinement, and Layer-2 KPN Bridge 1). -/
structure PipeRegs where
  s1v : BitVec 1
  s1a : BitVec 8
  s1b : BitVec 8
  s2v : BitVec 1
  s2y : BitVec 8
  deriving DecidableEq, Repr

def pipeRegsInit : PipeRegs := ⟨0#1, 0#8, 0#8, 0#1, 0#8⟩

def pipeS2Ready (r : PipeRegs) (outR : BitVec 1) : BitVec 1 :=
  ~~~r.s2v ||| outR

def pipeInReady (r : PipeRegs) (outR : BitVec 1) : BitVec 1 :=
  ~~~r.s1v ||| pipeS2Ready r outR

def pipeRegsStep (r : PipeRegs) (inV : BitVec 1) (inA inB : BitVec 8) (outR : BitVec 1) : PipeRegs :=
  let s2r := pipeS2Ready r outR
  let inr := pipeInReady r outR
  { s1v := if inr == 1#1 then inV else r.s1v
    s1a := if inr == 1#1 then evalMux r.s1a inA inV else r.s1a
    s1b := if inr == 1#1 then evalMux r.s1b inB inV else r.s1b
    s2v := if s2r == 1#1 then r.s1v else r.s2v
    s2y := if s2r == 1#1 then evalMux r.s2y (r.s1a + r.s1b) r.s1v else r.s2y }

/-- Causal cycle-by-cycle rollout of `pipe_adder`'s registers from arbitrary input signals. -/
def pipeRegsRollout (inV outR : BVSignal 1) (inA inB : BVSignal 8) : Nat → PipeRegs
  | 0     => pipeRegsInit
  | t + 1 => pipeRegsStep (pipeRegsRollout inV outR inA inB t) (inV t) (inA t) (inB t) (outR t)

/-- Constructive causal `NetEnv` witness driving all 81 nets of `pipe_adder` from any input
    signals `(clk, inV, inA, inB, outR)`. -/
def pipe_adder_exec (clk inV outR : BVSignal 1) (inA inB : BVSignal 8) : NetEnv :=
  let regs := pipeRegsRollout inV outR inA inB
  let s2r : BVSignal 1 := fun t => pipeS2Ready (regs t) (outR t)
  let inr : BVSignal 1 := fun t => pipeInReady (regs t) (outR t)
  let base : NetEnv := fun _ _ => false
  base
    |>.writeBits [.net 2] clk
    |>.writeBits [.net 3] inV
    |>.writeBits [.net 4] inr
    |>.writeBits [.net 5, .net 6, .net 7, .net 8, .net 9, .net 10, .net 11, .net 12] inA
    |>.writeBits [.net 13, .net 14, .net 15, .net 16, .net 17, .net 18, .net 19, .net 20] inB
    |>.writeBits [.net 21] (fun t => (regs t).s2v)
    |>.writeBits [.net 22] outR
    |>.writeBits [.net 23, .net 24, .net 25, .net 26, .net 27, .net 28, .net 29, .net 30] (fun t => (regs t).s2y)
    |>.writeBits [.net 31] (fun t => (regs t).s1v)
    |>.writeBits [.net 32, .net 33, .net 34, .net 35, .net 36, .net 37, .net 38, .net 39] (fun t => (regs t).s1a)
    |>.writeBits [.net 40, .net 41, .net 42, .net 43, .net 44, .net 45, .net 46, .net 47] (fun t => (regs t).s1b)
    |>.writeBits [.net 48] (fun t => ~~~(regs t).s2v)
    |>.writeBits [.net 49] s2r
    |>.writeBits [.net 50] (fun t => ~~~(regs t).s1v)
    |>.writeBits [.net 51, .net 52, .net 53, .net 54, .net 55, .net 56, .net 57, .net 58]
        (fun t => evalMux (regs t).s1a (inA t) (inV t))
    |>.writeBits [.net 59, .net 60, .net 61, .net 62, .net 63, .net 64, .net 65, .net 66]
        (fun t => evalMux (regs t).s1b (inB t) (inV t))
    |>.writeBits [.net 67, .net 68, .net 69, .net 70, .net 71, .net 72, .net 73, .net 74]
        (fun t => (regs t).s1a + (regs t).s1b)
    |>.writeBits [.net 75, .net 76, .net 77, .net 78, .net 79, .net 80, .net 81, .net 82]
        (fun t => evalMux (regs t).s2y ((regs t).s1a + (regs t).s1b) (regs t).s1v)

private theorem writeBits_singleton_net_self (env : NetEnv) (nid : Nat) (sig : BVSignal 1) (t : Nat) :
    env.writeBits [.net nid] sig t nid = (sig t).getLsbD 0 := by
  have hbeq : (Bit.net nid == Bit.net nid) = true := by show (nid == nid) = true; simp
  have h : ([Bit.net nid].findIdx? fun b => b == Bit.net nid) = some 0 := by
    simp [List.findIdx?, List.findIdx?.go, hbeq]
  simp [NetEnv.writeBits, h]

/-- `pipe_adder_exec` satisfies `pipe_adder.valid` and matches all 8 port signals exactly. -/
theorem pipe_adder_exec_valid (clk inV outR : BVSignal 1) (inA inB : BVSignal 8) :
    let env := pipe_adder_exec clk inV outR inA inB
    let regs := pipeRegsRollout inV outR inA inB
    pipe_adder.valid env ∧
    pipe_adder.portSig env "clk" 1 = clk ∧
    pipe_adder.portSig env "in_valid" 1 = inV ∧
    pipe_adder.portSig env "in_a" 8 = inA ∧
    pipe_adder.portSig env "in_b" 8 = inB ∧
    pipe_adder.portSig env "out_ready" 1 = outR ∧
    pipe_adder.portSig env "in_ready" 1 = (fun t => pipeInReady (regs t) (outR t)) ∧
    pipe_adder.portSig env "out_valid" 1 = (fun t => (regs t).s2v) ∧
    pipe_adder.portSig env "out_y" 8 = (fun t => (regs t).s2y) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · yosys_simp [pipe_adder, pipe_adder_exec]
    refine ⟨?_, ?_⟩ <;>
      (simp_writeBits; rw [writeBits_singleton_net_self]; simp [pipeRegsRollout, pipeRegsInit])
  · yosys_simp [pipe_adder, pipe_adder_exec]
    refine ⟨
      fun t => by simp_writeBits,
      fun t => by simp_writeBits; simp [pipeRegsRollout, pipeRegsStep],
      fun t => by simp_writeBits; simp [pipeRegsRollout, pipeRegsStep],
      fun t => by simp_writeBits; simp [pipeRegsRollout, pipeRegsStep],
      fun t => by simp_writeBits; simp [pipeRegsRollout, pipeRegsStep],
      fun t => by simp_writeBits; simp [pipeRegsRollout, pipeRegsStep],
      fun t => by simp_writeBits,
      fun t => by simp_writeBits,
      fun t => by simp_writeBits,
      fun t => by simp_writeBits,
      fun t => by simp_writeBits,
      fun t => by simp_writeBits; rfl,
      fun t => by simp_writeBits; rfl⟩
  · funext t; yosys_simp [pipe_adder, pipe_adder_exec]; simp_writeBits
  · funext t; yosys_simp [pipe_adder, pipe_adder_exec]; simp_writeBits
  · funext t; yosys_simp [pipe_adder, pipe_adder_exec]; simp_writeBits
  · funext t; yosys_simp [pipe_adder, pipe_adder_exec]; simp_writeBits
  · funext t; yosys_simp [pipe_adder, pipe_adder_exec]; simp_writeBits
  · funext t; yosys_simp [pipe_adder, pipe_adder_exec]; simp_writeBits
  · funext t; yosys_simp [pipe_adder, pipe_adder_exec]; simp_writeBits
  · funext t; yosys_simp [pipe_adder, pipe_adder_exec]; simp_writeBits

/-- **Causal Reactivity / Non-Vacuity Theorem (`pipe_adder`):**
    For EVERY choice of external input signals `(clk, inV, inA, inB, outR)`, there exists a valid
    execution `env` of `pipe_adder` matching those inputs. Rules out vacuous refinement proofs. -/
theorem pipe_adder_reactive (clk inV outR : BVSignal 1) (inA inB : BVSignal 8) :
    ∃ env, pipe_adder.valid env ∧
      pipe_adder.portSig env "clk" 1 = clk ∧
      pipe_adder.portSig env "in_valid" 1 = inV ∧
      pipe_adder.portSig env "in_a" 8 = inA ∧
      pipe_adder.portSig env "in_b" 8 = inB ∧
      pipe_adder.portSig env "out_ready" 1 = outR := by
  have h := pipe_adder_exec_valid clk inV outR inA inB
  refine ⟨pipe_adder_exec clk inV outR inA inB, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-! ## Part 3: Graphiti Service Specifications (`adderBoundedSpec ⊑ adderServiceSpec`) -/

/-- State of the nondeterministic Graphiti service specification:
    `(pendingReqs, readyResps)` separates uncomputed input pairs from computed output sums. -/
abbrev ServiceState := List (BitVec 8 × BitVec 8) × List (BitVec 8)

/-- Internal compute rule: pops the oldest pending `(a, b)` and appends `a + b` to `readyResps`. -/
def serviceCompute : RelInt ServiceState :=
  fun (reqs, resps) (reqs', resps') =>
    ∃ a b rest, reqs = (a, b) :: rest ∧ reqs' = rest ∧ resps' = resps ++ [a + b]

/-- Unbounded nondeterministic Graphiti specification for a latency-insensitive pair-adder service:
    accepts `(a, b)` on `"in"`, computes `a + b` asynchronously via `serviceCompute` (Graphiti's
    `star` / `existSR` semantics already permit arbitrary zero-or-more internal steps), and emits
    sums in FIFO order on `"out"`. -/
def adderServiceSpec : StringModule ServiceState where
  inputs := [
    (↑"in", ⟨BitVec 8 × BitVec 8, fun (reqs, resps) ab (reqs', resps') =>
      reqs' = reqs ++ [ab] ∧ resps' = resps⟩)
  ].toAssocList
  outputs := [
    (↑"out", ⟨BitVec 8, fun (reqs, resps) y (reqs', resps') =>
      reqs' = reqs ∧ resps = y :: resps'⟩)
  ].toAssocList
  internals := [serviceCompute]
  init_state := fun (reqs, resps) => reqs = [] ∧ resps = []

/-- Tight 2-slot bounded Graphiti specification matching the exact capacity of the 2-stage
    pipeline (`reqs.length + resps.length < 2` input guard). -/
def adderBoundedSpec : StringModule ServiceState where
  inputs := [
    (↑"in", ⟨BitVec 8 × BitVec 8, fun (reqs, resps) ab (reqs', resps') =>
      reqs.length + resps.length < 2 ∧ reqs' = reqs ++ [ab] ∧ resps' = resps⟩)
  ].toAssocList
  outputs := [
    (↑"out", ⟨BitVec 8, fun (reqs, resps) y (reqs', resps') =>
      reqs' = reqs ∧ resps = y :: resps'⟩)
  ].toAssocList
  internals := [serviceCompute]
  init_state := fun (reqs, resps) => reqs = [] ∧ resps = []

private theorem single_assoc_find?_eq {α β : Type _} [BEq α] (k q : α) (v : β) :
    ([(k, v)].toAssocList).find? q = if k == q then some v else none := by
  cases h : (k == q) <;> simp [List.toAssocList, AssocList.find?, h, -AssocList.find?_eq]

private theorem adderBounded_getIO_in :
    adderBoundedSpec.inputs.getIO ↑"in" =
      ⟨BitVec 8 × BitVec 8, fun (reqs, resps) ab (reqs', resps') =>
        reqs.length + resps.length < 2 ∧ reqs' = reqs ++ [ab] ∧ resps' = resps⟩ := rfl

private theorem adderBounded_getIO_out :
    adderBoundedSpec.outputs.getIO ↑"out" =
      ⟨BitVec 8, fun (reqs, resps) y (reqs', resps') =>
        reqs' = reqs ∧ resps = y :: resps'⟩ := rfl

/-- The tight 2-slot bounded spec refines the unbounded nondeterministic service spec. -/
theorem adderBoundedSpec_refines_service :
    adderBoundedSpec ⊑ adderServiceSpec := by
  have hMI : MatchInterface adderBoundedSpec adderServiceSpec := by
    apply MatchInterface_simpler <;> intro ident <;>
      simp only [AssocList.find?_mapVal, adderBoundedSpec, adderServiceSpec,
        single_assoc_find?_eq] <;>
      cases (_ == ident) <;> rfl
  refine ⟨hMI, (· = ·), ?_, fun s hs => ⟨s, hs, rfl⟩⟩
  intro s₁ s₂ hEq; subst hEq
  refine ⟨?_, ?_, ?_⟩
  · intro ident s' v hr
    by_cases hp : ident = ↑"in"
    · subst hp
      have hg1 : adderBoundedSpec.inputs.getIO ↑"in" =
          ⟨BitVec 8 × BitVec 8, fun (reqs, resps) ab (reqs', resps') =>
            reqs.length + resps.length < 2 ∧ reqs' = reqs ++ [ab] ∧ resps' = resps⟩ := rfl
      have hg2 : adderServiceSpec.inputs.getIO ↑"in" =
          ⟨BitVec 8 × BitVec 8, fun (reqs, resps) ab (reqs', resps') =>
            reqs' = reqs ++ [ab] ∧ resps' = resps⟩ := rfl
      rw [PortMap.rw_rule_execution hg1] at hr
      refine ⟨s', s', ?_, .done _, rfl⟩
      rw [PortMap.rw_rule_execution hg2]
      obtain ⟨reqs, resps⟩ := s₁
      obtain ⟨reqs', resps'⟩ := s'
      simpa only [eq_mp_eq_cast, cast_cast, cast_eq] using hr.2
    · exfalso
      have hbeq : ((↑"in" : InternalPort String) == ident) = false := beq_false_of_ne (Ne.symm hp)
      have hg1 : adderBoundedSpec.inputs.getIO ident = ⟨PUnit, fun _ _ _ => False⟩ := by
        simp [PortMap.getIO, adderBoundedSpec, single_assoc_find?_eq, hbeq]
      rw [PortMap.rw_rule_execution hg1] at hr; cases hr
  · intro ident s' v hr
    by_cases hp : ident = ↑"out"
    · subst hp
      have hg1 : adderBoundedSpec.outputs.getIO ↑"out" =
          ⟨BitVec 8, fun (reqs, resps) y (reqs', resps') =>
            reqs' = reqs ∧ resps = y :: resps'⟩ := rfl
      have hg2 : adderServiceSpec.outputs.getIO ↑"out" =
          ⟨BitVec 8, fun (reqs, resps) y (reqs', resps') =>
            reqs' = reqs ∧ resps = y :: resps'⟩ := rfl
      rw [PortMap.rw_rule_execution hg1] at hr
      refine ⟨s₁, s', .done _, ?_, rfl⟩
      rw [PortMap.rw_rule_execution hg2]
      simpa only [eq_mp_eq_cast, cast_cast, cast_eq] using hr
    · exfalso
      have hbeq : ((↑"out" : InternalPort String) == ident) = false := beq_false_of_ne (Ne.symm hp)
      have hg1 : adderBoundedSpec.outputs.getIO ident = ⟨PUnit, fun _ _ _ => False⟩ := by
        simp [PortMap.getIO, adderBoundedSpec, single_assoc_find?_eq, hbeq]
      rw [PortMap.rw_rule_execution hg1] at hr; cases hr
  · intro rule s' hmem hrule
    simp only [adderBoundedSpec, List.mem_singleton] at hmem; subst hmem
    refine ⟨s', ?_, rfl⟩
    apply existSR_single_step adderServiceSpec.internals _ _ serviceCompute
      (by simp [adderServiceSpec]) hrule

/-! ### Shared Single-Cycle Micro-Trace on `adderBoundedSpec` -/

/-- Map the 5 hardware registers directly to a `ServiceState` of `adderBoundedSpec`. -/
def pipeRegsToSpec (r : PipeRegs) : ServiceState :=
  (if r.s1v == 1#1 then [(r.s1a, r.s1b)] else [],
   if r.s2v == 1#1 then [r.s2y] else [])

/-- Core 3-step micro-trace (`optional out → optional in → optional serviceCompute`) shared by
    BOTH Layer-1 `downliftRV` refinement AND Layer-2 `downliftRV_KPN` refinement!
    Ordering `out` before `in` preserves the strict 2-slot capacity bound `reqs.length + resps.length < 2`
    even on simultaneous full-pipeline push+pop cycles. -/
theorem pipeRegs_bounded_microTrace (r : PipeRegs) (inV : BitVec 1) (inA inB : BitVec 8) (outR : BitVec 1) :
    ∃ tr : Trace String,
      (tr.countP (isInputEvent ↑"in") =
        if inV = 1#1 ∧ pipeInReady r outR = 1#1 then 1 else 0) ∧
      (tr.countP (isOutputEvent ↑"out") =
        if r.s2v = 1#1 ∧ outR = 1#1 then 1 else 0) ∧
      (∀ p v, .input p v ∈ tr → p = ↑"in" ∧ v = ⟨BitVec 8 × BitVec 8, (inA, inB)⟩) ∧
      (∀ p v, .output p v ∈ tr → p = ↑"out" ∧ v = ⟨BitVec 8, r.s2y⟩) ∧
      @star _ _ (Module.state_transition adderBoundedSpec)
        ⟨pipeRegsToSpec r, adderBoundedSpec⟩ tr
        ⟨pipeRegsToSpec (pipeRegsStep r inV inA inB outR), adderBoundedSpec⟩ := by
  let s0 : ServiceState := pipeRegsToSpec r
  let outFire : Bool := (r.s2v == 1#1) && (outR == 1#1)
  let inFire  : Bool := (inV == 1#1) && (pipeInReady r outR == 1#1)
  let s2Adv   : Bool := (pipeS2Ready r outR == 1#1) && (r.s1v == 1#1)
  let s1 : ServiceState := (s0.1, if outFire then [] else s0.2)
  let s2 : ServiceState := (if inFire then s1.1 ++ [(inA, inB)] else s1.1, s1.2)
  let s3 : ServiceState := pipeRegsToSpec (pipeRegsStep r inV inA inB outR)
  let trOut : Trace String := if outFire then [.output ↑"out" ⟨BitVec 8, r.s2y⟩] else []
  let trIn  : Trace String := if inFire  then [.input  ↑"in"  ⟨BitVec 8 × BitVec 8, (inA, inB)⟩] else []
  -- Step A: optional `"out"` emission
  have hStepA : @star _ _ (Module.state_transition adderBoundedSpec)
      ⟨s0, adderBoundedSpec⟩ trOut ⟨s1, adderBoundedSpec⟩ := by
    cases hOF : outFire
    · simp only [trOut, s1, hOF, Bool.false_eq_true, ↓reduceIte]
      apply @star.refl _ _ (Module.state_transition _)
    · simp only [outFire, Bool.and_eq_true, beq_iff_eq] at hOF
      simp only [trOut, s1, outFire, hOF.1, hOF.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      apply @star.plus_one _ _ (Module.state_transition _)
      have hOutRule : (adderBoundedSpec.outputs.getIO ↑"out").2 s0 r.s2y (s0.1, []) := by
        refine ⟨rfl, ?_⟩; simp [s0, pipeRegsToSpec, hOF.1]
      apply Module.step.output hOutRule rfl
  -- Step B: optional `"in"` acceptance (guaranteed capacity < 2 after Step A!)
  have hStepB : @star _ _ (Module.state_transition adderBoundedSpec)
      ⟨s1, adderBoundedSpec⟩ trIn ⟨s2, adderBoundedSpec⟩ := by
    cases hIF : inFire
    · simp only [trIn, s2, hIF, Bool.false_eq_true, ↓reduceIte]
      apply @star.refl _ _ (Module.state_transition _)
    · simp only [inFire, Bool.and_eq_true, beq_iff_eq] at hIF
      simp only [trIn, s2, inFire, hIF.1, hIF.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have hCap : s1.1.length + s1.2.length < 2 := by
        have hInR := hIF.2
        dsimp only [s1, s0, outFire, pipeRegsToSpec, pipeInReady, pipeS2Ready] at hInR ⊢
        rcases bv1_cases r.s1v with h1 | h1 <;>
        rcases bv1_cases r.s2v with h2 | h2 <;>
        rcases bv1_cases outR  with h3 | h3 <;>
        simp [h1, h2, h3] at hInR ⊢
      apply @star.plus_one _ _ (Module.state_transition _)
      have hInRule : (adderBoundedSpec.inputs.getIO ↑"in").2 s1 (inA, inB) (s1.1 ++ [(inA, inB)], s1.2) :=
        ⟨hCap, rfl, rfl⟩
      apply Module.step.input hInRule rfl
  -- Step C: optional `serviceCompute` internal step when Stage 1 advances into Stage 2
  have hStepC : @star _ _ (Module.state_transition adderBoundedSpec)
      ⟨s2, adderBoundedSpec⟩ [] ⟨s3, adderBoundedSpec⟩ := by
    cases hAdv : s2Adv
    · have hEq : s2 = s3 := by
        dsimp only [s2Adv, pipeS2Ready] at hAdv
        dsimp only [s2, s1, s0, s3, outFire, inFire, pipeRegsToSpec, pipeRegsStep, pipeInReady, pipeS2Ready, evalMux]
        rcases bv1_cases r.s1v with h1 | h1 <;>
        rcases bv1_cases r.s2v with h2 | h2 <;>
        rcases bv1_cases inV   with h3 | h3 <;>
        rcases bv1_cases outR  with h4 | h4 <;>
        simp [h1, h2, h3, h4] at hAdv ⊢
      rw [hEq]; apply @star.refl _ _ (Module.state_transition _)
    · apply @star.plus_one _ _ (Module.state_transition _)
      apply Module.step.internal (r := serviceCompute) (by simp [adderBoundedSpec])
      dsimp only [s2Adv, pipeS2Ready] at hAdv
      refine ⟨r.s1a, r.s1b, if inFire then [(inA, inB)] else [], ?_, ?_, ?_⟩
      all_goals
        dsimp only [s2, s1, s0, s3, outFire, inFire, pipeRegsToSpec, pipeRegsStep, pipeInReady, pipeS2Ready, evalMux]
        rcases bv1_cases r.s1v with h1 | h1 <;>
        rcases bv1_cases r.s2v with h2 | h2 <;>
        rcases bv1_cases inV   with h3 | h3 <;>
        rcases bv1_cases outR  with h4 | h4 <;>
        simp [h1, h2, h3, h4] at hAdv ⊢
  have hStar := @star.trans_star _ _ (Module.state_transition adderBoundedSpec) _ _ _ _ _
    (@star.trans_star _ _ (Module.state_transition adderBoundedSpec) _ _ _ _ _ hStepA hStepB) hStepC
  refine ⟨trOut ++ trIn, ?_, ?_, ?_, ?_, by simpa using hStar⟩
  · have hInIff : inFire = true ↔ (inV = 1#1 ∧ pipeInReady r outR = 1#1) := by
      simp [inFire, Bool.and_eq_true, beq_iff_eq]
    cases hIF : inFire <;> cases hOF : outFire <;>
      simp [trOut, trIn, hIF, hOF, ← hInIff]
  · have hOutIff : outFire = true ↔ (r.s2v = 1#1 ∧ outR = 1#1) := by
      simp [outFire, Bool.and_eq_true, beq_iff_eq]
    cases hIF : inFire <;> cases hOF : outFire <;>
      simp [trOut, trIn, hIF, hOF, ← hOutIff]
  · intro p v hmem
    cases hIF : inFire <;> cases hOF : outFire <;> simp [trOut, trIn, hIF, hOF] at hmem
    all_goals assumption
  · intro p v hmem
    cases hIF : inFire <;> cases hOF : outFire <;> simp [trOut, trIn, hIF, hOF] at hmem
    all_goals assumption

/-! ## Part 4: Layer-1 Ready/Valid Downlift (`downliftRV`) & Uplift (`rvToGraphiti`) -/

/-- Extract the 5 hardware registers at cycle `t` from a Layer-1 `NetEnv` of `pipe_adder`. -/
def pipeRegsOfEnv (env : NetEnv) (t : Nat) : PipeRegs where
  s1v := s1ValidSig env t
  s1a := s1ASig env t
  s1b := s1BSig env t
  s2v := pipe_adder.portSig env "out_valid" 1 t
  s2y := pipe_adder.portSig env "out_y" 8 t

private theorem pipeRegsOfEnv_step {env : NetEnv} (hv : pipe_adder.valid env) (t : Nat) :
    pipeRegsOfEnv env (t + 1) =
      pipeRegsStep (pipeRegsOfEnv env t)
        (pipe_adder.portSig env "in_valid" 1 t)
        (pipe_adder.portSig env "in_a" 8 t)
        (pipe_adder.portSig env "in_b" 8 t)
        (pipe_adder.portSig env "out_ready" 1 t) := by
  have eqs := pipe_adder_equations hv
  have hs2r : s2ReadySig env t = pipeS2Ready (pipeRegsOfEnv env t) (pipe_adder.portSig env "out_ready" 1 t) :=
    eqs.s2r_eq t
  have hinr : pipe_adder.portSig env "in_ready" 1 t =
      pipeInReady (pipeRegsOfEnv env t) (pipe_adder.portSig env "out_ready" 1 t) := by
    rw [eqs.inr_eq t, hs2r]; rfl
  dsimp only [pipeRegsOfEnv, pipeRegsStep, evalMux]
  rw [eqs.s1v_nxt t, eqs.s1a_nxt t, eqs.s1b_nxt t, eqs.s2v_nxt t, eqs.s2y_nxt t, hs2r, hinr]
  rfl

/-- **Main Layer-1 Downlift Refinement (Tight 2-Slot Spec):**
    Exposing `pipe_adder` at its canonical ready/valid port interface refines the
    ready/valid downlift `downliftRV adderBoundedSpec` cycle-for-cycle. -/
theorem pipe_adder_refines_bounded_rv :
    toRVStreamModule pipe_adder pipeAdderRV ⊑_sync downliftRV adderBoundedSpec := by
  apply toRVStreamModule_refines_downliftRV pipe_adder pipeAdderRV adderBoundedSpec rfl rfl
    (fun env t => pipeRegsToSpec (pipeRegsOfEnv env t))
  · intro env hv
    have eqs := pipe_adder_equations hv
    simp [adderBoundedSpec, pipeRegsToSpec, pipeRegsOfEnv, eqs.s1v0, eqs.outv0]
  · intro env t hv
    have eqs := pipe_adder_equations hv
    have hinr : pipe_adder.portSig env "in_ready" 1 t =
        pipeInReady (pipeRegsOfEnv env t) (pipe_adder.portSig env "out_ready" 1 t) := by
      rw [eqs.inr_eq t, eqs.s2r_eq t]; rfl
    obtain ⟨tr, h1, h2, h3, h4, h5⟩ := pipeRegs_bounded_microTrace (pipeRegsOfEnv env t)
      (pipe_adder.portSig env "in_valid" 1 t)
      (pipe_adder.portSig env "in_a" 8 t)
      (pipe_adder.portSig env "in_b" 8 t)
      (pipe_adder.portSig env "out_ready" 1 t)
    rw [pipeRegsOfEnv_step hv t]
    refine ⟨tr, ?_, h2, h3, h4, h5⟩
    dsimp only [pipeAdderRV]
    simpa only [hinr] using h1

/-- **Main Layer-1 Downlift Refinement (Unbounded Nondeterministic Spec):**
    Derived in 2 lines by composing `pipe_adder_refines_bounded_rv` with `downliftRV_monotone`! -/
theorem pipe_adder_refines_service_rv :
    toRVStreamModule pipe_adder pipeAdderRV ⊑_sync downliftRV adderServiceSpec :=
  syncRefines_trans pipe_adder_refines_bounded_rv
    (downliftRV_monotone adderBoundedSpec_refines_service)

/-- Simulation relation for the dual uplift direction (`rvToGraphiti pipe_adder ⊑ adderServiceSpec`). -/
def pipeSimRel (st : RVState) (sp : ServiceState) : Prop :=
  let (env, t, inDone, outDone) := st
  pipe_adder.valid env ∧
  (inDone  = true → inFire  pipe_adder pipeAdderRV env t) ∧
  (outDone = true → outFire pipe_adder pipeAdderRV env t) ∧
  sp.1 = (if s1ValidSig env t == 1#1 then [(s1ASig env t, s1BSig env t)] else []) ++
         (if inDone then [(pipe_adder.portSig env "in_a" 8 t, pipe_adder.portSig env "in_b" 8 t)] else []) ∧
  sp.2 = if outDone then []
         else if pipe_adder.portSig env "out_valid" 1 t == 1#1 then
           [pipe_adder.portSig env "out_y" 8 t]
         else []

/-- **Dual Uplift Refinement (`rvToGraphiti` in Graphiti `⊑`):**
    Retained alongside `downliftRV` to show both directions meet at the exact same spec. -/
theorem pipe_adder_refines_spec :
    rvToGraphiti pipe_adder pipeAdderRV ⊑ adderServiceSpec := by
  apply rvToGraphiti_refines_of_sim pipe_adder pipeAdderRV adderServiceSpec rfl rfl pipeSimRel
  · intro env hv
    have eqs := pipe_adder_equations hv
    refine ⟨([], []), ⟨rfl, rfl⟩, hv, by simp, by simp, ?_, ?_⟩
    · simp [eqs.s1v0]
    · simp [eqs.outv0]
  · intro env t outDone ⟨reqs, resps⟩ ⟨hv, _, hOutD, hReqs, hResps⟩ hfire
    dsimp only at hReqs hResps
    refine ⟨(reqs ++ [(pipe_adder.portSig env "in_a" 8 t, pipe_adder.portSig env "in_b" 8 t)], resps),
            (reqs ++ [(pipe_adder.portSig env "in_a" 8 t, pipe_adder.portSig env "in_b" 8 t)], resps),
            ⟨rfl, rfl⟩, .done _, hv, fun _ => hfire, hOutD, ?_, hResps⟩
    simp [hReqs]
  · intro env t inDone ⟨reqs, resps⟩ ⟨hv, hInD, _, hReqs, hResps⟩ hfire
    dsimp only at hReqs hResps
    have houtv : pipe_adder.portSig env "out_valid" 1 t = 1#1 := hfire.1
    simp only [Bool.false_eq_true, ↓reduceIte, houtv, beq_self_eq_true] at hResps
    refine ⟨(reqs, resps), (reqs, []), .done _, ⟨rfl, hResps⟩, hv, hInD, fun _ => hfire, hReqs, rfl⟩
  · intro env t inDone outDone ⟨reqs, resps⟩ ⟨hv, hInD, hOutD, hReqs, hResps⟩ hInReq hOutReq
    dsimp only at hReqs hResps
    have eqs := pipe_adder_equations hv
    have hinIff : inDone = true ↔ inFire pipe_adder pipeAdderRV env t := ⟨hInD, hInReq⟩
    have houtIff : outDone = true ↔ outFire pipe_adder pipeAdderRV env t := ⟨hOutD, hOutReq⟩
    rcases bv1_cases (s1ValidSig env t) with hs1v | hs1v <;>
    rcases bv1_cases (pipe_adder.portSig env "out_valid" 1 t) with hs2v | hs2v <;>
    rcases bv1_cases (pipe_adder.portSig env "in_valid" 1 t) with hinv | hinv <;>
    rcases bv1_cases (pipe_adder.portSig env "out_ready" 1 t) with houtr | houtr
    all_goals
      have hs2r := eqs.s2r_eq t
      have hinr := eqs.inr_eq t
      simp only [hs2v, houtr] at hs2r
      simp only [hs1v, hs2r] at hinr
      have hInB : inDone = true ↔ (pipe_adder.portSig env "in_valid" 1 t = 1#1 ∧
                                   pipe_adder.portSig env "in_ready" 1 t = 1#1) := hinIff
      have hOutB : outDone = true ↔ (pipe_adder.portSig env "out_valid" 1 t = 1#1 ∧
                                     pipe_adder.portSig env "out_ready" 1 t = 1#1) := houtIff
      simp only [hinv, hinr, hs2v, houtr] at hInB hOutB
      cases inDone <;> cases outDone <;> simp at hInB hOutB
      first
      | (refine ⟨(if pipe_adder.portSig env "in_valid" 1 t == 1#1 then
                    [(pipe_adder.portSig env "in_a" 8 t, pipe_adder.portSig env "in_b" 8 t)]
                  else [], [s1ASig env t + s1BSig env t]), ?_, hv, by simp, by simp, ?_, ?_⟩
         · apply existSR_single_step adderServiceSpec.internals _ _ serviceCompute (by simp [adderServiceSpec])
           refine ⟨s1ASig env t, s1BSig env t,
                   if pipe_adder.portSig env "in_valid" 1 t == 1#1 then
                     [(pipe_adder.portSig env "in_a" 8 t, pipe_adder.portSig env "in_b" 8 t)]
                   else [], ?_, ?_, ?_⟩ <;> simp [hReqs, hResps, hs1v, hs2v, hinv, houtr]
         · simp [eqs.s1v_nxt t, eqs.s1a_nxt t, eqs.s1b_nxt t, hinr, hs2r, hs1v, hs2v, hinv, houtr]
         · simp [eqs.s2v_nxt t, eqs.s2y_nxt t, hs2r, hs1v, hs2v, houtr])
      | (refine ⟨(reqs, resps), .done _, hv, by simp, by simp, ?_, ?_⟩
         · simp [hReqs, eqs.s1v_nxt t, eqs.s1a_nxt t, eqs.s1b_nxt t, hinr, hs2r, hs1v, hs2v, hinv, houtr]
         · simp [hResps, eqs.s2v_nxt t, eqs.s2y_nxt t, hs2r, hs1v, hs2v, houtr])

/-! ## Part 5: RTLIL Graph Optimization Pass (`foldFeedbackMuxPass`) -/

private def bitsUsedInSpec : CellSpec → List Bit
  | .unary _ _ _ _ a y => a ++ y
  | .binary _ _ _ _ _ _ a b y => a ++ b ++ y
  | .mux _ a b s y | .pmux _ _ a b s y => a ++ b ++ s ++ y
  | .lut _ _ a y => a ++ y
  | .ff _ d q => d ++ q
  | .dff _ _ clk d q => clk ++ d ++ q
  | .dffe _ _ _ clk d en q => clk ++ d ++ en ++ q
  | .sdff _ _ _ _ clk d srst q => clk ++ d ++ srst ++ q
  | .sdffe _ _ _ _ _ clk d en srst q | .sdffce _ _ _ _ _ clk d en srst q =>
    clk ++ d ++ en ++ srst ++ q
  | .mem _ _ _ _ _ wps rps =>
    (wps.flatMap fun w => w.clkBits ++ w.addrBits ++ w.dataBits ++ w.enBits) ++
    (rps.flatMap fun r => r.clkBits ++ r.addrBits ++ r.dataBits ++ r.enBits ++ r.srstBits)
  | .unknown _ => []

private def hasUniqueStrings : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && hasUniqueStrings xs

private def digitStr : Nat → String
  | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4"
  | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | _ => "9"

private def natToDecAux : Nat → Nat → String → String
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let acc' := digitStr (n % 10) ++ acc
    if n < 10 then acc' else natToDecAux fuel (n / 10) acc'

private def natToDec (n : Nat) : String :=
  natToDecAux (n + 1) n ""

private def bytesLe : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then bytesLe xs ys else x < y

private def strLe (a b : String) : Bool :=
  bytesLe a.toByteArray.data.toList b.toByteArray.data.toList

private def insertCellSorted (c : Cell) : List Cell → List Cell
  | [] => [c]
  | x :: xs => if strLe c.name x.name then c :: x :: xs else x :: insertCellSorted c xs

private def sortCells : List Cell → List Cell
  | [] => []
  | c :: cs => insertCellSorted c (sortCells cs)

/-- Executable RTLIL optimization pass mirroring Yosys `opt_dff` feedback-mux folding,
    with full soundness side conditions:
    1. Unique cell names in `m`.
    2. Eliminated internal wire `d` is `w` distinct real net IDs (`bitsDistinctNets w d`).
    3. `d` is disjoint from all `m.inits`, `m.ports`, `m.netnames`, all other cells, AND
       all other ports of the matched `$mux`/`$dffe` pair (`a ++ b ++ s ++ clk ++ en ++ q`).
    4. Generated `$and$opt_en$...` cell name does not collide with any existing cell name. -/
def foldFeedbackMuxPass (m : YosysModule) : YosysModule :=
  let cellNames := m.cells.map (·.name)
  if !hasUniqueStrings cellNames then m
  else
    let portBitsAll : List Bit := m.ports.flatMap (·.bits)
    let initBitsAll : List Bit := m.inits.map fun kv => .net kv.1
    let namedBitsAll : List Bit := m.netnames.flatMap (·.2)
    let findFold (c : Cell) : Option (String × List Bit × List Bit × List Bit) :=
      match c.spec with
      | .dffe w _ true clk d en q =>
        if en.length == 1 && bitsDistinctNets w d && bitsDisjoint d initBitsAll &&
           bitsDisjoint d portBitsAll && bitsDisjoint d namedBitsAll then
          match m.cells.find? (fun mc =>
            match mc.spec with
            | .mux wm a _ s y => wm == w && a == q && y == d && s.length == 1
            | _ => false) with
          | some mc =>
            match mc.spec with
            | .mux _ a b s _ =>
              let otherUsers := m.cells.filter fun oc => oc.name != mc.name && oc.name != c.name
              let safe :=
                bitsDisjoint d (a ++ b ++ s ++ clk ++ en ++ q) &&
                otherUsers.all fun oc => bitsDisjoint d (bitsUsedInSpec oc.spec)
              if safe then some (mc.name, b, en, s) else none
            | _ => none
          | none => none
        else none
      | _ => none
    let step := m.cells.foldl
      (fun (acc : List String × List Cell × List ((List Bit × List Bit) × List Bit) × List Cell × Nat) c =>
        let (droppedMuxes, rewrittenCells, enCache, newAnds, nextId) := acc
        match findFold c, c.spec with
        | some (muxName, newD, en, sel), .dffe w clkPol true clk _ _ q =>
          match enCache.find? (fun kv => kv.1 == (en, sel)) with
          | some (_, en') =>
            let c' : Cell := { name := c.name, spec := .dffe w clkPol true clk newD en' q }
            (muxName :: droppedMuxes, rewrittenCells ++ [c'], enCache, newAnds, nextId)
          | none =>
            let andName := "$and$opt_en$" ++ natToDec nextId
            if cellNames.contains andName then
              (droppedMuxes, rewrittenCells ++ [c], enCache, newAnds, nextId + 1)
            else
              let en' := freshNetBits nextId 1
              let andCell : Cell :=
                { name := andName
                  spec := .binary .and false false 1 1 1 en sel en' }
              let c' : Cell := { name := c.name, spec := .dffe w clkPol true clk newD en' q }
              (muxName :: droppedMuxes, rewrittenCells ++ [c'],
               ((en, sel), en') :: enCache, newAnds ++ [andCell], nextId + 1)
        | _, _ =>
          (droppedMuxes, rewrittenCells ++ [c], enCache, newAnds, nextId))
      ([], [], [], [], m.nextFreeBitId)
    let (droppedMuxes, rewrittenCells, _, newAnds, _) := step
    let keptCells := rewrittenCells.filter fun c => !droppedMuxes.contains c.name
    { m with cells := sortCells (newAnds ++ keptCells) }

/-- Optimized 2-stage pipelined adder produced by running `foldFeedbackMuxPass` on `pipe_adder`:
    eliminates all 3 8-bit `$mux` cells (24 mux bits) and inserts 2 shared 1-bit `$and` clock-enable gates. -/
def pipe_adder_opt : YosysModule := yosys_eval% (foldFeedbackMuxPass pipe_adder)

-- Kernel-checked definitional equality tying `pipe_adder_opt` directly to the executable pass!
theorem pipe_adder_opt_eq : pipe_adder_opt = foldFeedbackMuxPass pipe_adder := by rfl

#guard pipe_adder.cells.length == 13
#guard pipe_adder_opt.cells.length == 12
#guard pipe_adder_opt.isSingleClockDomain == true
#guard (pipe_adder_opt.cells.filter fun c => match c.spec with | .mux .. => true | _ => false).isEmpty

private theorem dffe_fold_mux {w : Nat} (en sel : BitVec 1) (q x : BitVec w) :
    (if en == 1#1 then evalMux q x sel else q) =
    (if (en &&& sel) == 1#1 then x else q) := by
  simp only [evalMux, bv1_and_eq_one]
  cases en == 1#1 <;> cases sel == 1#1 <;> simp

/-- **Optimization Correctness Theorem (Layer-1 RTLIL `≃_sync`):**
    `pipe_adder_opt` is cycle-for-cycle I/O equivalent to the original ingested `pipe_adder`
    across all 8 external ports. -/
theorem pipe_adder_opt_equiv :
    pipe_adder_opt.toStreamModule ≃_sync pipe_adder.toStreamModule := by
  constructor
  -- Direction 1: `pipe_adder_opt ⊑_sync pipe_adder`
  · apply toStreamModule_syncRefines (hIface := by rfl)
    intro env₁ hv₁
    have hAnd1 := hv₁.cell "$and$opt_en$83"
    have hAnd2 := hv₁.cell "$and$opt_en$84"
    have hNot2 := hv₁.cell "$not$s2_valid"
    have hOr2  := hv₁.cell "$or$s2_ready"
    have hNot1 := hv₁.cell "$not$s1_valid"
    have hOr1  := hv₁.cell "$or$in_ready"
    have hS1v  := hv₁.cell "$dffe$s1_valid"
    have hS1a  := hv₁.cell "$dffe$s1_a"
    have hS1b  := hv₁.cell "$dffe$s1_b"
    have hAdd  := hv₁.cell "$add$sum"
    have hS2v  := hv₁.cell "$dffe$s2_valid"
    have hS2y  := hv₁.cell "$dffe$s2_sum"
    yosys_simp [pipe_adder_opt] at hAnd1 hAnd2 hNot2 hOr2 hNot1 hOr1 hS1v hS1a hS1b hAdd hS2v hS2y
    let m1aBits : List Bit := [.net 51, .net 52, .net 53, .net 54, .net 55, .net 56, .net 57, .net 58]
    let m1bBits : List Bit := [.net 59, .net 60, .net 61, .net 62, .net 63, .net 64, .net 65, .net 66]
    let m2yBits : List Bit := [.net 75, .net 76, .net 77, .net 78, .net 79, .net 80, .net 81, .net 82]
    let m1aSig : BVSignal 8 := fun t =>
      evalMux (evalBitsW env₁ t 8 [.net 32, .net 33, .net 34, .net 35, .net 36, .net 37, .net 38, .net 39])
              (evalBitsW env₁ t 8 [.net 5, .net 6, .net 7, .net 8, .net 9, .net 10, .net 11, .net 12])
              (evalBitsW env₁ t 1 [.net 3])
    let m1bSig : BVSignal 8 := fun t =>
      evalMux (evalBitsW env₁ t 8 [.net 40, .net 41, .net 42, .net 43, .net 44, .net 45, .net 46, .net 47])
              (evalBitsW env₁ t 8 [.net 13, .net 14, .net 15, .net 16, .net 17, .net 18, .net 19, .net 20])
              (evalBitsW env₁ t 1 [.net 3])
    let m2ySig : BVSignal 8 := fun t =>
      evalMux (evalBitsW env₁ t 8 [.net 23, .net 24, .net 25, .net 26, .net 27, .net 28, .net 29, .net 30])
              (evalBitsW env₁ t 8 [.net 67, .net 68, .net 69, .net 70, .net 71, .net 72, .net 73, .net 74])
              (evalBitsW env₁ t 1 [.net 31])
    let env₂ := ((env₁.writeBits m1aBits m1aSig).writeBits m1bBits m1bSig).writeBits m2yBits m2ySig
    have hInit21 : env₁ 0 21 = false := hv₁.netInit 21 false
    have hInit31 : env₁ 0 31 = false := hv₁.netInit 31 false
    refine ⟨env₂, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · yosys_simp [pipe_adder]
        refine ⟨?_, ?_⟩
        · simp_writeBits; assumption
        · simp_writeBits; assumption
      · yosys_simp [pipe_adder]
        refine ⟨
          fun t => by simp_writeBits; apply hAdd t,
          fun t => by simp_writeBits; rw [hS1a t, hAnd1 t]; simpa using (dffe_fold_mux ..).symm,
          fun t => by simp_writeBits; rw [hS1b t, hAnd1 t]; simpa using (dffe_fold_mux ..).symm,
          fun t => by simp_writeBits; apply hS1v t,
          fun t => by simp_writeBits; rw [hS2y t, hAnd2 t]; simpa using (dffe_fold_mux ..).symm,
          fun t => by simp_writeBits; apply hS2v t,
          fun t => by simp_writeBits,
          fun t => by simp_writeBits,
          fun t => by simp_writeBits,
          fun t => by simp_writeBits; apply hNot1 t,
          fun t => by simp_writeBits; apply hNot2 t,
          fun t => by simp_writeBits; apply hOr1 t,
          fun t => by simp_writeBits; apply hOr2 t⟩
    · yosys_simp [pipe_adder_opt, pipe_adder]
      repeat' (first | constructor | (intro t; simp_writeBits))
    · yosys_simp [pipe_adder_opt, pipe_adder]
      repeat' (first | constructor | (intro t; simp_writeBits))
  -- Direction 2: `pipe_adder ⊑_sync pipe_adder_opt`
  · apply toStreamModule_syncRefines (hIface := by rfl)
    intro env₁ hv₁
    have hNot2 := hv₁.cell "$not$s2_valid"
    have hOr2  := hv₁.cell "$or$s2_ready"
    have hNot1 := hv₁.cell "$not$s1_valid"
    have hOr1  := hv₁.cell "$or$in_ready"
    have hS1v  := hv₁.cell "$dffe$s1_valid"
    have hM1a  := hv₁.cell "$mux$s1_a"
    have hS1a  := hv₁.cell "$dffe$s1_a"
    have hM1b  := hv₁.cell "$mux$s1_b"
    have hS1b  := hv₁.cell "$dffe$s1_b"
    have hAdd  := hv₁.cell "$add$sum"
    have hS2v  := hv₁.cell "$dffe$s2_valid"
    have hM2y  := hv₁.cell "$mux$s2_sum"
    have hS2y  := hv₁.cell "$dffe$s2_sum"
    yosys_simp [pipe_adder] at hNot2 hOr2 hNot1 hOr1 hS1v hM1a hS1a hM1b hS1b hAdd hS2v hM2y hS2y
    let en1Bits : List Bit := [.net 83]
    let en2Bits : List Bit := [.net 84]
    let en1Sig : BVSignal 1 := fun t => evalBitsW env₁ t 1 [.net 4] &&& evalBitsW env₁ t 1 [.net 3]
    let en2Sig : BVSignal 1 := fun t => evalBitsW env₁ t 1 [.net 49] &&& evalBitsW env₁ t 1 [.net 31]
    let env₂ := (env₁.writeBits en1Bits en1Sig).writeBits en2Bits en2Sig
    have hInit21 : env₁ 0 21 = false := hv₁.netInit 21 false
    have hInit31 : env₁ 0 31 = false := hv₁.netInit 31 false
    refine ⟨env₂, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · yosys_simp [pipe_adder_opt]
        refine ⟨?_, ?_⟩
        · simp_writeBits; assumption
        · simp_writeBits; assumption
      · yosys_simp [pipe_adder_opt]
        refine ⟨
          fun t => by simp_writeBits; apply hAdd t,
          fun t => by simp_writeBits,
          fun t => by simp_writeBits,
          fun t => by simp_writeBits; rw [hS1a t, hM1a t]; simpa using dffe_fold_mux ..,
          fun t => by simp_writeBits; rw [hS1b t, hM1b t]; simpa using dffe_fold_mux ..,
          fun t => by simp_writeBits; apply hS1v t,
          fun t => by simp_writeBits; rw [hS2y t, hM2y t]; simpa using dffe_fold_mux ..,
          fun t => by simp_writeBits; apply hS2v t,
          fun t => by simp_writeBits; apply hNot1 t,
          fun t => by simp_writeBits; apply hNot2 t,
          fun t => by simp_writeBits; apply hOr1 t,
          fun t => by simp_writeBits; apply hOr2 t⟩
    · yosys_simp [pipe_adder_opt, pipe_adder]
      repeat' (first | constructor | (intro t; simp_writeBits))
    · yosys_simp [pipe_adder_opt, pipe_adder]
      repeat' (first | constructor | (intro t; simp_writeBits))

/-! ### Automatic Transfer of Reactivity, Interface Properties, & Spec Refinement to `pipe_adder_opt` -/

private theorem pipe_sameIface_opt : pipe_adder_opt.sameInterface pipe_adder = true := rfl
private theorem pipe_sameIface_orig : pipe_adder.sameInterface pipe_adder_opt = true := rfl
private theorem pipe_clean_ports : hasCleanPorts pipe_adder = true := rfl
private theorem pipe_opt_clean_ports : hasCleanPorts pipe_adder_opt = true := rfl

/-- Causal reactivity transfers automatically from `pipe_adder` to `pipe_adder_opt` via `≃_sync`. -/
theorem pipe_adder_opt_reactive (clk inV outR : BVSignal 1) (inA inB : BVSignal 8) :
    ∃ env, pipe_adder_opt.valid env ∧
      pipe_adder_opt.portSig env "clk" 1 = clk ∧
      pipe_adder_opt.portSig env "in_valid" 1 = inV ∧
      pipe_adder_opt.portSig env "in_a" 8 = inA ∧
      pipe_adder_opt.portSig env "in_b" 8 = inB ∧
      pipe_adder_opt.portSig env "out_ready" 1 = outR := by
  obtain ⟨env₁, hv₁, hClk, hInV, hInA, hInB, hOutR⟩ := pipe_adder_reactive clk inV outR inA inB
  obtain ⟨env₂, hv₂, hEq⟩ := portSig_eq_of_syncRefines pipe_adder_opt_equiv.2
    pipe_sameIface_orig pipe_clean_ports pipe_opt_clean_ports env₁ hv₁
  refine ⟨env₂, hv₂,
    by rw [← hEq]; apply hClk,
    by rw [← hEq]; apply hInV,
    by rw [← hEq]; apply hInA,
    by rw [← hEq]; apply hInB,
    by rw [← hEq]; apply hOutR⟩

/-- Interface properties transfer automatically to `pipe_adder_opt` with zero re-proof. -/
theorem pipe_adder_opt_init_interface {env : NetEnv} (hv : pipe_adder_opt.valid env) :
    pipe_adder_opt.portSig env "out_valid" 1 0 = 0#1 ∧
    pipe_adder_opt.portSig env "in_ready"  1 0 = 1#1 := by
  obtain ⟨env₂, hv₂, hEq⟩ := portSig_eq_of_syncRefines pipe_adder_opt_equiv.1
    pipe_sameIface_opt pipe_opt_clean_ports pipe_clean_ports env hv
  simpa only [hEq] using pipe_adder_init_interface hv₂

theorem pipe_adder_opt_full_throughput {env : NetEnv} (hv : pipe_adder_opt.valid env) (t : Nat)
    (hOutR : pipe_adder_opt.portSig env "out_ready" 1 t = 1#1) :
    pipe_adder_opt.portSig env "in_ready" 1 t = 1#1 := by
  obtain ⟨env₂, hv₂, hEq⟩ := portSig_eq_of_syncRefines pipe_adder_opt_equiv.1
    pipe_sameIface_opt pipe_opt_clean_ports pipe_clean_ports env hv
  rw [hEq] at hOutR ⊢
  apply pipe_adder_full_throughput hv₂ t hOutR

theorem pipe_adder_opt_out_valid_stable {env : NetEnv} (hv : pipe_adder_opt.valid env) (t : Nat)
    (hVal : pipe_adder_opt.portSig env "out_valid" 1 t = 1#1)
    (hStall : pipe_adder_opt.portSig env "out_ready" 1 t = 0#1) :
    pipe_adder_opt.portSig env "out_valid" 1 (t + 1) = 1#1 ∧
    pipe_adder_opt.portSig env "out_y" 8 (t + 1) = pipe_adder_opt.portSig env "out_y" 8 t := by
  obtain ⟨env₂, hv₂, hEq⟩ := portSig_eq_of_syncRefines pipe_adder_opt_equiv.1
    pipe_sameIface_opt pipe_opt_clean_ports pipe_clean_ports env hv
  rw [hEq] at hVal hStall ⊢
  apply pipe_adder_out_valid_stable hv₂ t hVal hStall

/-- **Compositional Downlift Refinement (`pipe_adder_opt`):**
    `toRVStreamModule pipe_adder_opt pipeAdderRV ⊑_sync downliftRV adderServiceSpec`
    with zero re-verification of the pipeline invariant. -/
theorem pipe_adder_opt_refines_service_rv :
    toRVStreamModule pipe_adder_opt pipeAdderRV ⊑_sync downliftRV adderServiceSpec :=
  syncRefines_trans
    (syncRefines_toRVStreamModule pipeAdderRV (hRef := pipe_adder_opt_equiv.1)
      (hIface := pipe_sameIface_opt) (hC₁ := pipe_opt_clean_ports) (hC₂ := pipe_clean_ports))
    pipe_adder_refines_service_rv

/-- **Compositional Uplift Refinement (`pipe_adder_opt`):** -/
theorem pipe_adder_opt_refines_spec :
    rvToGraphiti pipe_adder_opt pipeAdderRV ⊑ adderServiceSpec :=
  Module.refines_transitive (rvToGraphiti pipe_adder pipeAdderRV)
    (syncRefines_to_rvRefines pipeAdderRV pipe_adder_opt_equiv.1)
    pipe_adder_refines_spec

/-! ## Part 6: 3-Wire `rvConnect` Compositionality Demo (`(a + b) + 1`) -/

/-- A second Graphiti service (`"mid" : BitVec 8` → `"res" : BitVec 8`) adding `1#8` in FIFO order. -/
def incServiceSpec : StringModule (List (BitVec 8)) where
  inputs := [
    (↑"mid", ⟨BitVec 8, fun q x q' => q' = q ++ [x]⟩)
  ].toAssocList
  outputs := [
    (↑"res", ⟨BitVec 8, fun q y q' => ∃ x, q = x :: q' ∧ y = x + 1#8⟩)
  ].toAssocList
  init_state := fun q => q = []

/-- **3-Wire Compositionality End-to-End Theorem:**
    Wiring the real optimized RTLIL netlist `pipe_adder_opt` directly into the downlifted
    Graphiti service `downliftRV incServiceSpec` via 3-wire `rvConnect` (`out_valid → mid_valid`,
    `out_data → mid_data`, `mid_ready → out_ready`) refines the single downlifted composed
    Graphiti specification `downliftRV ((adderServiceSpec.product incServiceSpec).connect' "out" "mid")`. -/
theorem pipe_adder_opt_composed_refines :
    rvConnect (toRVStreamModule pipe_adder_opt pipeAdderRV) (downliftRV incServiceSpec) ↑"out" ↑"mid"
    ⊑_sync
    downliftRV ((adderServiceSpec.product incServiceSpec).connect' ↑"out" ↑"mid") := by
  have hDisj : Disjoint adderServiceSpec incServiceSpec := ⟨by decide, by decide⟩
  apply syncRefines_trans
  · apply syncRefines_rvConnect pipe_adder_opt_refines_service_rv
      (syncRefines_refl (downliftRV incServiceSpec)) ↑"out" ↑"mid"
  · apply downliftRV_connect_refines adderServiceSpec incServiceSpec hDisj ↑"out" ↑"mid"
      (by simp [adderServiceSpec]) (by simp [incServiceSpec]) rfl

/-! ## Part 7: Layer-2 Causal KPN Ready/Valid Connection (`downliftRV_KPN` & Bridge 1) -/

/-- Causal Layer-2 KPN state of `pipe_adder_kpn`: 5 hardware registers `PipeRegs`, per-wire
    FIFO token queues, and AXI-causal per-cycle offer flags (`outOffered`, `inROffered`).
    Zero prophecy! -/
structure PipeAdderKPNState where
  regs       : PipeRegs
  inValidQ   : List (BitVec 1)
  inDataQ    : List (BitVec 8 × BitVec 8)
  outReadyQ  : List (BitVec 1)
  inReadyQ   : List (BitVec 1)
  outValidQ  : List (BitVec 1)
  outDataQ   : List (BitVec 8)
  outOffered : Bool
  inROffered : Option (BitVec 1)

/-- KPN internal rule 1 (Moore output offer): proactively pushes `(s2_valid, s2_sum)` onto
    `(out_valid, out_data)` without waiting for `out_ready`. -/
def pipeKpnOfferOut : RelInt PipeAdderKPNState :=
  fun st st' =>
    st.outOffered = false ∧
    st' = { st with
      outValidQ  := st.outValidQ ++ [st.regs.s2v]
      outDataQ   := st.outDataQ  ++ [st.regs.s2y]
      outOffered := true }

/-- KPN internal rule 2 (combinational backpressure): once `out_ready` arrives at the head of
    `outReadyQ`, computes `in_ready = ~s1_valid | (~s2_valid | out_ready)` and offers it without
    waiting for `in_valid`/`in_data`. -/
def pipeKpnOfferInReady : RelInt PipeAdderKPNState :=
  fun st st' =>
    st.inROffered = none ∧
    ∃ or_ rest, st.outReadyQ = or_ :: rest ∧
      st' = { st with
        inReadyQ   := st.inReadyQ ++ [pipeInReady st.regs or_]
        inROffered := some or_ }

/-- KPN internal rule 3 (clock edge): once all 3 input wires have tokens and both outputs have
    been offered for the current cycle, pops the 3 input queues and updates `PipeRegs`. -/
def pipeKpnCommit : RelInt PipeAdderKPNState :=
  fun st st' =>
    st.outOffered = true ∧
    ∃ or_ iv a b ivR idR orR,
      st.inROffered = some or_ ∧
      st.inValidQ   = iv :: ivR ∧
      st.inDataQ    = (a, b) :: idR ∧
      st.outReadyQ  = or_ :: orR ∧
      st' = { st with
        regs       := pipeRegsStep st.regs iv a b or_
        inValidQ   := ivR
        inDataQ    := idR
        outReadyQ  := orR
        outOffered := false
        inROffered := none }

/-- Causal Layer-2 KPN Graphiti `StringModule` for `pipe_adder`:
    100% input-receptive, zero prophecy, native Graphiti `⊑` compatible. -/
def pipe_adder_kpn : StringModule PipeAdderKPNState where
  inputs := [
    (rvValidPort ↑"in",  ⟨BitVec 1, fun st v st' => st' = { st with inValidQ := st.inValidQ ++ [v] }⟩),
    (rvDataPort  ↑"in",  ⟨BitVec 8 × BitVec 8, fun st v st' => st' = { st with inDataQ := st.inDataQ ++ [v] }⟩),
    (rvReadyPort ↑"out", ⟨BitVec 1, fun st v st' => st' = { st with outReadyQ := st.outReadyQ ++ [v] }⟩)
  ].toAssocList
  outputs := [
    (rvReadyPort ↑"in",  ⟨BitVec 1, fun st v st' => ∃ rest, st.inReadyQ = v :: rest ∧ st' = { st with inReadyQ := rest }⟩),
    (rvValidPort ↑"out", ⟨BitVec 1, fun st v st' => ∃ rest, st.outValidQ = v :: rest ∧ st' = { st with outValidQ := rest }⟩),
    (rvDataPort  ↑"out", ⟨BitVec 8, fun st v st' => ∃ rest, st.outDataQ = v :: rest ∧ st' = { st with outDataQ := rest }⟩)
  ].toAssocList
  internals := [pipeKpnOfferOut, pipeKpnOfferInReady, pipeKpnCommit]
  init_state := fun st =>
    st.regs = pipeRegsInit ∧
    st.inValidQ = [] ∧ st.inDataQ = [] ∧ st.outReadyQ = [] ∧
    st.inReadyQ = [] ∧ st.outValidQ = [] ∧ st.outDataQ = [] ∧
    st.outOffered = false ∧ st.inROffered = none

private theorem adderBounded_in_other_ty {p : InternalPort String} (h : p ≠ ↑"in") :
    (adderBoundedSpec.inputs.getIO p).1 = PUnit := by
  have hbeq : ((↑"in" : InternalPort String) == p) = false := beq_false_of_ne (Ne.symm h)
  simp [PortMap.getIO, adderBoundedSpec, single_assoc_find?_eq, hbeq]

private theorem adderBounded_out_other_ty {p : InternalPort String} (h : p ≠ ↑"out") :
    (adderBoundedSpec.outputs.getIO p).1 = PUnit := by
  have hbeq : ((↑"out" : InternalPort String) == p) = false := beq_false_of_ne (Ne.symm h)
  simp [PortMap.getIO, adderBoundedSpec, single_assoc_find?_eq, hbeq]

private def mkBoundedOutD (y : BitVec 8) :
    (p : InternalPort String) → (adderBoundedSpec.outputs.getIO p).1 :=
  fun p =>
    if h : p = ↑"out" then h ▸ y
    else cast (adderBounded_out_other_ty h).symm PUnit.unit

private def mkBoundedInD (ab : BitVec 8 × BitVec 8) :
    (p : InternalPort String) → (adderBoundedSpec.inputs.getIO p).1 :=
  fun p =>
    if h : p = ↑"in" then h ▸ ab
    else cast (adderBounded_in_other_ty h).symm PUnit.unit

private def mkBoundedInDList (l : List (BitVec 8 × BitVec 8)) :
    (p : InternalPort String) → List (adderBoundedSpec.inputs.getIO p).1 :=
  fun p =>
    if h : p = ↑"in" then h ▸ l
    else []

/-- Simulation relation linking `pipe_adder_kpn` to `downliftRV_KPN adderBoundedSpec`. -/
def pipeKpnSimRel (st₁ : PipeAdderKPNState) (st₂ : KPNRVState adderBoundedSpec) : Prop :=
  st₂.cur = pipeRegsToSpec st₁.regs ∧
  st₂.inValidQ  ↑"in"  = st₁.inValidQ ∧
  st₂.inDataQ   ↑"in"  = st₁.inDataQ ∧
  st₂.outReadyQ ↑"out" = st₁.outReadyQ ∧
  st₂.inReadyQ  ↑"in"  = st₁.inReadyQ ∧
  st₂.outValidQ ↑"out" = st₁.outValidQ ∧
  st₂.outDataQ  ↑"out" = st₁.outDataQ ∧
  (match st₁.outOffered with
   | false => st₂.pendOut = none
   | true  => ∃ ov od, st₂.pendOut = some (ov, od) ∧
                ov ↑"out" = st₁.regs.s2v ∧ od ↑"out" = st₁.regs.s2y) ∧
  (match st₁.inROffered with
   | none     => st₂.pendInR = none
   | some or_ => ∃ ir, st₂.pendInR = some ir ∧
                   ir ↑"in" = pipeInReady st₁.regs or_)

/-- **Main Layer-2 Causal KPN Refinement (Tight 2-Slot Spec, Native Graphiti `⊑`):**
    `pipe_adder_kpn` refines `downliftRV_KPN adderBoundedSpec` with zero prophecy. -/
theorem pipe_adder_kpn_refines_bounded :
    pipe_adder_kpn ⊑ downliftRV_KPN adderBoundedSpec := by
  apply kpn_refines_downliftRV_KPN pipe_adder_kpn adderBoundedSpec rfl rfl rfl rfl pipeKpnSimRel
  -- 1. Init
  · intro st₁ ⟨hRegs, hIV, hID, hOR, hIR, hOV, hOD, hOO, hIO⟩
    let st₂ : KPNRVState adderBoundedSpec := {
      cur := ([], []), inValidQ := fun _ => [], inDataQ := fun _ => [],
      outReadyQ := fun _ => [], inReadyQ := fun _ => [],
      outValidQ := fun _ => [], outDataQ := fun _ => [],
      pendOut := none, pendInR := none }
    refine ⟨st₂, ⟨⟨rfl, rfl⟩, by simp [st₂], by simp [st₂], rfl, rfl⟩, ?_⟩
    refine ⟨by simp [st₂, hRegs, pipeRegsToSpec, pipeRegsInit],
            by simp [st₂, hIV], by simp [st₂, hID]; rfl, by simp [st₂, hOR],
            by simp [st₂, hIR], by simp [st₂, hOV], by simp [st₂, hOD]; rfl,
            by simp [st₂, hOO], by simp [st₂, hIO]⟩
  -- 2. Input `in_valid`
  · intro st₁ st₁' st₂ v ⟨hCur, hIV, hID, hOR, hIR, hOV, hOD, hPO, hPI⟩ hst'
    subst hst'
    refine ⟨hCur, by simp [updQ, hIV], hID, hOR, hIR, hOV, hOD, hPO, hPI⟩
  -- 3. Input `in_data`
  · intro st₁ st₁' st₂ v hTy ⟨hCur, hIV, hID, hOR, hIR, hOV, hOD, hPO, hPI⟩ hst'
    subst hst'
    have hCast : cast hTy v = v := rfl
    refine ⟨hCur, hIV, by simp [updDepQ, hID, hCast]; rfl, hOR, hIR, hOV, hOD, hPO, hPI⟩
  -- 4. Input `out_ready`
  · intro st₁ st₁' st₂ v ⟨hCur, hIV, hID, hOR, hIR, hOV, hOD, hPO, hPI⟩ hst'
    subst hst'
    refine ⟨hCur, hIV, hID, by simp [updQ, hOR], hIR, hOV, hOD, hPO, hPI⟩
  -- 5. Output `in_ready`
  · intro st₁ st₁' st₂ v ⟨hCur, hIV, hID, hOR, hIR, hOV, hOD, hPO, hPI⟩ ⟨rest, hQ, hst'⟩
    subst hst'
    refine ⟨st₂, rest, .done _, by simpa [hIR] using hQ,
            hCur, hIV, hID, hOR, by simp [updQ], hOV, hOD, hPO, hPI⟩
  -- 6. Output `out_valid`
  · intro st₁ st₁' st₂ v ⟨hCur, hIV, hID, hOR, hIR, hOV, hOD, hPO, hPI⟩ ⟨rest, hQ, hst'⟩
    subst hst'
    refine ⟨st₂, rest, .done _, by simpa [hOV] using hQ,
            hCur, hIV, hID, hOR, hIR, by simp [updQ], hOD, hPO, hPI⟩
  -- 7. Output `out_data`
  · intro st₁ st₁' st₂ v hTy ⟨hCur, hIV, hID, hOR, hIR, hOV, hOD, hPO, hPI⟩ ⟨rest, hQ, hst'⟩
    subst hst'
    have hCast : cast hTy v = v := rfl
    refine ⟨st₂, rest, .done _, by rw [hOD, hCast]; apply hQ,
            hCur, hIV, hID, hOR, hIR, hOV, by simp [updDepQ]; rfl, hPO, hPI⟩
  -- 8. Internal rules (1-to-1 matching `kpnOfferOut`, `kpnOfferInReady`, `kpnCommitCycle`)
  · intro r st₁ st₁' st₂ hmem hrule ⟨hCur, hIV, hID, hOR, hIR, hOV, hOD, hPO, hPI⟩
    simp only [pipe_adder_kpn, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · -- `pipeKpnOfferOut` → `kpnOfferOut`
      obtain ⟨hOO, rfl⟩ := hrule
      simp only [hOO] at hPO
      let ov : InternalPort String → BitVec 1 := fun _ => st₁.regs.s2v
      let od := mkBoundedOutD st₁.regs.s2y
      have hCan : CanOfferOutputs adderBoundedSpec st₂.cur ov od := by
        apply kpn_single_canOfferOutputs adderBoundedSpec rfl
        intro h1
        refine ⟨(st₂.cur.1, []), ?_⟩
        rw [PortMap.rw_rule_execution adderBounded_getIO_out]
        have hS2 : st₁.regs.s2v = 1#1 := h1
        have hOd : od ↑"out" = st₁.regs.s2y := rfl
        have hMp : (congrArg Sigma.fst adderBounded_getIO_out).mp (od ↑"out") = st₁.regs.s2y := hOd
        simp [hCur, pipeRegsToSpec, hS2, hMp]
      let st₂' : KPNRVState adderBoundedSpec := { st₂ with
        outValidQ := fun q => st₂.outValidQ q ++ [ov q]
        outDataQ  := fun q => st₂.outDataQ  q ++ [od q]
        pendOut   := some (ov, od) }
      refine ⟨st₂', ?_, hCur, hIV, hID, hOR, hIR,
              by simp [st₂', hOV, ov], by simp [st₂', hOD, od, mkBoundedOutD]; rfl,
              ⟨ov, od, rfl, rfl, by simp [od, mkBoundedOutD]; rfl⟩, hPI⟩
      apply existSR_single_step (downliftRV_KPN adderBoundedSpec).internals _ _
        (kpnOfferOut adderBoundedSpec) (by simp [downliftRV_KPN])
      refine ⟨hPO, ov, od, hCan, rfl⟩
    · -- `pipeKpnOfferInReady` → `kpnOfferInReady`
      obtain ⟨hIO, or_, rest, _, rfl⟩ := hrule
      simp only [hIO] at hPI
      let ir : InternalPort String → BitVec 1 := fun _ => pipeInReady st₁.regs or_
      let st₂' : KPNRVState adderBoundedSpec := { st₂ with
        inReadyQ := fun p => st₂.inReadyQ p ++ [ir p]
        pendInR  := some ir }
      refine ⟨st₂', ?_, hCur, hIV, hID, hOR,
              by simp [st₂', hIR, ir], hOV, hOD, hPO, ⟨ir, rfl, rfl⟩⟩
      apply existSR_single_step (downliftRV_KPN adderBoundedSpec).internals _ _
        (kpnOfferInReady adderBoundedSpec) (by simp [downliftRV_KPN])
      refine ⟨hPI, ir, rfl⟩
    · -- `pipeKpnCommit` → `kpnCommitCycle` (reusing `pipeRegs_bounded_microTrace`!)
      obtain ⟨hOO, or_, iv, a, b, ivR, idR, orR, hIO, hQIV, hQID, hQOR, rfl⟩ := hrule
      simp only [hOO] at hPO
      simp only [hIO] at hPI
      obtain ⟨ov, od, hPOEq, hOVeq, hODeq⟩ := hPO
      obtain ⟨ir, hPIEq, hIReq⟩ := hPI
      obtain ⟨tr, hCIn, hCOut, hVIn, hVOut, hStar⟩ :=
        pipeRegs_bounded_microTrace st₁.regs iv a b or_
      have hInC : ∀ p, adderBoundedSpec.inputs.contains p = (p == ↑"in") := by
        intro p; by_cases h : p = ↑"in" <;> simp [adderBoundedSpec, h, beq_false_of_ne, Ne.symm]
      have hOutC : ∀ q, adderBoundedSpec.outputs.contains q = (q == ↑"out") := by
        intro q; by_cases h : q = ↑"out" <;> simp [adderBoundedSpec, h, beq_false_of_ne, Ne.symm]
      let ivF : InternalPort String → BitVec 1 := fun _ => iv
      let idF := mkBoundedInD (a, b)
      let orF : InternalPort String → BitVec 1 := fun _ => or_
      let ivRestF : InternalPort String → List (BitVec 1) := fun _ => ivR
      let idRestF := mkBoundedInDList idR
      let orRestF : InternalPort String → List (BitVec 1) := fun _ => orR
      let cur' : ServiceState := pipeRegsToSpec (pipeRegsStep st₁.regs iv a b or_)
      let st₂' : KPNRVState adderBoundedSpec := { st₂ with
        cur       := cur'
        inValidQ  := fun p => if adderBoundedSpec.inputs.contains p then ivRestF p else st₂.inValidQ p
        inDataQ   := fun p => if adderBoundedSpec.inputs.contains p then idRestF p else st₂.inDataQ p
        outReadyQ := fun q => if adderBoundedSpec.outputs.contains q then orRestF q else st₂.outReadyQ q
        pendOut   := none
        pendInR   := none }
      refine ⟨st₂', ?_, rfl,
              by dsimp only [st₂']; rw [hInC]; simp [ivRestF],
              by dsimp only [st₂']; rw [hInC]; simp [idRestF, mkBoundedInDList]; rfl,
              by dsimp only [st₂']; rw [hOutC]; simp [orRestF],
              hIR, hOV, hOD, rfl, rfl⟩
      apply existSR_single_step (downliftRV_KPN adderBoundedSpec).internals _ _
        (kpnCommitCycle adderBoundedSpec) (by simp [downliftRV_KPN])
      refine ⟨ov, od, ir, ivF, idF, orF, ivRestF, idRestF, orRestF, cur', tr,
              hPOEq, hPIEq, ?_, ?_, ?_, hCur ▸ hStar, rfl⟩
      · intro p hp
        rw [hInC] at hp; have hpeq : p = ↑"in" := beq_iff_eq.mp hp; subst hpeq
        refine ⟨by simpa [hIV, ivF, ivRestF] using hQIV, by rw [hID]; apply hQID⟩
      · intro q hq
        rw [hOutC] at hq; have hqeq : q = ↑"out" := beq_iff_eq.mp hq; subst hqeq
        simpa [hOR, orF, orRestF] using hQOR
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro p
          rw [hInC]
          by_cases h : p = ↑"in"
          · subst h; simpa [ivF, hIReq] using hCIn
          · simp only [beq_false_of_ne h, Bool.false_eq_true, false_and, ↓reduceIte]
            rw [List.countP_eq_zero]
            intro e he; cases e with
            | input q v => simp [(hVIn q v he).1, beq_false_of_ne (Ne.symm h)]
            | output _ _ => simp
        · intro q
          rw [hOutC]
          by_cases h : q = ↑"out"
          · subst h; simpa [orF, hOVeq] using hCOut
          · simp only [beq_false_of_ne h, Bool.false_eq_true, false_and, ↓reduceIte]
            rw [List.countP_eq_zero]
            intro e he; cases e with
            | output p v => simp [(hVOut p v he).1, beq_false_of_ne (Ne.symm h)]
            | input _ _ => simp
        · intro p v he
          obtain ⟨rfl, rfl⟩ := hVIn p v he; rfl
        · intro q v he
          obtain ⟨rfl, rfl⟩ := hVOut q v he; rw [← hODeq]; rfl

/-- **Main Layer-2 Causal KPN Refinement (Unbounded Service Spec, Native Graphiti `⊑`):**
    Derived in 1 line by composing `pipe_adder_kpn_refines_bounded` with `downliftRV_KPN_monotone`! -/
theorem pipe_adder_kpn_refines_service :
    pipe_adder_kpn ⊑ downliftRV_KPN adderServiceSpec :=
  Module.refines_transitive (downliftRV_KPN adderBoundedSpec)
    pipe_adder_kpn_refines_bounded
    (downliftRV_KPN_monotone adderBoundedSpec_refines_service)

/-! ### Bridge 1: Connecting Layer-2 KPN Traces of `pipe_adder_kpn` to Layer-1 `pipe_adder` -/

private theorem pipe_kpn_in_getIO_1 :
    pipe_adder_kpn.inputs.getIO (rvValidPort ↑"in") =
      ⟨BitVec 1, fun st v st' => st' = { st with inValidQ := st.inValidQ ++ [v] }⟩ := rfl
private theorem pipe_kpn_in_getIO_2 :
    pipe_adder_kpn.inputs.getIO (rvDataPort ↑"in") =
      ⟨BitVec 8 × BitVec 8, fun st v st' => st' = { st with inDataQ := st.inDataQ ++ [v] }⟩ := rfl
private theorem pipe_kpn_in_getIO_3 :
    pipe_adder_kpn.inputs.getIO (rvReadyPort ↑"out") =
      ⟨BitVec 1, fun st v st' => st' = { st with outReadyQ := st.outReadyQ ++ [v] }⟩ := rfl
private theorem pipe_kpn_in_getIO_none {p : InternalPort String}
    (h1 : p ≠ rvValidPort ↑"in") (h2 : p ≠ rvDataPort ↑"in") (h3 : p ≠ rvReadyPort ↑"out") :
    pipe_adder_kpn.inputs.getIO p = ⟨PUnit, fun _ _ _ => False⟩ := by
  have hb1 : (rvValidPort ↑"in" == p) = false := beq_false_of_ne (Ne.symm h1)
  have hb2 : (rvDataPort ↑"in" == p) = false := beq_false_of_ne (Ne.symm h2)
  have hb3 : (rvReadyPort ↑"out" == p) = false := beq_false_of_ne (Ne.symm h3)
  simp [PortMap.getIO, pipe_adder_kpn, List.toAssocList, AssocList.find?, hb1, hb2, hb3, -AssocList.find?_eq]

private theorem pipe_kpn_out_getIO_1 :
    pipe_adder_kpn.outputs.getIO (rvReadyPort ↑"in") =
      ⟨BitVec 1, fun st v st' => ∃ rest, st.inReadyQ = v :: rest ∧ st' = { st with inReadyQ := rest }⟩ := rfl
private theorem pipe_kpn_out_getIO_2 :
    pipe_adder_kpn.outputs.getIO (rvValidPort ↑"out") =
      ⟨BitVec 1, fun st v st' => ∃ rest, st.outValidQ = v :: rest ∧ st' = { st with outValidQ := rest }⟩ := rfl
private theorem pipe_kpn_out_getIO_3 :
    pipe_adder_kpn.outputs.getIO (rvDataPort ↑"out") =
      ⟨BitVec 8, fun st v st' => ∃ rest, st.outDataQ = v :: rest ∧ st' = { st with outDataQ := rest }⟩ := rfl
private theorem pipe_kpn_out_getIO_none {p : InternalPort String}
    (h1 : p ≠ rvReadyPort ↑"in") (h2 : p ≠ rvValidPort ↑"out") (h3 : p ≠ rvDataPort ↑"out") :
    pipe_adder_kpn.outputs.getIO p = ⟨PUnit, fun _ _ _ => False⟩ := by
  have hb1 : (rvReadyPort ↑"in" == p) = false := beq_false_of_ne (Ne.symm h1)
  have hb2 : (rvValidPort ↑"out" == p) = false := beq_false_of_ne (Ne.symm h2)
  have hb3 : (rvDataPort ↑"out" == p) = false := beq_false_of_ne (Ne.symm h3)
  simp [PortMap.getIO, pipe_adder_kpn, List.toAssocList, AssocList.find?, hb1, hb2, hb3, -AssocList.find?_eq]

private theorem pipe_adder_kpn_trace_ind (inV outR : BVSignal 1) (inA inB : BVSignal 8)
    {tr : Trace String} {st st' : Module.State String PipeAdderKPNState}
    (hstar : @star _ _ (Module.state_transition pipe_adder_kpn) st tr st')
    (hmod : st.module = pipe_adder_kpn) :
    ∀ {k : Nat} {hInR hOutV : List (BitVec 1)} {hOutD : List (BitVec 8)},
      st.state.regs = pipeRegsRollout inV outR inA inB k →
      hOutV ++ st.state.outValidQ =
        (List.range (k + if st.state.outOffered then 1 else 0)).map
          (fun t => (pipeRegsRollout inV outR inA inB t).s2v) →
      hOutD ++ st.state.outDataQ  =
        (List.range (k + if st.state.outOffered then 1 else 0)).map
          (fun t => (pipeRegsRollout inV outR inA inB t).s2y) →
      hInR  ++ st.state.inReadyQ  =
        (List.range (k + if st.state.inROffered.isSome then 1 else 0)).map
          (fun t => pipeInReady (pipeRegsRollout inV outR inA inB t) (outR t)) →
      (∀ or_, st.state.inROffered = some or_ → or_ = outR k) →
      (∀ (j : Nat) (hj : j < st.state.inValidQ.length),  st.state.inValidQ[j]  = inV (k + j)) →
      (∀ (j : Nat) (hj : j < st.state.inDataQ.length),   st.state.inDataQ[j]   = (inA (k + j), inB (k + j))) →
      (∀ (j : Nat) (hj : j < st.state.outReadyQ.length), st.state.outReadyQ[j] = outR (k + j)) →
      ∀ {trInV trOutR trInR trOutV : List (BitVec 1)}
        {trInD : List (BitVec 8 × BitVec 8)} {trOutD : List (BitVec 8)},
        traceInputs  (rvValidPort ↑"in")  tr trInV →
        traceInputs  (rvDataPort  ↑"in")  tr trInD →
        traceInputs  (rvReadyPort ↑"out") tr trOutR →
        traceOutputs (rvReadyPort ↑"in")  tr trInR →
        traceOutputs (rvValidPort ↑"out") tr trOutV →
        traceOutputs (rvDataPort  ↑"out") tr trOutD →
        (∀ (j : Nat) (hj : j < trInV.length),  trInV[j]  = inV (k + st.state.inValidQ.length + j)) →
        (∀ (j : Nat) (hj : j < trInD.length),  trInD[j]  = (inA (k + st.state.inDataQ.length + j),
                                                            inB (k + st.state.inDataQ.length + j))) →
        (∀ (j : Nat) (hj : j < trOutR.length), trOutR[j] = outR (k + st.state.outReadyQ.length + j)) →
        PrefixOf (hInR  ++ trInR)  (fun t => pipeInReady (pipeRegsRollout inV outR inA inB t) (outR t)) ∧
        PrefixOf (hOutV ++ trOutV) (fun t => (pipeRegsRollout inV outR inA inB t).s2v) ∧
        PrefixOf (hOutD ++ trOutD) (fun t => (pipeRegsRollout inV outR inA inB t).s2y) := by
  induction hstar with
  | refl s =>
    intro k hInR hOutV hOutD _ hOV hOD hIR _ _ _ _ trInV trOutR trInR trOutV trInD trOutD
      h1 h2 h3 h4 h5 h6 _ _ _
    simp [traceInputs, traceOutputs] at h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h5 h6
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hi' : i < (hInR ++ s.state.inReadyQ).length := by grind
      have hEq : (hInR ++ [])[i]'hi = (hInR ++ s.state.inReadyQ)[i]'hi' := by grind
      rw [hEq]; simp [hIR]
    · intro i hi
      have hi' : i < (hOutV ++ s.state.outValidQ).length := by grind
      have hEq : (hOutV ++ [])[i]'hi = (hOutV ++ s.state.outValidQ)[i]'hi' := by grind
      rw [hEq]; simp [hOV]
    · intro i hi
      have hi' : i < (hOutD ++ s.state.outDataQ).length := by grind
      have hEq : (hOutD ++ [])[i]'hi = (hOutD ++ s.state.outDataQ)[i]'hi' := by grind
      rw [hEq]; simp [hOD]
  | step s1 s2 s3 e1 e2 hstep hrest ih =>
    intro k hInR hOutV hOutD hRegs hOV hOD hIR hIO hQIV hQID hQOR
      trInV trOutR trInR trOutV trInD trOutD h1 h2 h3 h4 h5 h6 hTIV hTID hTOR
    obtain ⟨s1_st, s1_mod⟩ := s1
    dsimp at hmod hRegs hOV hOD hIR hIO hQIV hQID hQOR hTIV hTID hTOR
    subst hmod
    have hmod2 : s2.module = pipe_adder_kpn := Module.step_preserve_mod _ hstep
    cases hstep with
    | @input ident s2' v v' hrule hv' =>
      by_cases hp1 : ident = rvValidPort ↑"in"
      · subst hp1
        have hget : ({ state := s1_st, module := pipe_adder_kpn } : Module.State String PipeAdderKPNState).module.inputs.getIO (rvValidPort ↑"in") = _ := pipe_kpn_in_getIO_1
        revert v hrule hv'; rw [hget]; intro v hrule hv'; dsimp at hrule; subst hv' hrule
        have hne12 : rvValidPort (↑"in" : InternalPort String) ≠ rvDataPort ↑"in" := by decide
        have hne13 : rvValidPort (↑"in" : InternalPort String) ≠ rvReadyPort ↑"out" := by decide
        simp [traceInputs, traceOutputs, hne12, hne13] at h1 h2 h3 h4 h5 h6
        obtain ⟨trInV', rfl, h1'⟩ := h1
        have hQIV' : ∀ (j : Nat) (hj : j < (s1_st.inValidQ ++ [v]).length), (s1_st.inValidQ ++ [v])[j] = inV (k + j) := by
          intro j hj; by_cases hlt : j < s1_st.inValidQ.length
          · rw [List.getElem_append_left hlt]; apply hQIV j hlt
          · have hjEq : j = s1_st.inValidQ.length := by simp at hj; omega
            subst hjEq; rw [List.getElem_append_right (Nat.le_refl _)]
            have h0 := hTIV 0 (by simp)
            simpa only [Nat.sub_self, List.getElem_singleton, List.getElem_cons_zero, Nat.add_zero] using h0
        have hTIV' : ∀ (j : Nat) (hj : j < trInV'.length), trInV'[j] = inV (k + (s1_st.inValidQ ++ [v]).length + j) := by
          intro j hj; have h0 := hTIV (j + 1) (by simp; omega)
          have heq : k + (s1_st.inValidQ ++ [v]).length + j = k + s1_st.inValidQ.length + (j + 1) := by simp; omega
          rw [heq]; simpa only [List.getElem_cons_succ] using h0
        apply ih hmod2 hRegs hOV hOD hIR hIO hQIV' hQID hQOR h1' h2 h3 h4 h5 h6 hTIV' hTID hTOR
      · by_cases hp2 : ident = rvDataPort ↑"in"
        · subst hp2
          have hget : ({ state := s1_st, module := pipe_adder_kpn } : Module.State String PipeAdderKPNState).module.inputs.getIO (rvDataPort ↑"in") = _ := pipe_kpn_in_getIO_2
          revert v hrule hv'; rw [hget]; intro v hrule hv'; dsimp at hrule; subst hv' hrule
          have hne21 : rvDataPort (↑"in" : InternalPort String) ≠ rvValidPort ↑"in" := by decide
          have hne23 : rvDataPort (↑"in" : InternalPort String) ≠ rvReadyPort ↑"out" := by decide
          simp [traceInputs, traceOutputs, hne21, hne23] at h1 h2 h3 h4 h5 h6
          obtain ⟨trInD', rfl, h2'⟩ := h2
          have hQID' : ∀ (j : Nat) (hj : j < (s1_st.inDataQ ++ [v]).length), (s1_st.inDataQ ++ [v])[j] = (inA (k + j), inB (k + j)) := by
            intro j hj; by_cases hlt : j < s1_st.inDataQ.length
            · rw [List.getElem_append_left hlt]; apply hQID j hlt
            · have hjEq : j = s1_st.inDataQ.length := by simp at hj; omega
              subst hjEq; rw [List.getElem_append_right (Nat.le_refl _)]
              have h0 := hTID 0 (by simp)
              simpa only [Nat.sub_self, List.getElem_singleton, List.getElem_cons_zero, Nat.add_zero] using h0
          have hTID' : ∀ (j : Nat) (hj : j < trInD'.length), trInD'[j] = (inA (k + (s1_st.inDataQ ++ [v]).length + j), inB (k + (s1_st.inDataQ ++ [v]).length + j)) := by
            intro j hj; have h0 := hTID (j + 1) (by simp; omega)
            have heq : k + (s1_st.inDataQ ++ [v]).length + j = k + s1_st.inDataQ.length + (j + 1) := by simp; omega
            rw [heq]; simpa only [List.getElem_cons_succ] using h0
          apply ih hmod2 hRegs hOV hOD hIR hIO hQIV hQID' hQOR h1 h2' h3 h4 h5 h6 hTIV hTID' hTOR
        · by_cases hp3 : ident = rvReadyPort ↑"out"
          · subst hp3
            have hget : ({ state := s1_st, module := pipe_adder_kpn } : Module.State String PipeAdderKPNState).module.inputs.getIO (rvReadyPort ↑"out") = _ := pipe_kpn_in_getIO_3
            revert v hrule hv'; rw [hget]; intro v hrule hv'; dsimp at hrule; subst hv' hrule
            have hne31 : rvReadyPort (↑"out" : InternalPort String) ≠ rvValidPort ↑"in" := by decide
            have hne32 : rvReadyPort (↑"out" : InternalPort String) ≠ rvDataPort ↑"in" := by decide
            simp [traceInputs, traceOutputs, hne31, hne32] at h1 h2 h3 h4 h5 h6
            obtain ⟨trOutR', rfl, h3'⟩ := h3
            have hQOR' : ∀ (j : Nat) (hj : j < (s1_st.outReadyQ ++ [v]).length), (s1_st.outReadyQ ++ [v])[j] = outR (k + j) := by
              intro j hj; by_cases hlt : j < s1_st.outReadyQ.length
              · rw [List.getElem_append_left hlt]; apply hQOR j hlt
              · have hjEq : j = s1_st.outReadyQ.length := by simp at hj; omega
                subst hjEq; rw [List.getElem_append_right (Nat.le_refl _)]
                have h0 := hTOR 0 (by simp)
                simpa only [Nat.sub_self, List.getElem_singleton, List.getElem_cons_zero, Nat.add_zero] using h0
            have hTOR' : ∀ (j : Nat) (hj : j < trOutR'.length), trOutR'[j] = outR (k + (s1_st.outReadyQ ++ [v]).length + j) := by
              intro j hj; have h0 := hTOR (j + 1) (by simp; omega)
              have heq : k + (s1_st.outReadyQ ++ [v]).length + j = k + s1_st.outReadyQ.length + (j + 1) := by simp; omega
              rw [heq]; simpa only [List.getElem_cons_succ] using h0
            apply ih hmod2 hRegs hOV hOD hIR hIO hQIV hQID hQOR' h1 h2 h3' h4 h5 h6 hTIV hTID hTOR'
          · exfalso
            have hget : ({ state := s1_st, module := pipe_adder_kpn } : Module.State String PipeAdderKPNState).module.inputs.getIO ident = _ :=
              pipe_kpn_in_getIO_none hp1 hp2 hp3
            clear hv'; revert v hrule; rw [hget]; simp
    | @output ident s2' v v' hrule hv' =>
      by_cases hp1 : ident = rvReadyPort ↑"in"
      · subst hp1
        have hget : ({ state := s1_st, module := pipe_adder_kpn } : Module.State String PipeAdderKPNState).module.outputs.getIO (rvReadyPort ↑"in") = _ := pipe_kpn_out_getIO_1
        revert v hrule hv'; rw [hget]; intro v hrule hv'; dsimp at hrule
        obtain ⟨rest, hq, rfl⟩ := hrule; subst hv'
        have hne12 : rvReadyPort (↑"in" : InternalPort String) ≠ rvValidPort ↑"out" := by decide
        have hne13 : rvReadyPort (↑"in" : InternalPort String) ≠ rvDataPort ↑"out" := by decide
        simp [traceInputs, traceOutputs, hne12, hne13] at h1 h2 h3 h4 h5 h6
        obtain ⟨trInR', rfl, h4'⟩ := h4
        rw [hq] at hIR
        have hIR' : (hInR ++ [v]) ++ rest =
            (List.range (k + if s1_st.inROffered.isSome then 1 else 0)).map
              (fun t => pipeInReady (pipeRegsRollout inV outR inA inB t) (outR t)) := by
          simpa [List.append_assoc] using hIR
        simpa [List.append_assoc] using
          ih hmod2 hRegs hOV hOD hIR' hIO hQIV hQID hQOR h1 h2 h3 h4' h5 h6 hTIV hTID hTOR
      · by_cases hp2 : ident = rvValidPort ↑"out"
        · subst hp2
          have hget : ({ state := s1_st, module := pipe_adder_kpn } : Module.State String PipeAdderKPNState).module.outputs.getIO (rvValidPort ↑"out") = _ := pipe_kpn_out_getIO_2
          revert v hrule hv'; rw [hget]; intro v hrule hv'; dsimp at hrule
          obtain ⟨rest, hq, rfl⟩ := hrule; subst hv'
          have hne21 : rvValidPort (↑"out" : InternalPort String) ≠ rvReadyPort ↑"in" := by decide
          have hne23 : rvValidPort (↑"out" : InternalPort String) ≠ rvDataPort ↑"out" := by decide
          simp [traceInputs, traceOutputs, hne21, hne23] at h1 h2 h3 h4 h5 h6
          obtain ⟨trOutV', rfl, h5'⟩ := h5
          rw [hq] at hOV
          have hOV' : (hOutV ++ [v]) ++ rest =
              (List.range (k + if s1_st.outOffered then 1 else 0)).map
                (fun t => (pipeRegsRollout inV outR inA inB t).s2v) := by
            simpa [List.append_assoc] using hOV
          simpa [List.append_assoc] using
            ih hmod2 hRegs hOV' hOD hIR hIO hQIV hQID hQOR h1 h2 h3 h4 h5' h6 hTIV hTID hTOR
        · by_cases hp3 : ident = rvDataPort ↑"out"
          · subst hp3
            have hget : ({ state := s1_st, module := pipe_adder_kpn } : Module.State String PipeAdderKPNState).module.outputs.getIO (rvDataPort ↑"out") = _ := pipe_kpn_out_getIO_3
            revert v hrule hv'; rw [hget]; intro v hrule hv'; dsimp at hrule
            obtain ⟨rest, hq, rfl⟩ := hrule; subst hv'
            have hne31 : rvDataPort (↑"out" : InternalPort String) ≠ rvReadyPort ↑"in" := by decide
            have hne32 : rvDataPort (↑"out" : InternalPort String) ≠ rvValidPort ↑"out" := by decide
            simp [traceInputs, traceOutputs, hne31, hne32] at h1 h2 h3 h4 h5 h6
            obtain ⟨trOutD', rfl, h6'⟩ := h6
            rw [hq] at hOD
            have hOD' : (hOutD ++ [v]) ++ rest =
                (List.range (k + if s1_st.outOffered then 1 else 0)).map
                  (fun t => (pipeRegsRollout inV outR inA inB t).s2y) := by
              simpa [List.append_assoc] using hOD
            simpa [List.append_assoc] using
              ih hmod2 hRegs hOV hOD' hIR hIO hQIV hQID hQOR h1 h2 h3 h4 h5 h6' hTIV hTID hTOR
          · exfalso
            have hget : ({ state := s1_st, module := pipe_adder_kpn } : Module.State String PipeAdderKPNState).module.outputs.getIO ident = _ :=
              pipe_kpn_out_getIO_none hp1 hp2 hp3
            clear hv'; revert v hrule; rw [hget]; simp
    | @internal r s2' hr hrule =>
      simp only [pipe_adder_kpn, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · -- `pipeKpnOfferOut`
        obtain ⟨hOO, rfl⟩ := hrule
        dsimp at hOO
        simp only [hOO, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hOV hOD
        have hOV' : hOutV ++ (s1_st.outValidQ ++ [s1_st.regs.s2v]) =
            (List.range (k + 1)).map (fun t => (pipeRegsRollout inV outR inA inB t).s2v) := by
          simp only [← List.append_assoc, hOV, List.range_succ, List.map_append, List.map_singleton, hRegs]
        have hOD' : hOutD ++ (s1_st.outDataQ ++ [s1_st.regs.s2y]) =
            (List.range (k + 1)).map (fun t => (pipeRegsRollout inV outR inA inB t).s2y) := by
          simp only [← List.append_assoc, hOD, List.range_succ, List.map_append, List.map_singleton, hRegs]
        apply ih hmod2 hRegs hOV' hOD' hIR hIO hQIV hQID hQOR h1 h2 h3 h4 h5 h6 hTIV hTID hTOR
      · -- `pipeKpnOfferInReady`
        obtain ⟨hIONone, or_, rest, hqOR, rfl⟩ := hrule
        dsimp at hIONone hqOR
        simp only [hIONone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hIR
        have hor : or_ = outR k := by
          have h0 := hQOR 0 (by rw [hqOR]; simp)
          simpa [hqOR] using h0
        have hIR' : hInR ++ (s1_st.inReadyQ ++ [pipeInReady s1_st.regs or_]) =
            (List.range (k + 1)).map (fun t => pipeInReady (pipeRegsRollout inV outR inA inB t) (outR t)) := by
          simp only [← List.append_assoc, hIR, List.range_succ, List.map_append, List.map_singleton, hRegs, hor]
        have hIO' : ∀ o, some or_ = some o → o = outR k := by
          intro o heq; cases heq; assumption
        apply ih hmod2 hRegs hOV hOD hIR' hIO' hQIV hQID hQOR h1 h2 h3 h4 h5 h6 hTIV hTID hTOR
      · -- `pipeKpnCommit`
        obtain ⟨hOO, or_, iv, a, b, ivR, idR, orR, hIOEq, hqIV, hqID, hqOR, rfl⟩ := hrule
        dsimp at hOO hIOEq hqIV hqID hqOR
        have hiv : iv = inV k := by
          have h0 := hQIV 0 (by rw [hqIV]; simp); simpa [hqIV] using h0
        have hab : (a, b) = (inA k, inB k) := by
          have h0 := hQID 0 (by rw [hqID]; simp); simpa [hqID] using h0
        have ha : a = inA k := congrArg Prod.fst hab
        have hb : b = inB k := congrArg Prod.snd hab
        have hor : or_ = outR k := hIO or_ hIOEq
        have hRegs' : pipeRegsStep s1_st.regs iv a b or_ = pipeRegsRollout inV outR inA inB (k + 1) := by
          simp [pipeRegsRollout, hRegs, hiv, ha, hb, hor]
        have hOV' : hOutV ++ s1_st.outValidQ =
            (List.range (k + 1 + 0)).map (fun t => (pipeRegsRollout inV outR inA inB t).s2v) := by
          simpa [hOO] using hOV
        have hOD' : hOutD ++ s1_st.outDataQ =
            (List.range (k + 1 + 0)).map (fun t => (pipeRegsRollout inV outR inA inB t).s2y) := by
          simpa [hOO] using hOD
        have hIR' : hInR ++ s1_st.inReadyQ =
            (List.range (k + 1 + 0)).map (fun t => pipeInReady (pipeRegsRollout inV outR inA inB t) (outR t)) := by
          simpa [hIOEq] using hIR
        have hQIV' : ∀ (j : Nat) (hj : j < ivR.length), ivR[j] = inV (k + 1 + j) := by
          intro j hj; have hj' := hQIV (j + 1) (by rw [hqIV]; simp; omega)
          have heq : k + (j + 1) = k + 1 + j := by omega
          simp only [hqIV, List.getElem_cons_succ] at hj'; rw [← heq]; assumption
        have hQID' : ∀ (j : Nat) (hj : j < idR.length), idR[j] = (inA (k + 1 + j), inB (k + 1 + j)) := by
          intro j hj; have hj' := hQID (j + 1) (by rw [hqID]; simp; omega)
          have heq : k + (j + 1) = k + 1 + j := by omega
          simp only [hqID, List.getElem_cons_succ] at hj'; rw [← heq]; assumption
        have hQOR' : ∀ (j : Nat) (hj : j < orR.length), orR[j] = outR (k + 1 + j) := by
          intro j hj; have hj' := hQOR (j + 1) (by rw [hqOR]; simp; omega)
          have heq : k + (j + 1) = k + 1 + j := by omega
          simp only [hqOR, List.getElem_cons_succ] at hj'; rw [← heq]; assumption
        have hTIV' : ∀ (j : Nat) (hj : j < trInV.length), trInV[j] = inV (k + 1 + ivR.length + j) := by
          intro j hj; have h0 := hTIV j hj
          have hlen : s1_st.inValidQ.length = ivR.length + 1 := by rw [hqIV]; simp
          have heq : k + 1 + ivR.length + j = k + s1_st.inValidQ.length + j := by omega
          rw [heq]; assumption
        have hTID' : ∀ (j : Nat) (hj : j < trInD.length),
            trInD[j] = (inA (k + 1 + idR.length + j), inB (k + 1 + idR.length + j)) := by
          intro j hj; have h0 := hTID j hj
          have hlen : s1_st.inDataQ.length = idR.length + 1 := by rw [hqID]; simp
          have heq : k + 1 + idR.length + j = k + s1_st.inDataQ.length + j := by omega
          rw [heq]; assumption
        have hTOR' : ∀ (j : Nat) (hj : j < trOutR.length), trOutR[j] = outR (k + 1 + orR.length + j) := by
          intro j hj; have h0 := hTOR j hj
          have hlen : s1_st.outReadyQ.length = orR.length + 1 := by rw [hqOR]; simp
          have heq : k + 1 + orR.length + j = k + s1_st.outReadyQ.length + j := by omega
          rw [heq]; assumption
        apply ih hmod2 hRegs' hOV' hOD' hIR' (by simp) hQIV' hQID' hQOR'
          h1 h2 h3 h4 h5 h6 hTIV' hTID' hTOR'

/-- **Bridge 1 Theorem (`pipe_adder_kpn` → Layer-1 `pipe_adder`):**
    For ANY finite KPN execution of `pipe_adder_kpn` whose received input token histories
    `(trInV, trInD, trOutR)` are prefixes of Layer-1 signals `(inV, (inA, inB), outR)`,
    the emitted KPN output histories `(trInR, trOutV, trOutD)` are exact cycle-by-cycle prefixes
    of the real Yosys RTLIL circuit `pipe_adder` (witnessed by `pipe_adder_exec`, satisfying
    `pipe_adder.valid`)! -/
theorem pipe_adder_kpn_trace_sound (clk inV outR : BVSignal 1) (inA inB : BVSignal 8)
    {tr : Trace String} {st st' : Module.State String PipeAdderKPNState}
    (hinit : (Module.state_transition pipe_adder_kpn).init st)
    (hstar : @star _ _ (Module.state_transition pipe_adder_kpn) st tr st')
    {trInV trOutR trInR trOutV : List (BitVec 1)}
    {trInD : List (BitVec 8 × BitVec 8)} {trOutD : List (BitVec 8)}
    (hInV  : traceInputs  (rvValidPort ↑"in")  tr trInV)
    (hInD  : traceInputs  (rvDataPort  ↑"in")  tr trInD)
    (hOutR : traceInputs  (rvReadyPort ↑"out") tr trOutR)
    (hInR  : traceOutputs (rvReadyPort ↑"in")  tr trInR)
    (hOutV : traceOutputs (rvValidPort ↑"out") tr trOutV)
    (hOutD : traceOutputs (rvDataPort  ↑"out") tr trOutD)
    (hMatchInV  : PrefixOf trInV  inV)
    (hMatchInD  : PrefixOf trInD  (fun t => (inA t, inB t)))
    (hMatchOutR : PrefixOf trOutR outR) :
    let env := pipe_adder_exec clk inV outR inA inB
    pipe_adder.valid env ∧
    PrefixOf trInR  (pipe_adder.portSig env "in_ready"  1) ∧
    PrefixOf trOutV (pipe_adder.portSig env "out_valid" 1) ∧
    PrefixOf trOutD (pipe_adder.portSig env "out_y"     8) := by
  obtain ⟨⟨hRegs, hQIV, hQID, hQOR, hQIR, hQOV, hQOD, hOO, hIO⟩, hmod⟩ := hinit
  have hExec := pipe_adder_exec_valid clk inV outR inA inB
  have hPref := pipe_adder_kpn_trace_ind inV outR inA inB hstar hmod (k := 0)
    (hInR := []) (hOutV := []) (hOutD := [])
    (by simp [hRegs, pipeRegsRollout]) (by simp [hQOV, hOO]) (by simp [hQOD, hOO])
    (by simp [hQIR, hIO]) (by simp [hIO]) (by simp [hQIV]) (by simp [hQID]) (by simp [hQOR])
    hInV hInD hOutR hInR hOutV hOutD
    (by simpa [PrefixOf, hQIV] using hMatchInV)
    (by simpa [PrefixOf, hQID] using hMatchInD)
    (by simpa [PrefixOf, hQOR] using hMatchOutR)
  refine ⟨hExec.1, ?_, ?_, ?_⟩
  · simpa [hExec.2.2.2.2.2.2.1] using hPref.1
  · simpa [hExec.2.2.2.2.2.2.2.1] using hPref.2.1
  · simpa [hExec.2.2.2.2.2.2.2.2] using hPref.2.2

/-! ## Part 8: JSON Round-Trip Re-Export & Axiom Audit -/

-- Verify both original (with explicit `netnames`) and optimized netlists round-trip cleanly.
#guard parseYosysModule pipe_adder.toJsonString "pipe_adder" == .ok pipe_adder
#guard parseYosysModule pipe_adder_opt.toJsonString "pipe_adder" == .ok pipe_adder_opt

#print axioms pipe_adder_reactive
#print axioms pipe_adder_opt_reactive
#print axioms pipe_adder_opt_eq
#print axioms pipe_adder_opt_equiv
#print axioms pipe_adder_refines_bounded_rv
#print axioms pipe_adder_refines_service_rv
#print axioms pipe_adder_opt_refines_service_rv
#print axioms pipe_adder_opt_composed_refines
#print axioms pipe_adder_kpn_refines_bounded
#print axioms pipe_adder_kpn_refines_service
#print axioms pipe_adder_kpn_trace_sound

end Graphiti.RTLIL.PipeAdderExample
