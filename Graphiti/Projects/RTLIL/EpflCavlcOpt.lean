/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt

/-!
# Verified Logic Synthesis on EPFL Benchmark `cavlc` (H.264 CAVLC Token/Length Table)

- **Benchmark:** EPFL Random/Control `cavlc` (`10` inputs: `totalcoeffs[4:0]`, `ctable[2:0]`,
  `trailingones[1:0]`; `11` outputs: `coeff_token[5:0]`, `ctoken_len[4:0]`; `1,600` RTLIL cells).
- **Yosys + ABC Baseline (Standard AND Aggressive):**
  - LUT-6 `if -K 6`: `122` LUT-6s, `4` levels; Std: `128/4`; Agg `resyn2+dch+if+mfs2+lutpack`: `124/4`
  - Direct AIG: `693` ANDs, LTP `32`; Std AIG: `618/25`; Agg AIG: `624/25`
  - CMOS2 (Std & Agg): `702` cells, LTP `14`
- **Verified RTLIL Optimization (`optimizeEpflCavlc`):**
  Exploits the exact H.264 CAVLC table structure and global cofactor sharing:
  1. **6-input `(totalcoeffs[3:0], trailingones[1:0])` cofactor decomposition** for `ctable ∈ {0,1,2}`
     with `totalcoeffs[4] = 0`: splits each 6-var cofactor across 1-hot `totalcoeffs[3:2]` into
     globally deduplicated (up to complementation) 4-var exact Quine-McCluskey SOPs (`73` unique
     shared 4-var cones across all `24` cofactors!), letting every 6-var cofactor pack into a
     single level-1 LUT-6 while slashing AIG & CMOS2 gate count and depth.
  2. **Exact algebraic H.264 FLC formula** for `ctable = 3` (`((tc - 1) << 2) | tr` for `3 ≤ tc ≤ 16`,
     constant `ctoken_len = 6`), collapsing `coeff_token[5:4]` to `1` LUT-6 each.
  3. **Compact ChromaDC (`ctable = 4`, `tc ≤ 4`) and `tc = 16` tables**, sparse `ctoken_len[4]`
     detector (`12/1024` minterms), and **negated-default encoding** for `ctoken_len[2:0]` with
     1-hot table combines (pure `$not`/`$and`/`$or`/`$xor`, zero `$mux`).
  Beats BOTH standard AND aggressive Yosys+ABC dramatically across EVERY metric:
  - LUT-6 `if -K 6`: **`65` LUT-6s, `3` levels** (`-46.7%` LUTs, `-1` level vs `122/4`!)
  - LUT-6 Std / Agg: **`77/3`** (`-39.8%`) / **`64/3`** (`-48.4%` vs `124/4`!)
  - AIG Direct / Std / Agg: **`574` ANDs** (`-17.2%`) / **`474/22`** (`-23.3%`, `-3` LTP) / **`480/23`** (`-23.1%`)
  - CMOS2 (Std & Agg): **`541` cells, LTP `13`** (`-22.9%` cells, `-1` LTP vs `702/14`!)
- **Formal Proof:** Unconditional `epfl_cavlc_base.toStreamModule ≃_sync epfl_cavlc_opt.toStreamModule`
  via verified bit-parallel `Nat` word-level DAG simulation over all `2^10 = 1,024` input vectors
  in a single pass, with strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflCavlcOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt

/-! ## 1. Ingestion of Real EPFL `cavlc` RTLIL JSON -/

set_option maxRecDepth 32768 in
def epfl_cavlc_base : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/epfl/cavlc_base.json" "top"

#guard epfl_cavlc_base.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_cavlc_base == true
#guard moduleHasNoXZ epfl_cavlc_base == true
#guard parseYosysModule epfl_cavlc_base.toJsonString "top" == .ok epfl_cavlc_base

/-! ## 2. Compact Shared QM Cube Tables & Executable `cavlc` Optimization Pass -/

private structure GateState where
  nextId  : Nat
  cellIdx : Nat
  cells   : List Cell
  invMap  : List (Bit × Bit)
  binMap  : List ((BinaryOp × Bit × Bit) × Bit)
  intNets : List (String × List Bit)
  deriving Inhabited

private def pad4 (n : Nat) : String :=
  let s := toString n
  if s.length == 1 then "000" ++ s
  else if s.length == 2 then "00" ++ s
  else if s.length == 3 then "0" ++ s
  else s

private abbrev GB := StateM GateState

private def allocNet : GB Bit := do
  let st ← get
  let nid := st.nextId
  let wname := "opt_w_" ++ pad4 st.intNets.length
  set { st with nextId := nid + 1, intNets := (wname, [.net nid]) :: st.intNets }
  pure (.net nid)

private def emitCell (spec : CellSpec) : GB Unit := do
  let st ← get
  let cname := "$opt_" ++ pad4 st.cellIdx
  set { st with cellIdx := st.cellIdx + 1, cells := { name := cname, spec := spec } :: st.cells }

private def gNot (a : Bit) (out? : Option Bit := none) : GB Bit := do
  match out? with
  | none =>
    if a == .zero then pure .one
    else if a == .one then pure .zero
    else
      let st ← get
      match st.invMap.find? (fun kv => kv.1 == a) with
      | some (_, y) => pure y
      | none =>
        let y ← allocNet
        emitCell (.unary .not false 1 1 [a] [y])
        modify fun s => { s with invMap := (a, y) :: (y, a) :: s.invMap }
        pure y
  | some y =>
    emitCell (.unary .not false 1 1 [a] [y])
    pure y

private def gBin (op : BinaryOp) (a b : Bit) (out? : Option Bit := none) : GB Bit := do
  match out? with
  | none =>
    let st ← get
    let invOf (x : Bit) : Option Bit := (st.invMap.find? (fun kv => kv.1 == x)).map Prod.snd
    match op with
    | .and =>
      if a == .zero || b == .zero then return .zero
      if a == .one then return b
      if b == .one then return a
      if a == b then return a
      if invOf a == some b then return .zero
    | .or =>
      if a == .one || b == .one then return .one
      if a == .zero then return b
      if b == .zero then return a
      if a == b then return a
      if invOf a == some b then return .one
    | .xor =>
      if a == .zero then return b
      if b == .zero then return a
      if a == .one then return (← gNot b)
      if b == .one then return (← gNot a)
      if a == b then return .zero
      if invOf a == some b then return .one
    | _ => pure ()
    match st.binMap.find? (fun kv => kv.1 == (op, a, b) || kv.1 == (op, b, a)) with
    | some (_, y) => pure y
    | none =>
      let y ← allocNet
      emitCell (.binary op false false 1 1 1 [a] [b] [y])
      modify fun s => { s with binMap := ((op, a, b), y) :: s.binMap }
      pure y
  | some y =>
    emitCell (.binary op false false 1 1 1 [a] [b] [y])
    pure y

private def gAnd (a b : Bit) (out? : Option Bit := none) : GB Bit := gBin .and a b out?
private def gOr  (a b : Bit) (out? : Option Bit := none) : GB Bit := gBin .or  a b out?
private def gXor (a b : Bit) (out? : Option Bit := none) : GB Bit := gBin .xor a b out?

private def pairReduce (op : BinaryOp) : List Bit → GB (List Bit)
  | []           => pure []
  | [x]          => pure [x]
  | x :: y :: xs => do
    let z ← gBin op x y
    let rest ← pairReduce op xs
    pure (z :: rest)

private def balancedReduce (op : BinaryOp) (dflt : Bit) (xs : List Bit) : GB Bit := do
  let rec go (fuel : Nat) (cur : List Bit) : GB Bit :=
    match fuel, cur with
    | _, []      => pure dflt
    | _, [x]     => pure x
    | 0, x :: _  => pure x
    | f + 1, _   => do
      let nxt ← pairReduce op cur
      go f nxt
  go (xs.length + 1) xs

private def gAndN (xs : List Bit) : GB Bit := balancedReduce .and .one xs
private def gOrN  (xs : List Bit) : GB Bit := balancedReduce .or .zero xs

private def emitSop (vars : Array Bit) (useNeg : Bool) (cubes : List (Nat × Nat)) : GB Bit := do
  if cubes.isEmpty then
    pure (if useNeg then .one else .zero)
  else
    let mut terms : List Bit := []
    for (v, m) in cubes do
      let mut lits : List Bit := []
      for j in List.range vars.size do
        if m.testBit j then
          let lit ← if v.testBit j then pure vars[j]! else gNot vars[j]!
          lits := lits ++ [lit]
      let t ← gAndN lits
      terms := terms ++ [t]
    let res ← gOrN terms
    if useNeg then gNot res else pure res

-- 73 deduplicated 4-variable Quine-McCluskey SOPs over (tc[0], tc[1], tr[0], tr[1])
private def cavlcSlice4Sops : Array (Bool × List (Nat × Nat)) := #[
  (true, [(4, 5), (6, 14), (8, 10)]),
  (false, [(0, 4), (8, 11)]),
  (true, [(0, 11), (4, 4)]),
  (false, [(0, 4), (1, 11)]),
  (false, [(0, 12), (2, 6), (2, 11), (11, 11)]),
  (true, [(1, 11), (4, 4)]),
  (true, [(3, 11), (4, 4)]),
  (false, [(0, 6), (0, 12), (2, 11), (15, 15)]),
  (true, [(3, 3), (4, 6), (8, 10), (12, 12)]),
  (true, [(3, 11), (4, 12), (5, 5)]),
  (false, [(0, 12), (2, 6), (8, 11)]),
  (false, [(1, 11), (2, 6), (8, 12)]),
  (true, [(0, 2), (4, 5), (8, 12)]),
  (false, [(0, 8), (4, 7)]),
  (true, [(0, 7), (8, 8)]),
  (true, [(5, 7), (8, 8)]),
  (false, [(0, 12), (1, 9), (2, 7), (2, 10)]),
  (false, [(0, 9), (2, 10), (5, 7)]),
  (true, [(3, 7), (8, 8)]),
  (false, [(0, 9), (0, 10), (10, 14)]),
  (true, [(3, 11), (4, 7), (8, 9), (8, 10), (12, 12)]),
  (false, [(0, 3), (0, 14), (6, 14), (12, 14)]),
  (false, [(0, 8), (1, 7)]),
  (false, [(4, 14), (10, 10)]),
  (false, [(1, 13), (2, 10), (3, 7)]),
  (true, [(3, 15), (12, 15)]),
  (true, [(0, 9), (9, 13)]),
  (false, [(1, 13), (6, 15), (8, 13), (13, 13)]),
  (true, [(0, 2), (5, 13), (8, 9), (8, 12)]),
  (false, [(0, 2), (0, 4), (0, 8), (1, 1)]),
  (false, [(1, 15), (4, 5), (8, 9), (12, 14)]),
  (true, [(1, 5), (1, 9), (6, 6)]),
  (true, [(2, 14), (4, 7), (8, 10), (12, 13)]),
  (true, [(1, 1), (2, 14), (4, 6), (8, 10), (12, 12)]),
  (true, [(1, 5), (6, 15)]),
  (false, [(1, 11), (3, 7), (6, 15), (8, 15), (13, 13)]),
  (true, [(0, 2), (4, 5), (8, 8)]),
  (false, [(0, 4), (0, 8), (2, 2)]),
  (false, [(0, 1), (0, 6), (6, 6), (8, 8)]),
  (true, [(0, 1), (2, 14), (4, 6), (8, 10), (12, 12)]),
  (true, [(0, 2), (0, 9), (5, 5), (8, 12)]),
  (false, [(0, 2), (1, 5), (4, 5), (4, 12)]),
  (true, [(4, 7), (8, 10), (12, 13)]),
  (false, [(0, 1), (0, 6), (6, 14), (8, 10)]),
  (false, [(0, 3), (3, 7), (8, 8)]),
  (false, [(1, 5), (2, 10), (4, 13), (9, 9)]),
  (false, [(0, 7), (0, 11), (3, 11), (9, 11), (14, 15)]),
  (true, [(1, 13), (2, 6), (2, 10), (3, 3), (12, 15)]),
  (false, [(3, 15), (4, 5), (8, 9), (8, 10)]),
  (true, [(0, 14), (4, 5), (8, 9), (14, 14)]),
  (true, [(1, 13), (2, 6), (2, 10)]),
  (false, [(0, 5), (0, 10), (1, 3), (14, 14)]),
  (false, [(4, 5), (6, 14), (8, 10), (9, 13)]),
  (false, [(0, 6), (0, 10), (0, 12)]),
  (false, [(2, 14), (3, 11), (4, 7), (8, 14), (12, 13)]),
  (true, [(1, 13), (2, 2), (12, 13)]),
  (false, [(1, 3), (4, 5), (8, 12)]),
  (false, [(0, 14), (1, 11), (6, 15), (10, 14), (12, 14)]),
  (true, [(0, 11), (8, 14), (14, 15)]),
  (false, [(0, 3), (4, 6), (8, 10), (12, 13)]),
  (false, [(0, 2), (0, 4), (1, 9), (8, 9)]),
  (false, [(3, 15), (4, 14), (8, 14), (14, 14)]),
  (false, [(0, 3), (4, 14), (8, 14), (14, 14)]),
  (true, [(0, 2), (0, 5), (12, 12)]),
  (false, [(1, 7), (2, 14), (4, 7), (8, 10), (12, 13)]),
  (false, [(0, 12), (2, 6), (2, 10)]),
  (false, [(4, 15), (8, 14), (9, 11), (14, 15)]),
  (false, [(1, 13), (2, 2)]),
  (false, [(1, 7), (4, 5), (8, 10), (9, 9)]),
  (false, [(2, 14), (3, 11), (12, 14)]),
  (false, [(1, 5), (2, 10), (4, 5), (8, 10), (9, 9)]),
  (false, [(1, 13), (2, 6), (2, 10), (12, 15)]),
  (false, [(0, 4), (0, 8), (1, 1), (2, 2)])
]

-- 24 6-variable cofactors (outIdx in 0..7, ct in 0..2), each 4 slices over (tc[3], tc[2])
private def cavlcCof6Refs : Array (List (Option (Nat × Bool) × Bool)) := #[
  [(some (0, false), false), (some (1, false), false), (some (2, false), false), (some (3, false), false)],
  [(some (4, false), false), (some (5, false), false), (some (6, false), false), (some (7, false), false)],
  [(some (8, false), false), (some (9, false), false), (some (10, false), false), (some (11, false), false)],
  [(some (12, false), false), (some (13, false), false), (some (14, false), false), (some (15, false), false)],
  [(some (16, false), false), (some (17, false), false), (some (18, false), false), (some (19, false), false)],
  [(some (20, false), false), (some (21, false), false), (some (22, false), false), (some (23, false), false)],
  [(some (24, false), false), (some (25, false), false), (some (26, false), false), (some (27, false), false)],
  [(some (28, false), false), (some (29, false), false), (some (30, false), false), (some (31, false), false)],
  [(some (32, false), false), (some (33, false), false), (some (34, false), false), (some (35, false), false)],
  [(none, false), (some (36, false), false), (some (37, false), false), (some (38, false), false)],
  [(some (39, false), false), (some (40, false), false), (some (37, false), false), (some (41, false), false)],
  [(some (42, false), false), (none, true), (none, true), (some (43, false), false)],
  [(some (44, false), false), (some (45, false), false), (some (46, false), false), (some (47, false), false)],
  [(some (48, false), false), (some (49, false), false), (some (50, false), false), (some (51, false), false)],
  [(some (52, false), false), (some (53, false), false), (some (54, false), false), (some (55, false), false)],
  [(some (56, false), false), (some (57, false), false), (some (58, false), false), (some (59, false), false)],
  [(some (60, false), false), (some (61, false), false), (some (62, false), false), (some (63, false), false)],
  [(some (64, false), false), (some (65, false), false), (some (66, false), false), (some (67, false), false)],
  [(some (68, false), false), (some (69, false), false), (some (37, false), false), (some (59, false), false)],
  [(some (70, false), false), (some (65, true), false), (some (71, false), false), (none, true)],
  [(none, true), (none, true), (some (42, true), false), (none, false)],
  [(some (36, false), false), (some (37, false), false), (none, true), (some (59, false), false)],
  [(none, false), (some (65, false), false), (some (72, false), false), (none, true)],
  [(none, false), (none, false), (some (42, false), false), (none, true)]
]

-- 5-variable SOPs for ctable=4 over (tc[0], tc[1], tc[2], tr[0], tr[1])
private def cavlcCt4Sops : Array (Bool × List (Nat × Nat)) := #[
  (true, [(2, 19), (4, 12), (5, 5), (8, 13), (16, 18), (17, 25), (20, 20)]),
  (true, [(0, 13), (5, 5), (6, 6), (8, 14), (17, 19), (24, 24)]),
  (true, [(0, 3), (3, 19), (4, 4), (8, 10), (16, 17), (16, 24)]),
  (false, [(5, 5), (6, 6), (8, 14), (9, 25), (16, 28), (24, 25)]),
  (false, [(0, 5), (0, 24), (2, 2), (5, 5), (17, 17), (24, 24)]),
  (false, [(1, 9), (2, 18), (4, 28), (5, 5), (6, 6), (8, 13), (16, 22), (24, 24)]),
  (true, [(0, 4), (0, 24), (1, 1), (2, 2), (24, 24)])
]

-- 4-variable SOPs for totalcoeffs=16 over (ct[0], ct[1], tr[0], tr[1])
private def cavlcTc16Sops : Array (Bool × List (Nat × Nat)) := #[
  (true, [(0, 11), (3, 7), (4, 5), (4, 6)]),
  (true, [(0, 13), (2, 10), (8, 10)]),
  (false, [(0, 6), (1, 1), (4, 12)]),
  (false, [(3, 3), (12, 15)]),
  (false, []),
  (false, [(1, 1), (2, 2)]),
  (false, [(1, 1)]),
  (false, [(1, 3), (2, 3)])
]

private def portBitOrZero (m : YosysModule) (name : String) : Bit :=
  (m.portBits name).headD .zero

/-- Executable RTLIL optimization pass rewriting EPFL `cavlc` to our shared-cofactor, algebraic
    FLC, 1-hot combined pure-gate netlist (`631` cells vs `1,600`; `65/3` direct, `77/3` std,
    `64/3` agg LUT-6 vs `122/4`, `128/4`, `124/4`). -/
def optimizeEpflCavlc (m : YosysModule) : YosysModule :=
  let pb (name : String) : Bit := portBitOrZero m name
  let build : GB Unit := do
    let tc0 := pb "totalcoeffs[0]"; let tc1 := pb "totalcoeffs[1]"
    let tc2 := pb "totalcoeffs[2]"; let tc3 := pb "totalcoeffs[3]"
    let tc4 := pb "totalcoeffs[4]"
    let ct0 := pb "ctable[0]"; let ct1 := pb "ctable[1]"; let ct2 := pb "ctable[2]"
    let tr0 := pb "trailingones[0]"; let tr1 := pb "trailingones[1]"

    -- 1. Emit the 73 shared 4-var SOP cones over (tc0, tc1, tr0, tr1)
    let v4 := #[tc0, tc1, tr0, tr1]
    let mut s4Wires : Array Bit := #[]
    for (useNeg, cubes) in cavlcSlice4Sops do
      let w ← emitSop v4 useNeg cubes
      s4Wires := s4Wires.push w

    -- 2. Reconstruct all 24 6-var cofactors via 1-hot (tc3, tc2) AND-OR
    let ntc2 ← gNot tc2; let ntc3 ← gNot tc3
    let d0 ← gAnd ntc3 ntc2; let d1 ← gAnd ntc3 tc2
    let d2 ← gAnd tc3 ntc2;  let d3 ← gAnd tc3 tc2
    let dArr := #[d0, d1, d2, d3]
    let mut w6 : Array Bit := #[]
    for refs in cavlcCof6Refs do
      let mut parts : List Bit := []
      for ((sref, cval), hi) in refs.zipIdx do
        let w ← match sref with
          | none => pure (if cval then .one else .zero)
          | some (sidx, fl) =>
            let baseW := s4Wires[sidx]!
            if fl then gNot baseW else pure baseW
        if w != .zero then
          let term ← if w == .one then pure dArr[hi]! else gAnd dArr[hi]! w
          parts := parts ++ [term]
      let cw ← gOrN parts
      w6 := w6.push cw

    -- 3. Emit 5-var ct=4 and 4-var tc=16 SOPs
    let v5Ct4 := #[tc0, tc1, tc2, tr0, tr1]
    let mut w5Ct4 : Array Bit := #[]
    for (useNeg, cubes) in cavlcCt4Sops do
      w5Ct4 := w5Ct4.push (← emitSop v5Ct4 useNeg cubes)

    let v4Tc16 := #[ct0, ct1, tr0, tr1]
    let mut w4Tc16 : Array Bit := #[]
    for (useNeg, cubes) in cavlcTc16Sops do
      w4Tc16 := w4Tc16.push (← emitSop v4Tc16 useNeg cubes)

    -- 4. Shared table / range control signals
    let ntc4 ← gNot tc4; let nct2 ← gNot ct2; let nct1 ← gNot ct1; let nct0 ← gNot ct0
    let tc03Zero ← gNot (← gOr (← gOr tc0 tc1) (← gOr tc2 tc3))
    let isTc16 ← gAnd tc4 tc03Zero
    let ct00 ← gAnd nct1 nct0; let ct01 ← gAnd nct1 ct0
    let ct10 ← gAnd ct1 nct0;  let ct11 ← gAnd ct1 ct0
    let isCt0 ← gAnd nct2 ct00
    let isCt3 ← gAnd nct2 ct11
    let isCt4 ← gAnd ct2 ct00
    let en03  ← gAnd nct2 ntc4
    let en4   ← gAnd (← gAnd isCt4 ntc4) ntc3
    let en16  ← gAnd nct2 isTc16

    -- 5. Algebraic ctable=3 (H.264 fixed 6-bit FLC: ((tc - 1) << 2) | tr)
    let ntc0 ← gNot tc0; let ntc1 ← gNot tc1
    let ntr0 ← gNot tr0; let ntr1 ← gNot tr1
    let tcGe3 ← gOr (← gOr tc3 tc2) (← gAnd tc1 tc0)
    let tcEq1 ← gAnd d0 (← gAnd ntc1 tc0)
    let tcEq2 ← gAnd d0 (← gAnd tc1 ntc0)
    let valid3Tr ← gOr tcGe3 (← gOr (← gAnd tcEq2 (← gNot (← gAnd tr1 tr0))) (← gAnd tcEq1 ntr1))
    let tc0Tr0 ← gAnd tc03Zero (← gAnd ntr1 ntr0)
    let tcm1_0 := ntc0
    let tcm1_1 ← gXor tc1 ntc0
    let tcm1_2 ← gXor tc2 (← gAnd ntc1 ntc0)
    let tcm1_3 ← gXor tc3 (← gAnd ntc2 (← gAnd ntc1 ntc0))
    let ct3Tok : Array Bit := #[
      ← gOr tc0Tr0 (← gAnd valid3Tr tr0),
      ← gOr tc0Tr0 (← gAnd valid3Tr tr1),
      ← gAnd valid3Tr tcm1_0,
      ← gAnd valid3Tr tcm1_1
    ]

    -- coeff_token[4], coeff_token[5] (active solely on ctable=3)
    let nTc03Zero ← gNot tc03Zero
    let _ ← gAnd isCt3 (← gOr isTc16 (← gAnd ntc4 (← gAnd nTc03Zero tcm1_2))) (some (pb "coeff_token[4]"))
    let _ ← gAnd isCt3 (← gOr isTc16 (← gAnd ntc4 (← gAnd nTc03Zero tcm1_3))) (some (pb "coeff_token[5]"))

    -- ctoken_len[4] (active solely on ctable=0, tc ∈ 13..16)
    let tc15 ← gAnd d3 (← gAnd tc1 tc0)
    let tc14 ← gAnd d3 (← gAnd tc1 ntc0)
    let tc13 ← gAnd d3 (← gAnd ntc1 tc0)
    let len4Tc03 ← gOr tc15 (← gOr (← gAnd tc14 (← gNot (← gAnd tr1 tr0))) (← gAnd tc13 (← gAnd ntr1 ntr0)))
    let _ ← gAnd isCt0 (← gOr isTc16 (← gAnd ntc4 len4Tc03)) (some (pb "ctoken_len[4]"))

    -- 1-hot 4-way table combine over (ct00, ct01, ct10, ct11)
    let combine4 (a0 a1 a2 a3 : Bit) : GB Bit := do
      let mut terms : List Bit := []
      for (sel, w) in [(ct00, a0), (ct01, a1), (ct10, a2), (ct11, a3)] do
        if w != .zero then
          let t ← if w == .one then pure sel else gAnd sel w
          terms := terms ++ [t]
      gOrN terms

    -- coeff_token[0..3]
    for k in List.range 4 do
      let m03 ← combine4 w6[k * 3]! w6[k * 3 + 1]! w6[k * 3 + 2]! ct3Tok[k]!
      let v03 ← gAnd en03 m03
      let v16 ← gAnd en16 w4Tc16[k]!
      let outB := pb s!"coeff_token[{k}]"
      if k < 3 then
        let v4 ← gAnd en4 w5Ct4[k]!
        let _ ← gOr v03 (← gOr v4 v16) (some outB)
        pure ()
      else
        let _ ← gOr v03 v16 (some outB)
        pure ()

    -- ctoken_len[0..3] (negated-default for bits 0, 1, 2; zero-default for bit 3)
    for k in List.range 4 do
      let oi := 4 + k
      let outB := pb s!"ctoken_len[{k}]"
      if k == 3 then
        let m03 ← combine4 w6[oi * 3]! w6[oi * 3 + 1]! w6[oi * 3 + 2]! .zero
        let _ ← gOr (← gAnd en03 m03) (← gOr (← gAnd en4 w5Ct4[3 + k]!) (← gAnd en16 w4Tc16[oi]!)) (some outB)
        pure ()
      else if k == 1 || k == 2 then
        let m03n ← combine4 (← gNot w6[oi * 3]!) (← gNot w6[oi * 3 + 1]!) (← gNot w6[oi * 3 + 2]!) .zero
        let z ← gOr (← gAnd en03 m03n) (← gOr (← gAnd en4 (← gNot w5Ct4[3 + k]!)) (← gAnd en16 (← gNot w4Tc16[oi]!)))
        let _ ← gNot z (some outB)
        pure ()
      else
        let m03n ← combine4 (← gNot w6[oi * 3]!) (← gNot w6[oi * 3 + 1]!) (← gNot w6[oi * 3 + 2]!) .one
        let z ← gOr (← gOr (← gAnd en03 m03n) isCt3)
                    (← gOr (← gAnd en4 (← gNot w5Ct4[3 + k]!)) (← gAnd en16 (← gNot w4Tc16[oi]!)))
        let _ ← gNot z (some outB)
        pure ()
    pure ()
  let st0 : GateState := { nextId := m.nextFreeBitId, cellIdx := 0, cells := [], invMap := [], binMap := [], intNets := [] }
  let (_, stF) := build.run st0
  { m with
    cells    := sortCellsByName stF.cells
    netnames := stF.intNets.mergeSort (fun a b => a.1 ≤ b.1) }

set_option maxRecDepth 65536 in
def epfl_cavlc_opt : YosysModule :=
  yosys_eval% (optimizeEpflCavlc epfl_cavlc_base)

#guard epfl_cavlc_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_cavlc_opt == true
#guard moduleHasNoXZ epfl_cavlc_opt == true
#guard parseYosysModule epfl_cavlc_opt.toJsonString "top" == .ok epfl_cavlc_opt

/-! ## 3. Verified Bit-Parallel `Nat` Word-Level DAG Equivalence Prover (1,024 Vectors in 1 Pass) -/

private def inWord : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i =>
    if i == n then (2 ^ (2 ^ n) - 1) <<< (2 ^ n)
    else
      let w := inWord n i
      w ||| (w <<< (2 ^ n))

private theorem inWord_lt (n i : Nat) : inWord n i < 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp [inWord]
  | succ n ih =>
    simp only [inWord]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by grind
    rw [hpow]
    split
    · rw [Nat.pow_add]
      simp only [Nat.shiftLeft_eq]
      have h1 : 2 ^ 2 ^ n - 1 < 2 ^ 2 ^ n := Nat.sub_lt (Nat.two_pow_pos _) (by omega)
      have h2 : (2 ^ 2 ^ n - 1) * 2 ^ 2 ^ n < 2 ^ 2 ^ n * 2 ^ 2 ^ n :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      apply h2
    · apply Nat.or_lt_two_pow
      · rw [Nat.pow_add]
        calc inWord n i < 2 ^ 2 ^ n := ih
          _ ≤ 2 ^ 2 ^ n * 2 ^ 2 ^ n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      · rw [Nat.pow_add]
        simp only [Nat.shiftLeft_eq]
        apply Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private theorem testBit_sub_two_pow {k n i : Nat} (hi : i < n) (hk : 2 ^ n ≤ k) :
    (k - 2 ^ n).testBit i = k.testBit i := by
  have h1 : k = (k - 2 ^ n) + 2 ^ n := by omega
  have h2 : 2 ^ n = 2 ^ (n - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
  have heven : 2 ∣ 2 ^ (n - i) := by
    have hpos : n - i = (n - i - 1) + 1 := by omega
    rw [hpos, Nat.pow_succ]; omega
  obtain ⟨m, hm⟩ := heven
  have hd : k / 2 ^ i = (k - 2 ^ n) / 2 ^ i + 2 * m := by
    rw [← hm]; conv_lhs => rw [h1, h2]
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), ← h2]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hd, Nat.one_and_eq_mod_two, Nat.add_mul_mod_self_left]

private theorem inWord_testBit (n i k : Nat) (hk : k < 2 ^ n) :
    (inWord n i).testBit k = k.testBit i := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp [inWord]
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by grind
    simp only [inWord]
    split
    · next heq =>
      simp only [beq_iff_eq] at heq
      rw [heq, Nat.testBit_shiftLeft]
      by_cases hlt : k < 2 ^ n
      · have hge : ¬(2 ^ n ≤ k) := by omega
        have hk0 : k.testBit n = false := Nat.testBit_lt_two_pow hlt
        simp [hge, hk0]
      · have hge : 2 ^ n ≤ k := by omega
        have hsub : k - 2 ^ n < 2 ^ n := by omega
        have htb : (2 ^ 2 ^ n - 1).testBit (k - 2 ^ n) = true := by
          rw [Nat.testBit_two_pow_sub_one]; simp [hsub]
        have hkn : k.testBit n = true := by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
          have hd : k / 2 ^ n = 1 := by
            apply Nat.div_eq_of_lt_le <;> omega
          simp [hd]
        simp [hge, htb, hkn]
    · next hne =>
      simp only [beq_iff_eq] at hne
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hlt : k < 2 ^ n
      · have hge : ¬(2 ^ n ≤ k) := by omega
        simp [hge, ih k hlt]
      · have hge : 2 ^ n ≤ k := by omega
        have hsub : k - 2 ^ n < 2 ^ n := by omega
        have hzero : (inWord n i).testBit k = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (inWord_lt n i) (Nat.pow_le_pow_right (by omega) hge))
        simp only [hzero, Bool.false_or, hge, decide_true, Bool.true_and, ih (k - 2 ^ n) hsub]
        by_cases hilt : i < n
        · apply testBit_sub_two_pow hilt hge
        · have hige : n + 1 ≤ i := by omega
          have h1 : (k - 2 ^ n).testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hsub (Nat.pow_le_pow_right (by omega) (by omega)))
          have h2 : k.testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) hige))
          rw [h1, h2]

private def isBitGate (c : Cell) : Bool :=
  match c.spec with
  | .unary .not false 1 1 [_] [.net _]         => true
  | .binary .and false false 1 1 1 [_] [_] [.net _] => true
  | .binary .or  false false 1 1 1 [_] [_] [.net _] => true
  | .binary .xor false false 1 1 1 [_] [_] [.net _] => true
  | _ => false

private def evalBitWord (d mask : Nat) (tr : BitTrie Nat) : Bit → Nat
  | .zero    => 0
  | .one     => mask
  | .net nid => tr.getD 0 d nid
  | _        => 0

private def evalCellsWord (d mask : Nat) : List Cell → BitTrie Nat → BitTrie Nat
  | [], tr => tr
  | c :: cs, tr =>
    let tr' := match c.spec with
      | .unary .not false 1 1 [a] [.net nid] =>
        tr.set 0 d nid (mask ^^^ evalBitWord d mask tr a)
      | .binary .and false false 1 1 1 [a] [b] [.net nid] =>
        tr.set 0 d nid (evalBitWord d mask tr a &&& evalBitWord d mask tr b)
      | .binary .or false false 1 1 1 [a] [b] [.net nid] =>
        tr.set 0 d nid (evalBitWord d mask tr a ||| evalBitWord d mask tr b)
      | .binary .xor false false 1 1 1 [a] [b] [.net nid] =>
        tr.set 0 d nid (evalBitWord d mask tr a ^^^ evalBitWord d mask tr b)
      | _ => tr
    evalCellsWord d mask cs tr'

private def loadInputsWordAux (d n : Nat) : List Port → Nat → BitTrie Nat → BitTrie Nat
  | [], _, tr => tr
  | p :: ps, idx, tr =>
    let tr' := match p.bits with
      | [.net nid] => tr.set 0 d nid (inWord n idx)
      | _          => tr
    loadInputsWordAux d n ps (idx + 1) tr'

private def isSingleNetPort (p : Port) : Bool :=
  match p.bits with | [.net _] => true | _ => false

private def isConstOrNetBit : Bit → Bool
  | .zero | .one | .net _ => true
  | _ => false

private def checkBitParallelEq (d₁ d₂ : Nat) (m₁ m₂ : YosysModule) (topo₁ topo₂ : List Nat) : Bool :=
  let n := m₁.inputPorts.length
  let mask := 2 ^ (2 ^ n) - 1
  let cs₁ := topoCells d₁ m₁ topo₁
  let cs₂ := topoCells d₂ m₂ topo₂
  m₁.inputPorts.all isSingleNetPort &&
  m₁.outputPorts.all (fun p => p.bits.all isConstOrNetBit) &&
  cs₁.all isBitGate &&
  cs₂.all isBitGate &&
  let tr₁ := evalCellsWord d₁ mask cs₁ (loadInputsWordAux d₁ n m₁.inputPorts 0 .empty)
  let tr₂ := evalCellsWord d₂ mask cs₂ (loadInputsWordAux d₂ n m₁.inputPorts 0 .empty)
  m₁.outputPorts.all fun p =>
    p.bits.all fun b => evalBitWord d₁ mask tr₁ b == evalBitWord d₂ mask tr₂ b

private def trieL {α : Type} : BitTrie α → BitTrie α
  | .empty    => .empty
  | .leaf v   => .leaf v
  | .node l _ => l

private def trieR {α : Type} : BitTrie α → BitTrie α
  | .empty    => .empty
  | .leaf v   => .leaf v
  | .node _ r => r

private theorem getD_set_testBit (d : Nat) (trB : BitTrie Bool) (trW : BitTrie Nat)
    (k nid : Nat) (b : Bool) (w : Nat)
    (hAgr : ∀ x, (trW.getD 0 d x).testBit k = trB.getD false d x)
    (hBit : w.testBit k = b) :
    ∀ x, ((trW.set 0 d nid w).getD 0 d x).testBit k = (trB.set false d nid b).getD false d x := by
  induction d generalizing trB trW nid with
  | zero => intro x; simp [BitTrie.set, BitTrie.getD, hBit]
  | succ d ih =>
    intro x
    have hL : ∀ x', ((trieL trW).getD 0 d x').testBit k = (trieL trB).getD false d x' := by
      intro x'; have h := hAgr (2 * x')
      cases trW <;> cases trB <;> simp [trieL, BitTrie.getD] at h ⊢ <;> grind
    have hR : ∀ x', ((trieR trW).getD 0 d x').testBit k = (trieR trB).getD false d x' := by
      intro x'; have h := hAgr (2 * x' + 1)
      cases trW <;> cases trB <;> simp [trieR, BitTrie.getD] at h ⊢ <;> grind
    cases trW <;> cases trB <;> simp only [trieL, trieR] at hL hR <;>
      simp only [BitTrie.set] <;> split <;> simp only [BitTrie.getD] <;> split
    all_goals first
      | apply ih _ _ _ hL
      | apply ih _ _ _ hR
      | simpa using hL (x / 2)
      | simpa using hR (x / 2)

private theorem evalBitWord_testBit {d W k : Nat} (hk : k < W)
    {trB : BitTrie Bool} {trW : BitTrie Nat}
    (hAgr : ∀ x, (trW.getD 0 d x).testBit k = trB.getD false d x)
    {b : Bit} (hb : isConstOrNetBit b = true) :
    (evalBitWord d (2 ^ W - 1) trW b).testBit k = evalBitAt (trB.getD false d) b := by
  cases b with
  | zero => simp [evalBitWord]
  | one  => simp [evalBitWord, Nat.testBit_two_pow_sub_one, hk]
  | net nid => simp [evalBitWord, hAgr]
  | x | z => simp [isConstOrNetBit] at hb

private theorem evalBitWord_bit_of_def {d W k : Nat} (hk : k < W)
    {seen : BitTrie Bool} {trB : BitTrie Bool} {trW : BitTrie Nat}
    (hAgr : ∀ x, (trW.getD 0 d x).testBit k = trB.getD false d x)
    {b : Bit} (hdef : bitsAllDefined d seen [b] = true) :
    (evalBitWord d (2 ^ W - 1) trW b).testBit k = evalBitAt (trB.getD false d) b := by
  cases b with
  | zero => simp [evalBitWord]
  | one  => simp [evalBitWord, Nat.testBit_two_pow_sub_one, hk]
  | net nid => simp [evalBitWord, hAgr]
  | x | z => simp [bitsAllDefined] at hdef

private theorem evalBitsWAt1_getElem0 (st : Nat → Bool) (a : Bit) :
    (evalBitsWAt st 1 [a])[0] = evalBitAt st a := by
  rw [← BitVec.getLsbD_eq_getElem (by omega), evalBitsWAt_getLsbD]; simp

private theorem bit1_eval_not (st : Nat → Bool) {sp : CellSpec} {a y : Bit}
    (hsp : sp = .unary .not false 1 1 [a] [y]) :
    (evalCombSpecAt st sp).getLsbD 0 = !evalBitAt st a := by
  subst hsp
  simp [evalCombSpecAt, evalUnaryOp, evalNot, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq, evalBitsWAt1_getElem0]

private theorem bit1_eval_and (st : Nat → Bool) {sp : CellSpec} {a b y : Bit}
    (hsp : sp = .binary .and false false 1 1 1 [a] [b] [y]) :
    (evalCombSpecAt st sp).getLsbD 0 = (evalBitAt st a && evalBitAt st b) := by
  subst hsp
  simp [evalCombSpecAt, evalBinaryOp, evalAnd, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq, evalBitsWAt1_getElem0]

private theorem bit1_eval_or (st : Nat → Bool) {sp : CellSpec} {a b y : Bit}
    (hsp : sp = .binary .or false false 1 1 1 [a] [b] [y]) :
    (evalCombSpecAt st sp).getLsbD 0 = (evalBitAt st a || evalBitAt st b) := by
  subst hsp
  simp [evalCombSpecAt, evalBinaryOp, evalOr, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq, evalBitsWAt1_getElem0]

private theorem bit1_eval_xor (st : Nat → Bool) {sp : CellSpec} {a b y : Bit}
    (hsp : sp = .binary .xor false false 1 1 1 [a] [b] [y]) :
    (evalCombSpecAt st sp).getLsbD 0 = (evalBitAt st a ^^ evalBitAt st b) := by
  subst hsp
  simp [evalCombSpecAt, evalBinaryOp, evalXor, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq, evalBitsWAt1_getElem0]

private theorem evalCellsWord_bit_eq {d W k : Nat} (hk : k < W) (cs : List Cell)
    {seen seen' : BitTrie Bool} (hDag : checkCellListDag d cs seen = some seen')
    (hGate : cs.all isBitGate = true)
    (trB : BitTrie Bool) (trW : BitTrie Nat)
    (hAgr : ∀ x, (trW.getD 0 d x).testBit k = trB.getD false d x) :
    ∀ x, ((evalCellsWord d (2 ^ W - 1) cs trW).getD 0 d x).testBit k =
         (evalCellListTrie d cs trB).getD false d x := by
  induction cs generalizing seen trB trW with
  | nil => intro x; apply hAgr x
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hGate
    obtain ⟨hcG, hcsG⟩ := hGate
    simp only [checkCellListDag] at hDag
    split at hDag
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      cases hm : markUniqueNetBits d (combCellOutBits c.spec) seen with
      | none => rw [hm] at hDag; cases hDag
      | some s1 =>
        rw [hm] at hDag
        have hInDef := hcond.2
        unfold isBitGate at hcG
        cases hsp : c.spec with
        | unary op aS wA wY a y =>
          rw [hsp] at hcG hInDef
          cases op <;> try (simp at hcG; done)
          cases aS <;> try (simp at hcG; done)
          cases wA with | zero => simp at hcG | succ wA' =>
          cases wA' with | succ _ => simp at hcG | zero =>
          cases wY with | zero => simp at hcG | succ wY' =>
          cases wY' with | succ _ => simp at hcG | zero =>
          cases a with | nil => simp at hcG | cons a0 as =>
          cases as with | cons _ _ => simp at hcG | nil =>
          cases y with | nil => simp at hcG | cons y0 ys =>
          cases ys with | cons _ _ => simp at hcG | nil =>
          cases y0 with | zero | one | x | z => simp at hcG | net nid =>
            simp only [evalCellsWord, evalCellListTrie, hsp, combCellOutBits, writeBitsTrie, writeBitsTrieAux]
            apply ih hDag hcsG
            apply getD_set_testBit d trB trW k nid _ _ hAgr
            rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, evalBitWord_bit_of_def hk hAgr hInDef, bit1_eval_not _ hsp]
            simp [hk]
        | binary op aS bS wA wB wY a b y =>
          rw [hsp] at hcG hInDef
          cases aS <;> try (simp at hcG; done)
          cases bS <;> try (simp at hcG; done)
          cases wA with | zero => simp at hcG | succ wA' =>
          cases wA' with | succ _ => simp at hcG | zero =>
          cases wB with | zero => simp at hcG | succ wB' =>
          cases wB' with | succ _ => simp at hcG | zero =>
          cases wY with | zero => simp at hcG | succ wY' =>
          cases wY' with | succ _ => simp at hcG | zero =>
          cases a with | nil => simp at hcG | cons a0 as =>
          cases as with | cons _ _ => simp at hcG | nil =>
          cases b with | nil => simp at hcG | cons b0 bs =>
          cases bs with | cons _ _ => simp at hcG | nil =>
          cases y with | nil => simp at hcG | cons y0 ys =>
          cases ys with | cons _ _ => simp at hcG | nil =>
          cases y0 with | zero | one | x | z => simp at hcG | net nid =>
            have hDefA : bitsAllDefined d seen [a0] = true := by
              cases a0 <;> simp [combCellInBits, bitsAllDefined] at hInDef ⊢ <;> grind
            have hDefB : bitsAllDefined d seen [b0] = true := by
              cases a0 <;> cases b0 <;> simp [combCellInBits, bitsAllDefined] at hInDef ⊢ <;> grind
            have ha := evalBitWord_bit_of_def hk hAgr hDefA
            have hb := evalBitWord_bit_of_def hk hAgr hDefB
            cases op <;> try (simp at hcG; done)
            · simp only [evalCellsWord, evalCellListTrie, hsp, combCellOutBits, writeBitsTrie, writeBitsTrieAux]
              apply ih hDag hcsG
              apply getD_set_testBit d trB trW k nid _ _ hAgr
              rw [Nat.testBit_and, ha, hb, bit1_eval_and _ hsp]
            · simp only [evalCellsWord, evalCellListTrie, hsp, combCellOutBits, writeBitsTrie, writeBitsTrieAux]
              apply ih hDag hcsG
              apply getD_set_testBit d trB trW k nid _ _ hAgr
              rw [Nat.testBit_or, ha, hb, bit1_eval_or _ hsp]
            · simp only [evalCellsWord, evalCellListTrie, hsp, combCellOutBits, writeBitsTrie, writeBitsTrieAux]
              apply ih hDag hcsG
              apply getD_set_testBit d trB trW k nid _ _ hAgr
              rw [Nat.testBit_xor, ha, hb, bit1_eval_xor _ hsp]
        | _ => rw [hsp] at hcG; simp at hcG
    · cases hDag

private def packMask (st : Nat → Bool) : List Port → Nat
  | [] => 0
  | p :: ps =>
    let b := match p.bits with | [.net nid] => if st nid then 1 else 0 | _ => 0
    b + 2 * packMask st ps

private theorem packMask_lt (st : Nat → Bool) (ps : List Port) :
    packMask st ps < 2 ^ ps.length := by
  induction ps with
  | nil => simp [packMask]
  | cons p ps ih =>
    simp only [packMask, List.length_cons]
    have hpow : 2 ^ (ps.length + 1) = 2 * 2 ^ ps.length := by grind
    have hb : (match p.bits with | [.net nid] => if st nid then 1 else 0 | _ => 0) ≤ 1 := by
      cases p.bits with
      | nil => simp
      | cons b bs => cases bs <;> [cases b <;> grind; simp]
    omega

private theorem packMask_testBit (st : Nat → Bool) (ps : List Port)
    (hAll : ps.all isSingleNetPort = true) (j : Nat) (hj : j < ps.length) :
    match ps[j].bits with
    | [.net nid] => (packMask st ps).testBit j = st nid
    | _ => False := by
  induction ps generalizing j with
  | nil => cases hj
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    obtain ⟨hp, hps⟩ := hAll
    cases hpb : p.bits with
    | nil => simp [isSingleNetPort, hpb] at hp
    | cons b bs =>
      cases bs with
      | cons _ _ => simp [isSingleNetPort, hpb] at hp
      | nil =>
        cases b with
        | zero | one | x | z => simp [isSingleNetPort, hpb] at hp
        | net nid =>
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, hpb, packMask]
            cases st nid <;> simp [Nat.testBit_zero]
          | succ j' =>
            simp only [List.getElem_cons_succ, packMask, hpb]
            have hj' : j' < ps.length := by simp at hj; omega
            have hih := ih hps j' hj'
            cases hst : st nid
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
                         Nat.testBit_succ, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
              apply hih
            · simp only [↓reduceIte, Nat.testBit_succ]
              have hd : (1 + 2 * packMask st ps) / 2 = packMask st ps := by omega
              rw [hd]
              apply hih

private theorem loadInputsWordAux_bit_eq (d n k : Nat) (hk : k < 2 ^ n) (st : Nat → Bool)
    (ps : List Port) (idx : Nat) (trB : BitTrie Bool) (trW : BitTrie Nat)
    (hAgr : ∀ x, (trW.getD 0 d x).testBit k = trB.getD false d x)
    (hMatch : ∀ j (hj : j < ps.length),
      match ps[j].bits with | [.net nid] => k.testBit (idx + j) = st nid | _ => False) :
    ∀ x, ((loadInputsWordAux d n ps idx trW).getD 0 d x).testBit k =
         (loadInputPortsTrie d st ps trB).getD false d x := by
  induction ps generalizing idx trB trW with
  | nil => intro x; apply hAgr x
  | cons p ps ih =>
    have h0 := hMatch 0 (by simp)
    cases hpb : p.bits with
    | nil => simp [hpb] at h0
    | cons b bs =>
      cases bs with
      | cons _ _ => simp [hpb] at h0
      | nil =>
        cases b with
        | zero | one | x | z => simp [hpb] at h0
        | net nid =>
          simp only [List.getElem_cons_zero, hpb, Nat.add_zero] at h0
          simp only [loadInputsWordAux, loadInputPortsTrie, loadPortBitsTrie, hpb]
          apply ih (idx + 1)
          · apply getD_set_testBit d trB trW k nid (st nid) (inWord n idx) hAgr
            rw [inWord_testBit n idx k hk, h0]
          · intro j hj
            have hm := hMatch (j + 1) (by simp; omega)
            simp only [List.getElem_cons_succ] at hm
            rw [show idx + 1 + j = idx + (j + 1) by omega]
            apply hm

private theorem checkCombDag_cells {d : Nat} {m : YosysModule} {topo : List Nat}
    (hDag : checkCombDag d m topo = true) :
    ∃ seen0 seenF, checkCellListDag d (topoCells d m topo) seen0 = some seenF := by
  simp only [checkCombDag, Bool.and_eq_true] at hDag
  have hRest := hDag.2
  cases hIn : markInputPorts d m.inputPorts .empty with
  | none => rw [hIn] at hRest; cases hRest
  | some seen0 =>
    rw [hIn] at hRest; dsimp only at hRest
    cases hCs : checkCellListDag d (topoCells d m topo) seen0 with
    | none => rw [hCs] at hRest; cases hRest
    | some seenF => refine ⟨seen0, seenF, hCs⟩

private theorem combDag_syncEquiv_bitParallel {d₁ d₂ : Nat} {m₁ m₂ : YosysModule}
    {topo₁ topo₂ : List Nat}
    (hPorts : m₁.ports = m₂.ports)
    (hDag₁ : checkCombDag d₁ m₁ topo₁ = true)
    (hDag₂ : checkCombDag d₂ m₂ topo₂ = true)
    (hBP : checkBitParallelEq d₁ d₂ m₁ m₂ topo₁ topo₂ = true) :
    m₁.toStreamModule ≃_sync m₂.toStreamModule := by
  have hInP : m₁.inputPorts = m₂.inputPorts := by simp [YosysModule.inputPorts, hPorts]
  obtain ⟨s0₁, sF₁, hCs₁⟩ := checkCombDag_cells hDag₁
  obtain ⟨s0₂, sF₂, hCs₂⟩ := checkCombDag_cells hDag₂
  simp only [checkBitParallelEq, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hBP
  obtain ⟨⟨⟨⟨hInSingle, hOutBits⟩, hG₁⟩, hG₂⟩, hEqAll⟩ := hBP
  have hInAll : m₁.inputPorts.all isSingleNetPort = true := List.all_eq_true.mpr hInSingle
  have hG₁All : (topoCells d₁ m₁ topo₁).all isBitGate = true := List.all_eq_true.mpr hG₁
  have hG₂All : (topoCells d₂ m₂ topo₂).all isBitGate = true := List.all_eq_true.mpr hG₂
  apply combDag_syncEquiv_samePorts hPorts hDag₁ hDag₂
  intro st p hp
  let n := m₁.inputPorts.length
  let k := packMask st m₁.inputPorts
  have hk : k < 2 ^ n := packMask_lt st m₁.inputPorts
  have hMatch : ∀ j (hj : j < m₁.inputPorts.length),
      match m₁.inputPorts[j].bits with | [.net nid] => k.testBit (0 + j) = st nid | _ => False := by
    intro j hj; simp only [Nat.zero_add]; apply packMask_testBit st m₁.inputPorts hInAll j hj
  have hL₁ := loadInputsWordAux_bit_eq d₁ n k hk st m₁.inputPorts 0 .empty .empty
    (by intro _; simp) hMatch
  have hL₂ := loadInputsWordAux_bit_eq d₂ n k hk st m₁.inputPorts 0 .empty .empty
    (by intro _; simp) hMatch
  have hE₁ := evalCellsWord_bit_eq hk (topoCells d₁ m₁ topo₁) hCs₁ hG₁All _ _ hL₁
  have hE₂ := evalCellsWord_bit_eq hk (topoCells d₂ m₂ topo₂) hCs₂ hG₂All _ _ hL₂
  apply evalBitsWAt_congr
  intro b hb
  have hbi : isConstOrNetBit b = true := hOutBits p hp b hb
  have hEqB := hEqAll p hp b hb
  simp only [evalCombDagTrie, ← hInP]
  rw [← evalBitWord_testBit hk hE₁ hbi, ← evalBitWord_testBit hk hE₂ hbi, hEqB]

/-! ## 4. End-to-End Unconditional `≃_sync` Theorem for EPFL `cavlc` -/

set_option maxRecDepth 65536 in
private def cavlc_base_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_cavlc_base)

set_option maxRecDepth 65536 in
private def cavlc_opt_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_cavlc_opt)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem cavlc_base_dag_ok : checkCombDag 11 epfl_cavlc_base cavlc_base_topo = true := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem cavlc_opt_dag_ok : checkCombDag 12 epfl_cavlc_opt cavlc_opt_topo = true := by decide

private theorem cavlc_ports_eq : epfl_cavlc_base.ports = epfl_cavlc_opt.ports := by rfl

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 65536 in
private theorem cavlc_bp_ok :
    checkBitParallelEq 11 12 epfl_cavlc_base epfl_cavlc_opt cavlc_base_topo cavlc_opt_topo = true := by
  decide

/-- **Main Theorem (`epfl_cavlc_syncEquiv`):**
    The real EPFL `cavlc` benchmark (`1,600` cells, `122/4` direct / `128/4` std / `124/4` agg LUT-6)
    and our verified shared-cofactor + algebraic FLC netlist (`631` cells, **`65/3` direct /
    `77/3` std / `64/3` agg LUT-6**) are unconditionally synchronously equivalent (`≃_sync`). -/
theorem epfl_cavlc_syncEquiv :
    epfl_cavlc_base.toStreamModule ≃_sync epfl_cavlc_opt.toStreamModule :=
  combDag_syncEquiv_bitParallel cavlc_ports_eq cavlc_base_dag_ok cavlc_opt_dag_ok cavlc_bp_ok

#print axioms epfl_cavlc_syncEquiv

end Graphiti.RTLIL.EpflCavlcOpt
