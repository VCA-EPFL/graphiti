/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Domain-Independent Single-Clock RTLIL Cell Specifications

Pure 2-state (`BitVec`) operational specifications for Yosys RTLIL cells in a
single clock domain (post-`proc`, implicit clock).

These pure specs are shared across all semantic interpretations in
`Graphiti.Projects.RTLIL`:
- `StreamSemantics`: whole-signal equational semantics (`Nat → BitVec w`)
- `KPNSemantics`: token-per-cycle Kahn Process Network `Module`s
- `TimedBridge`: explicit-clock ns-scale timed streams with setup/hold & delays
-/

namespace Graphiti.RTLIL

/-- Sign- or zero-extend (or truncate) a bitvector to target width `w₂`,
    matching Yosys RTLIL's `*_SIGNED` / `*_WIDTH` operand extension rules. -/
@[simp] def rtlilExt (signed : Bool) {w₁ : Nat} (w₂ : Nat) (x : BitVec w₁) : BitVec w₂ :=
  if signed then x.signExtend w₂ else x.zeroExtend w₂

@[simp] theorem rtlilExt_same (signed : Bool) {w : Nat} (x : BitVec w) :
    rtlilExt signed w x = x := by
  cases signed <;> simp

/-- Check if a 1-bit control signal matches an active polarity (`true` = active-high). -/
@[simp] def activeBit (polarity : Bool) (b : BitVec 1) : Bool :=
  (b == 1#1) == polarity

/-! ## Pure Combinational Cell Evaluations -/

section CombEval

@[simp] def evalNot (aSigned : Bool) {wA : Nat} (wY : Nat) (a : BitVec wA) : BitVec wY :=
  ~~~(rtlilExt aSigned wY a)

@[simp] def evalPos (aSigned : Bool) {wA : Nat} (wY : Nat) (a : BitVec wA) : BitVec wY :=
  rtlilExt aSigned wY a

@[simp] def evalNeg (aSigned : Bool) {wA : Nat} (wY : Nat) (a : BitVec wA) : BitVec wY :=
  -(rtlilExt aSigned wY a)

@[simp] def evalReduceAnd {wA : Nat} (wY : Nat) (a : BitVec wA) : BitVec wY :=
  (BitVec.ofBool (a == BitVec.allOnes wA)).zeroExtend wY

@[simp] def evalReduceOr {wA : Nat} (wY : Nat) (a : BitVec wA) : BitVec wY :=
  (BitVec.ofBool (a != 0#wA)).zeroExtend wY

@[simp] def evalLogicNot {wA : Nat} (wY : Nat) (a : BitVec wA) : BitVec wY :=
  (BitVec.ofBool (a == 0#wA)).zeroExtend wY

@[simp] def evalSlice {wA : Nat} (lo wY : Nat) (a : BitVec wA) : BitVec wY :=
  a.extractLsb' lo wY

@[simp] def evalAnd (aSigned bSigned : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  rtlilExt aSigned wY a &&& rtlilExt bSigned wY b

@[simp] def evalOr (aSigned bSigned : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  rtlilExt aSigned wY a ||| rtlilExt bSigned wY b

@[simp] def evalXor (aSigned bSigned : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  rtlilExt aSigned wY a ^^^ rtlilExt bSigned wY b

@[simp] def evalXnor (aSigned bSigned : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  ~~~(rtlilExt aSigned wY a ^^^ rtlilExt bSigned wY b)

@[simp] def evalAdd (aSigned bSigned : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  rtlilExt aSigned wY a + rtlilExt bSigned wY b

@[simp] def evalSub (aSigned bSigned : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  rtlilExt aSigned wY a - rtlilExt bSigned wY b

@[simp] def evalMul (aSigned bSigned : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  rtlilExt aSigned wY a * rtlilExt bSigned wY b

@[simp] def evalShl (aSigned : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  rtlilExt aSigned wY a <<< b.toNat

@[simp] def evalShr (aSigned : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  let w := max wA wY
  ((rtlilExt aSigned w a).ushiftRight b.toNat).truncate wY

@[simp] def evalSshr (aSigned : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  let w := max wA wY
  let ext := rtlilExt aSigned w a
  (if aSigned then ext.sshiftRight b.toNat else ext.ushiftRight b.toNat).truncate wY

@[simp] def evalEq (aSigned bSigned : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  let w := max wA wB
  let s := aSigned && bSigned
  (BitVec.ofBool (rtlilExt s w a == rtlilExt s w b)).zeroExtend wY

@[simp] def evalNe (aSigned bSigned : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  let w := max wA wB
  let s := aSigned && bSigned
  (BitVec.ofBool (rtlilExt s w a != rtlilExt s w b)).zeroExtend wY

@[simp] def evalLt (aSigned bSigned : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  let w := max wA wB
  let s := aSigned && bSigned
  let a' := rtlilExt s w a
  let b' := rtlilExt s w b
  (BitVec.ofBool (if s then a'.slt b' else a'.ult b')).zeroExtend wY

@[simp] def evalLe (aSigned bSigned : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  let w := max wA wB
  let s := aSigned && bSigned
  let a' := rtlilExt s w a
  let b' := rtlilExt s w b
  (BitVec.ofBool (if s then a'.sle b' else a'.ule b')).zeroExtend wY

@[simp] def evalGt (aSigned bSigned : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  evalLt bSigned aSigned wY b a

@[simp] def evalGe (aSigned bSigned : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  evalLe bSigned aSigned wY b a

/-- Yosys `$logic_and`: 1 iff both `a ≠ 0` and `b ≠ 0`, zero-extended to `wY`. -/
@[simp] def evalLogicAnd {wA wB : Nat} (wY : Nat) (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  (BitVec.ofBool (a != 0#wA && b != 0#wB)).zeroExtend wY

/-- Yosys `$logic_or`: 1 iff either `a ≠ 0` or `b ≠ 0`, zero-extended to `wY`. -/
@[simp] def evalLogicOr {wA wB : Nat} (wY : Nat) (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  (BitVec.ofBool (a != 0#wA || b != 0#wB)).zeroExtend wY

/-- Yosys `$concat`: port `A` occupies the LSBs and port `B` occupies the MSBs (`Y = {B, A}`). -/
@[simp] def evalConcat {wA wB : Nat} (a : BitVec wA) (b : BitVec wB) : BitVec (wB + wA) :=
  b ++ a

/-- Yosys `$mux`: selects `B` when `S = 1`, else `A`. -/
@[simp] def evalMux {w : Nat} (a b : BitVec w) (s : BitVec 1) : BitVec w :=
  if s == 1#1 then b else a

def evalPmuxLoop {w sw : Nat} (a : BitVec w) (b : BitVec (sw * w)) (s : BitVec sw) :
    Nat → BitVec w
  | 0 => a
  | i + 1 =>
    if s.getLsbD i then b.extractLsb' (i * w) w
    else evalPmuxLoop a b s i

/-- Yosys `$pmux`: selects slice `i` of `B` when `S[i] = 1`, else defaults to `A`. -/
@[simp] def evalPmux {w sw : Nat} (a : BitVec w) (b : BitVec (sw * w)) (s : BitVec sw) : BitVec w :=
  evalPmuxLoop a b s sw

end CombEval

/-! ## Pure Memory Operations (`$mem_v2`) -/

section MemEval

/-- Memory contents modeled as a function from word index to `w`-bit word. -/
abbrev MemArray (w : Nat) := Nat → BitVec w

/-- Per-bit masked write (matching Yosys `$mem_v2`'s per-bit `WR_EN` mask). -/
@[simp] def applyBitMask {w : Nat} (old new mask : BitVec w) : BitVec w :=
  (old &&& ~~~mask) ||| (new &&& mask)

@[simp] theorem applyBitMask_zero {w : Nat} (old new : BitVec w) :
    applyBitMask old new (0#w) = old := by
  simp [applyBitMask]

@[simp] theorem applyBitMask_allOnes {w : Nat} (old new : BitVec w) :
    applyBitMask old new (BitVec.allOnes w) = new := by
  simp [applyBitMask]

/-- Apply a single write port `(addr, data, mask)` to a memory of `size` words starting at `offset`. -/
@[simp] def memWritePort {aw w : Nat} (offset size : Nat)
    (m : MemArray w) (addr : BitVec aw) (data mask : BitVec w) : MemArray w :=
  fun i =>
    if offset ≤ i ∧ i < offset + size ∧ i = addr.toNat then
      applyBitMask (m i) data mask
    else m i

@[simp] theorem memWritePort_same {aw w : Nat} {offset size : Nat}
    {m : MemArray w} {addr : BitVec aw} {data mask : BitVec w}
    (hlo : offset ≤ addr.toNat) (hhi : addr.toNat < offset + size) :
    memWritePort offset size m addr data mask addr.toNat =
      applyBitMask (m addr.toNat) data mask := by
  simp [hlo, hhi]

@[simp] theorem memWritePort_ne {aw w : Nat} {offset size : Nat}
    {m : MemArray w} {addr : BitVec aw} {data mask : BitVec w} {i : Nat}
    (hne : i ≠ addr.toNat) :
    memWritePort offset size m addr data mask i = m i := by
  simp [hne]

@[simp] theorem memWritePort_zero_mask {aw w : Nat} (offset size : Nat)
    (m : MemArray w) (addr : BitVec aw) (data : BitVec w) :
    memWritePort offset size m addr data (0#w) = m := by
  funext i
  simp

/-- Configuration for a single-clock-domain memory array. -/
structure MemSpec (aw w : Nat) where
  size   : Nat
  offset : Nat := 0
  init   : MemArray w → Prop := fun _ => True

end MemEval

/-! ## Pure Synchronous Register Specifications (Moore State Elements) -/

/-- A single-clock-domain Moore register specification.
    `init` constrains the initial state at cycle 0 (use `fun _ => True` for uninitialized FFs).
    `next` computes the state at cycle `t + 1` from the state and inputs at cycle `t`.
    `out` reads the output at cycle `t` solely from the state at cycle `t`. -/
structure RegSpec (S I O : Type) where
  init : S → Prop
  next : S → I → S
  out  : S → O

/-- Yosys `$ff` / `$dff` (implicit single clock): `Q_{t+1} = D_t`. -/
@[simp] def ffSpec (w : Nat) (init : BitVec w → Prop := fun _ => True) :
    RegSpec (BitVec w) (BitVec w) (BitVec w) where
  init := init
  next := fun _ d => d
  out  := id

/-- Yosys `$dffe` (D flip-flop with enable): updates to `D` when `EN` is active. -/
@[simp] def dffeSpec (w : Nat) (enPol : Bool := true)
    (init : BitVec w → Prop := fun _ => True) :
    RegSpec (BitVec w) (BitVec w × BitVec 1) (BitVec w) where
  init := init
  next := fun q (d, en) => if activeBit enPol en then d else q
  out  := id

/-- Yosys `$sdff` (D flip-flop with synchronous reset): loads `srstVal` when `SRST` is active. -/
@[simp] def sdffSpec (w : Nat) (srstVal : BitVec w) (srstPol : Bool := true)
    (init : BitVec w → Prop := fun _ => True) :
    RegSpec (BitVec w) (BitVec w × BitVec 1) (BitVec w) where
  init := init
  next := fun _ (d, srst) => if activeBit srstPol srst then srstVal else d
  out  := id

/-- Yosys `$sdffe` (sync reset + enable, reset has priority over enable). -/
@[simp] def sdffeSpec (w : Nat) (srstVal : BitVec w)
    (srstPol : Bool := true) (enPol : Bool := true)
    (init : BitVec w → Prop := fun _ => True) :
    RegSpec (BitVec w) (BitVec w × BitVec 1 × BitVec 1) (BitVec w) where
  init := init
  next := fun q (d, en, srst) =>
    if activeBit srstPol srst then srstVal
    else if activeBit enPol en then d
    else q
  out  := id

/-- Yosys `$sdffce` (sync reset + enable, enable gates both data and reset). -/
@[simp] def sdffceSpec (w : Nat) (srstVal : BitVec w)
    (srstPol : Bool := true) (enPol : Bool := true)
    (init : BitVec w → Prop := fun _ => True) :
    RegSpec (BitVec w) (BitVec w × BitVec 1 × BitVec 1) (BitVec w) where
  init := init
  next := fun q (d, en, srst) =>
    if activeBit enPol en then
      if activeBit srstPol srst then srstVal else d
    else q
  out  := id

/-- Pure Moore `RegSpec` for a 1-write, 1-synchronous-read memory (`$mem_v2` with
    `RD_CLK_ENABLE = 1`). When `transparent = true`, a same-cycle write is visible
    on the registered read output (write-first); otherwise read-first. -/
@[simp] def ramSyncReadSpec {aw w : Nat} (spec : MemSpec aw w)
    (transparent : Bool := false) (rdInit : BitVec w → Prop := fun _ => True) :
    RegSpec (MemArray w × BitVec w)
      ((BitVec aw × BitVec w × BitVec w) × (BitVec aw × BitVec 1)) (BitVec w) where
  init := fun (m, q) => spec.init m ∧ rdInit q
  next := fun (m, q) ((wAddr, wData, wMask), (rAddr, rEn)) =>
    let m' := memWritePort spec.offset spec.size m wAddr wData wMask
    let rSrc := if transparent then m' else m
    let q' := if rEn == 1#1 then rSrc rAddr.toNat else q
    (m', q')
  out  := Prod.snd

end Graphiti.RTLIL
