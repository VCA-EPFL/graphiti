/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.JsonSemantics

/-!
# Renaming the nets of a netlist

`CellSpec.subst σ c` is the cell `c` with bit `σ n` in place of net `n`.  It holds of
the values `env` exactly when `c` holds of the values `env.via σ`
(`cellValid_subst`).  So a part of a bigger netlist can be seen as the netlist it was
made from.  `σ` need not be injective: this is how two nets become one.
-/

namespace Graphiti.RTLIL.Json

def Bit.subst (σ : Nat → Bit) : Bit → Bit
  | .net n => σ n
  | .x => σ 0
  | .z => σ 1
  | b => b

/-- The values of the nets before the substitution. -/
def NetEnv.via (env : NetEnv) (σ : Nat → Bit) : NetEnv := fun t n => evalBit env t (σ n)

theorem NetEnv.via_net {env : NetEnv} : env.via .net = env := rfl

abbrev substBits (σ : Nat → Bit) (l : List Bit) : List Bit := l.map (Bit.subst σ)

def MemWrPort.subst (σ : Nat → Bit) (p : MemWrPort) : MemWrPort :=
  { p with
    clkBits := substBits σ p.clkBits, addrBits := substBits σ p.addrBits
    dataBits := substBits σ p.dataBits, enBits := substBits σ p.enBits }

def MemRdPort.subst (σ : Nat → Bit) (p : MemRdPort) : MemRdPort :=
  { p with
    clkBits := substBits σ p.clkBits, addrBits := substBits σ p.addrBits
    dataBits := substBits σ p.dataBits, enBits := substBits σ p.enBits
    srstBits := substBits σ p.srstBits }

def CellSpec.subst (σ : Nat → Bit) : CellSpec → CellSpec
  | .unary op aS wA wY a y => .unary op aS wA wY (substBits σ a) (substBits σ y)
  | .binary op aS bS wA wB wY a b y =>
    .binary op aS bS wA wB wY (substBits σ a) (substBits σ b) (substBits σ y)
  | .mux w a b s y => .mux w (substBits σ a) (substBits σ b) (substBits σ s) (substBits σ y)
  | .pmux w sw a b s y =>
    .pmux w sw (substBits σ a) (substBits σ b) (substBits σ s) (substBits σ y)
  | .lut w mask a y => .lut w mask (substBits σ a) (substBits σ y)
  | .ff w d q => .ff w (substBits σ d) (substBits σ q)
  | .dff w cp clk d q => .dff w cp (substBits σ clk) (substBits σ d) (substBits σ q)
  | .dffe w cp ep clk d en q =>
    .dffe w cp ep (substBits σ clk) (substBits σ d) (substBits σ en) (substBits σ q)
  | .sdff w cp sp v clk d srst q =>
    .sdff w cp sp v (substBits σ clk) (substBits σ d) (substBits σ srst) (substBits σ q)
  | .sdffe w cp sp ep v clk d en srst q => .sdffe w cp sp ep v (substBits σ clk) (substBits σ d)
    (substBits σ en) (substBits σ srst) (substBits σ q)
  | .sdffce w cp sp ep v clk d en srst q => .sdffce w cp sp ep v (substBits σ clk) (substBits σ d)
    (substBits σ en) (substBits σ srst) (substBits σ q)
  | .mem w size offset abits ib wps rps =>
    .mem w size offset abits ib (wps.map (·.subst σ)) (rps.map (·.subst σ))
  | .unknown t => .unknown t

section

variable {env : NetEnv} {σ : Nat → Bit} {t w : Nat}

theorem evalBit_subst {b : Bit} : evalBit env t (b.subst σ) = evalBit (env.via σ) t b := by
  cases b <;> rfl

@[simp] theorem evalBitsW_subst {l : List Bit} :
    evalBitsW env t w (substBits σ l) = evalBitsW (env.via σ) t w l := by
  have : evalBitsNat env t (substBits σ l) = evalBitsNat (env.via σ) t l := by
    induction l with
    | nil => rfl
    | cons b l ih => rw [substBits, List.map_cons, evalBitsNat, evalBitsNat, evalBit_subst, ih]
  simp [evalBitsW, this]

theorem applyMemWritesIdx_subst {offset size abits} {wps : List MemWrPort} {l}
    {m : MemArray w} :
    applyMemWritesIdx offset size w abits env t (wps.map (·.subst σ)) l m =
      applyMemWritesIdx offset size w abits (env.via σ) t wps l m := by
  induction l generalizing m with
  | nil => rfl
  | cons j l ih =>
    cases h : wps[j]? with
    | none => simp [h, ih]
    | some wp =>
      have mask : effectiveWrMask w abits env t (wps.map (·.subst σ)) j (wp.subst σ) =
          effectiveWrMask w abits (env.via σ) t wps j wp := by
        simp only [effectiveWrMask, MemWrPort.subst, evalBitsW_subst, List.length_map,
          List.getElem?_map]
        congr 1
        funext en k
        cases wps[k]? <;> simp
      simp only [applyMemWritesIdx, List.getElem?_map, h, Option.map_some, mask, ih]
      simp [MemWrPort.subst]

theorem applyMemWrites_subst {offset size abits} {wps : List MemWrPort} {m : MemArray w} :
    applyMemWrites offset size w abits env t (wps.map (·.subst σ)) m =
      applyMemWrites offset size w abits (env.via σ) t wps m := by
  match wps with
  | [] => rfl
  | [wp] => simp [MemWrPort.subst]
  | a :: b :: l =>
    simpa only [applyMemWrites, List.map_cons, List.length_map, List.length_cons] using
      applyMemWritesIdx_subst (wps := a :: b :: l)

theorem readPortMemView_subst {offset size abits} {wps : List MemWrPort} {mem : Nat → MemArray w}
    {rp : MemRdPort} :
    readPortMemView offset size w abits env (wps.map (·.subst σ)) mem (rp.subst σ) t =
      readPortMemView offset size w abits (env.via σ) wps mem rp t := by
  simp only [readPortMemView, applyMemWritesIdx_subst, List.length_map]
  rfl

theorem cellValid_subst {n n' : String} {c : CellSpec} :
    cellValid env ⟨n, c.subst σ⟩ ↔ cellValid (env.via σ) ⟨n', c⟩ := by
  cases c <;> simp only [cellValid, CellSpec.subst, evalBitsW_subst, applyMemWrites_subst,
    List.forall_mem_map, memReadPortValid, readPortMemView_subst]
  simp only [MemRdPort.subst, evalBitsW_subst]

end

end Graphiti.RTLIL.Json

#print axioms Graphiti.RTLIL.Json.cellValid_subst
