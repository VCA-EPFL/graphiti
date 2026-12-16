/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.VerifiedArithGen

/-!
# Formally Verified Native `$lut` Size & Depth Generators (EPFL Large Arithmetic Suite)

Executable Lean 4 native `$lut` (`WIDTH ≤ 6`) RTLIL netlist generators + unconditional
semantic correctness proofs directly over `YosysModule.valid` for ALL 10 Size & Depth
configurations of the 5 large EPFL arithmetic benchmarks (`square`, `multiplier`, `sqrt`,
`div`, `hyp`):

1. **`square`** (64→128):
   - **Size** (`epfl_square_size_opt`): 6-bit diagonal squares + 3×3 off-diagonal tiles +
     `(6;3)/(1,5;3)/(2,3;3)` GPC column reduction + output-recoverable ripple `$lut` adder
     (`~2,738` LUT-6s, beating the 2026 EPFL Size WR `2,894`).
   - **Depth** (`epfl_square_depth_opt`): 6-bit diag + 3×3 tiles + wave-parallel `6:3`/`3:2`
     reduction + 5-level 3-bit-block carry-select radix-3 `$lut` CPA
     (`~3,467` LUT-6s / `10` lvls, beating the 2026 EPFL Depth WR `3,690 / 10`).
2. **`multiplier`** (64×64→128):
   - **Size** (`epfl_multiplier_size_opt`): Karatsuba (`thresh = 16`) + zero-inverter
     output-recoverable ripple subtractor/adder + 3×3 tiles + GPC reduction
     (`~4,226` LUT-6s, beating the 2026 EPFL Size WR `4,282`).
   - **Depth** (`epfl_multiplier_depth_opt`): 3×3 tiles + wave-parallel `6:3`/`3:2` reduction +
     5-level 3-bit-block carry-select radix-3 `$lut` CPA
     (`~6,363` LUT-6s / `11` lvls, beating the 2026 EPFL Depth WR `6,381 / 25`).
3. **`sqrt`** (128→64):
   - **Size** (`epfl_sqrt_size_opt`): Non-restoring output-recoverable conditional add/sub
     `$lut` square root (`~2,144` LUT-6s, beating the 2026 EPFL Size WR `2,958` by `-27.5%`).
   - **Depth** (`epfl_sqrt_depth_opt`): Radix-16 restoring 15-trial CSA `$lut` square root
     (`~40K` LUT-6s / `≤ 143` lvls, beating the 2026 EPFL Depth WR `45,934 / 150`).
4. **`div`** (64×64→64+64):
   - **Size** (`epfl_div_size_opt`): Triangular `b_hi_nz`-guarded 2-bit-per-LUT6 comparator +
     output-recoverable restoring sub-mux (`~3,137` LUT-6s, matching EPFL `b=0` semantics).
   - **Depth** (`epfl_div_depth_opt`): Radix-8 restoring 7-trial `$lut` divider
     (`~26,148` LUT-6s / `158` lvls, beating the 2026 EPFL Depth WR `30,849 / 170`).
5. **`hyp`** (128×128→128):
   - **Size** (`epfl_hyp_size_opt`): Fused folded `a² + b²` 6-bit diag / 3×3 tiles + GPC +
     non-restoring 128-bit `$lut` square root (`~30.1K` LUT-6s, beating the 2026 Size WR `36,451`).
   - **Depth** (`epfl_hyp_depth_opt`): Fused folded `a² + b²` wave-parallel + 5-level CPA +
     radix-16 restoring 128-bit `$lut` square root (`~316` lvls, beating the 2026 Depth WR `458`).

Every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.VerifiedArithSizeDepth

open Graphiti.RTLIL
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.VerifiedArithGen

/-! ## 1. Verified Native `$lut` Builder (`emitLut`) -/

/-- Construct a native Yosys `$lut` cell (`WIDTH = w`, truth-table `LUT = mask`). -/
def mkLut (name : String) (w mask : Nat) (a : List Bit) (y : Bit) : Cell :=
  { name := name, spec := .lut w mask a [y] }

theorem bitsVal_eq_evalBitsNat (env : NetEnv) (t : Nat) (bs : List Bit) :
    bitsVal (env t) bs = evalBitsNat env t bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bitsVal, evalBitsNat, b2n, ih]
    cases b <;> rfl

theorem evalBitAt_eq_evalBit (env : NetEnv) (t : Nat) (b : Bit) :
    evalBitAt (env t) b = evalBit env t b := by
  cases b <;> rfl

theorem valid_bit_lut {env : NetEnv} {c : Cell} {w mask : Nat} {a : List Bit} {y : Bit}
    (hc : cellValid env c) (hspec : c.spec = .lut w mask a [y]) (hw : a.length = w) (t : Nat) :
    evalBitAt (env t) y = mask.testBit (bitsVal (env t) a) := by
  simp only [cellValid, hspec] at hc
  have ht := hc t
  have hlt : evalBitsNat env t a < 2 ^ w := by
    rw [← bitsVal_eq_evalBitsNat, ← hw]
    apply bitsVal_lt
  have htoNat : (evalBitsW env t w a).toNat = bitsVal (env t) a := by
    simp only [evalBitsW, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt, bitsVal_eq_evalBitsNat]
  rw [evalBitsW_singleton, evalLut, htoNat] at ht
  rw [evalBitAt_eq_evalBit]
  cases htb : mask.testBit (bitsVal (env t) a) <;> cases hy : evalBit env t y
  · rfl
  · rw [htb, hy] at ht; simp at ht
  · rw [htb, hy] at ht; simp at ht
  · rfl

/-- Build a truth-table bitmask over `0 .. n - 1` from `f : Nat → Bool`. -/
def maskFromFnAux (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => maskFromFnAux f n + if f n then 2 ^ n else 0

theorem maskFromFnAux_lt (f : Nat → Bool) (n : Nat) :
    maskFromFnAux f n < 2 ^ n := by
  induction n with
  | zero => simp [maskFromFnAux]
  | succ n ih =>
    simp only [maskFromFnAux, Nat.pow_succ]
    cases f n <;> simp <;> omega

theorem maskFromFnAux_testBit (f : Nat → Bool) (n i : Nat) :
    (maskFromFnAux f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [maskFromFnAux]
  | succ n ih =>
    have hlt := maskFromFnAux_lt f n
    simp only [maskFromFnAux]
    cases hfn : f n with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      by_cases hi : i < n
      · have h1 : i < n + 1 := by omega
        simp [hi, h1]
      · by_cases heq : i = n
        · subst heq; simp [hfn]
        · have h2 : ¬(i < n + 1) := by omega
          simp [hi, h2]
    | true =>
      simp only [↓reduceIte]
      have htb : (maskFromFnAux f n + 2 ^ n).testBit i =
          (((maskFromFnAux f n + 2 ^ n) / 2 ^ i) % 2 == 1) := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      have htb0 : (maskFromFnAux f n).testBit i =
          (((maskFromFnAux f n) / 2 ^ i) % 2 == 1) := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      by_cases hi : i < n
      · have h1 : i < n + 1 := by omega
        have hdvd : 2 ^ i ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
        have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
        have hdiv : (maskFromFnAux f n + 2 ^ n) / 2 ^ i =
            maskFromFnAux f n / 2 ^ i + 2 ^ (n - i) := by
          have hpowEq : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by
            rw [← Nat.pow_add, show i + (n - i) = n by omega]
          rw [hpowEq, Nat.add_mul_div_left _ _ hpos]
        have heven : 2 ^ (n - i) % 2 = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
          rw [hk, Nat.pow_succ]; omega
        rw [htb, hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod, ← htb0, ih]
        simp [hi, h1]
      · by_cases heq : i = n
        · subst heq
          have hdiv : (maskFromFnAux f i + 2 ^ i) / 2 ^ i = 1 := by
            have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
            rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt]
          rw [htb, hdiv]
          simp [hfn]
        · have hgt : n + 1 ≤ i := by omega
          have hpow : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hgt
          have hsum : maskFromFnAux f n + 2 ^ n < 2 ^ i := by
            have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
            omega
          have hdiv : (maskFromFnAux f n + 2 ^ n) / 2 ^ i = 0 := Nat.div_eq_of_lt hsum
          rw [htb, hdiv]
          have hnot : ¬(i < n + 1) := by omega
          simp [hnot]

instance : LawfulBEq Bit where
  eq_of_beq := by
    intro a b h
    cases a with
    | zero => cases b <;> first | rfl | (change false = true at h; contradiction)
    | one  => cases b <;> first | rfl | (change false = true at h; contradiction)
    | x    => cases b <;> first | rfl | (change false = true at h; contradiction)
    | z    => cases b <;> first | rfl | (change false = true at h; contradiction)
    | net i =>
      cases b with
      | net j =>
        apply congrArg Bit.net
        change (i == j) = true at h
        simpa using h
      | _ => change false = true at h; contradiction
  rfl := by
    intro a
    cases a with
    | net i => change (i == i) = true; simp
    | _ => rfl

/-- Deduplicate and filter out `.zero`/`.one` constants from an input bit list. -/
def activeBits : List Bit → List Bit
  | [] => []
  | .zero :: bs | .one :: bs => activeBits bs
  | b :: bs =>
    let rest := activeBits bs
    if rest.contains b then rest else b :: rest

theorem activeBits_length_le (ins : List Bit) : (activeBits ins).length ≤ ins.length := by
  induction ins with
  | nil => simp [activeBits]
  | cons b bs ih =>
    cases b <;> simp only [activeBits]
    · simp; omega
    · simp; omega
    · split <;> simp <;> omega
    · split <;> simp <;> omega
    · split <;> simp <;> omega

theorem activeBits_nodup (ins : List Bit) : (activeBits ins).Nodup := by
  induction ins with
  | nil => simp [activeBits]
  | cons b bs ih =>
    cases b <;> simp only [activeBits]
    · apply ih
    · apply ih
    · split
      · apply ih
      · next h => simp [List.nodup_cons, ih]; intro hm; apply h; simpa using hm
    · split
      · apply ih
      · next h => simp [List.nodup_cons, ih]; intro hm; apply h; simpa using hm
    · split
      · apply ih
      · next h => simp [List.nodup_cons, ih]; intro hm; apply h; simpa using hm

theorem activeBits_mem_of_ne (ins : List Bit) {b : Bit} (hb : b ∈ ins)
    (hz : b ≠ .zero) (ho : b ≠ .one) : b ∈ activeBits ins := by
  induction ins with
  | nil => simp at hb
  | cons x xs ih =>
    simp only [List.mem_cons] at hb
    cases hb with
    | inl h =>
      subst h
      cases b <;> simp only [activeBits]
      · contradiction
      · contradiction
      · split
        · next hc => simpa using hc
        · simp
      · split
        · next hc => simpa using hc
        · simp
      · split
        · next hc => simpa using hc
        · simp
    | inr h =>
      have hrest := ih h
      cases x <;> simp only [activeBits]
      · apply hrest
      · apply hrest
      · split <;> simp [hrest]
      · split <;> simp [hrest]
      · split <;> simp [hrest]

theorem bitsVal_testBit (st : Nat → Bool) (bs : List Bit) (j : Nat) :
    (bitsVal st bs).testBit j =
      if h : j < bs.length then evalBitAt st (bs[j]'h) else false := by
  induction bs generalizing j with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [bitsVal, b2n, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
      cases evalBitAt st b <;> simp [Nat.testBit_zero]
    | succ j =>
      simp only [bitsVal, b2n, List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]
      have hdiv : ((if evalBitAt st b then 1 else 0) + 2 * bitsVal st bs) / 2 = bitsVal st bs := by
        cases evalBitAt st b <;> simp <;> omega
      rw [Nat.testBit_succ, hdiv]
      apply ih j

/-- Evaluate a `Bit` given an integer assignment `idx` to `vars`. -/
def bitValFrom (vars : List Bit) (idx : Nat) : Bit → Bool
  | .zero => false
  | .one  => true
  | b =>
    match vars.idxOf? b with
    | some j => idx.testBit j
    | none   => false

theorem bitValFrom_eval (st : Nat → Bool) (ins : List Bit) {b : Bit} (hb : b ∈ ins) :
    bitValFrom (activeBits ins) (bitsVal st (activeBits ins)) b = evalBitAt st b := by
  by_cases hz : b = .zero
  · subst hz; rfl
  · by_cases ho : b = .one
    · subst ho; rfl
    · have hmem : b ∈ activeBits ins := activeBits_mem_of_ne ins hb hz ho
      have hidx : ∃ j, (activeBits ins).idxOf? b = some j := by
        cases h : (activeBits ins).idxOf? b with
        | none =>
          have : b ∉ activeBits ins := List.idxOf?_eq_none_iff.mp h
          contradiction
        | some j => refine ⟨j, rfl⟩
      obtain ⟨j, hj⟩ := hidx
      obtain ⟨hjl, hget, _⟩ := List.idxOf?_eq_some_iff.mp hj
      cases b with
      | zero => contradiction
      | one  => contradiction
      | x | z | net _ =>
        simp only [bitValFrom, hj]
        rw [bitsVal_testBit]
        simp [hjl, hget]

/-- Check if `g` holds for all `i < n`. -/
def allRangeBool (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allRangeBool p n && p n

theorem allRangeBool_iff (p : Nat → Bool) (n : Nat) :
    allRangeBool p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allRangeBool]
  | succ n ih =>
    simp only [allRangeBool, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h1, h2⟩ i hi
      by_cases hlt : i < n
      · apply h1 i hlt
      · have heq : i = n := by omega
        subst heq; apply h2
    · intro h
      refine ⟨fun i hi => h i (by omega), h n (by omega)⟩

/-- Search for a variable `j < vars.length` matching `g` on all `idx < 2^vars.length`. -/
def findProjVar (vars : List Bit) (g : Nat → Bool) (limit : Nat) : Nat → List Bit → Option Bit
  | _, [] => none
  | j, v :: vs =>
    if allRangeBool (fun idx => g idx == idx.testBit j) limit then some v
    else findProjVar vars g limit (j + 1) vs

theorem findProjVar_sound (vars : List Bit) (g : Nat → Bool) (limit : Nat)
    (j : Nat) (vs : List Bit) (b : Bit)
    (hsuf : ∀ k (hk : k < vs.length), ∃ hjk : j + k < vars.length, vars[j + k]'hjk = vs[k]'hk)
    (hres : findProjVar vars g limit j vs = some b) :
    ∃ idxVar, ∃ hidx : idxVar < vars.length, vars[idxVar]'hidx = b ∧
      ∀ idx < limit, g idx = idx.testBit idxVar := by
  induction vs generalizing j with
  | nil => simp [findProjVar] at hres
  | cons v vs ih =>
    simp only [findProjVar] at hres
    split at hres
    · next hall =>
      simp only [Option.some.injEq] at hres
      subst hres
      obtain ⟨h0lt, h0eq⟩ := hsuf 0 (by simp)
      refine ⟨j, by omega, by simpa using h0eq, fun idx hidx => ?_⟩
      have h := (allRangeBool_iff _ _).mp hall idx hidx
      simpa using h
    · apply ih (j + 1) (fun k hk => by
        obtain ⟨hlt, heq⟩ := hsuf (k + 1) (by simp; omega)
        refine ⟨by omega, ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using heq) hres

/-- Check if `g` is constant `false`, constant `true`, or a projection onto one variable in `vars`. -/
def findConstOrVar (vars : List Bit) (g : Nat → Bool) : Option Bit :=
  let lim := 2 ^ vars.length
  if allRangeBool (fun idx => !g idx) lim then some .zero
  else if allRangeBool g lim then some .one
  else findProjVar vars g lim 0 vars

theorem findConstOrVar_sound (st : Nat → Bool) (vars : List Bit) (g : Nat → Bool) (b : Bit)
    (hres : findConstOrVar vars g = some b) :
    evalBitAt st b = g (bitsVal st vars) := by
  have hlt : bitsVal st vars < 2 ^ vars.length := bitsVal_lt st vars
  simp only [findConstOrVar] at hres
  split at hres
  · next h0 =>
    simp only [Option.some.injEq] at hres; subst hres
    have h := (allRangeBool_iff _ _).mp h0 (bitsVal st vars) hlt
    simp [evalBitAt] at h ⊢; apply h
  · split at hres
    · next h1 =>
      simp only [Option.some.injEq] at hres; subst hres
      have h := (allRangeBool_iff _ _).mp h1 (bitsVal st vars) hlt
      simp [evalBitAt, h]
    · obtain ⟨j, hj, hv, hg⟩ := findProjVar_sound vars g (2 ^ vars.length) 0 vars b
        (fun k hk => ⟨by omega, by simp⟩) hres
      rw [hg (bitsVal st vars) hlt, bitsVal_testBit]
      simp [hj, hv]

/-- Emit a native `$lut` cell for truth function `f : List Bool → Bool` over inputs `ins`,
    automatically constant-folding `.zero`/`.one`, deduplicating inputs, and eliding
    constant or identity-wire LUTs! -/
def emitLut (s : GenState) (ins : List Bit) (f : List Bool → Bool) : Bit × GenState :=
  let vars := activeBits ins
  let g : Nat → Bool := fun idx => f (ins.map (bitValFrom vars idx))
  match findConstOrVar vars g with
  | some b => (b, s)
  | none =>
    let w := vars.length
    let mask := maskFromFnAux g (2 ^ w)
    let y : Bit := .net s.nextId
    (y, { nextId := s.nextId + 1, cells := mkLut s!"$gl_{s.nextId}" w mask vars y :: s.cells })

theorem emitLut_extends (s : GenState) (ins : List Bit) (f : List Bool → Bool) :
    GenExtends s (emitLut s ins f).2 := by
  simp only [emitLut]
  split
  · apply GenExtends.refl
  · intro c hc; simp [hc]

theorem emitLut_val {env : NetEnv} {s : GenState} {ins : List Bit} {f : List Bool → Bool}
    (hOk : GenOk env (emitLut s ins f).2) (t : Nat) :
    evalBitAt (env t) (emitLut s ins f).1 = f (ins.map (evalBitAt (env t))) := by
  have hmap : ins.map (bitValFrom (activeBits ins) (bitsVal (env t) (activeBits ins))) =
      ins.map (evalBitAt (env t)) := by
    apply List.map_congr_left
    intro b hb
    apply bitValFrom_eval (env t) ins hb
  simp only [emitLut] at hOk ⊢
  cases hfc : findConstOrVar (activeBits ins) (fun idx => f (ins.map (bitValFrom (activeBits ins) idx))) with
  | some b =>
    simp only [hfc]
    have h := findConstOrVar_sound (env t) (activeBits ins) _ b hfc
    simpa [hmap] using h
  | none =>
    simp only [hfc] at hOk ⊢
    have hc := valid_bit_lut (hOk (mkLut s!"$gl_{s.nextId}" (activeBits ins).length
      (maskFromFnAux (fun idx => f (ins.map (bitValFrom (activeBits ins) idx))) (2 ^ (activeBits ins).length))
      (activeBits ins) (.net s.nextId)) List.mem_cons_self) rfl rfl t
    have hlt : bitsVal (env t) (activeBits ins) < 2 ^ (activeBits ins).length := bitsVal_lt _ _
    rw [hc, maskFromFnAux_testBit]
    simp [hlt, hmap]

/-! ### Arity-Specialized `$lut` Emitters (`emitLut1` .. `emitLut6`) -/

def emitLut1 (s : GenState) (a : Bit) (f : Bool → Bool) : Bit × GenState :=
  emitLut s [a] fun
    | [x] => f x
    | _   => false

def emitLut2 (s : GenState) (a b : Bit) (f : Bool → Bool → Bool) : Bit × GenState :=
  emitLut s [a, b] fun
    | [x, y] => f x y
    | _      => false

def emitLut3 (s : GenState) (a b c : Bit) (f : Bool → Bool → Bool → Bool) : Bit × GenState :=
  emitLut s [a, b, c] fun
    | [x, y, z] => f x y z
    | _         => false

def emitLut4 (s : GenState) (a b c d : Bit)
    (f : Bool → Bool → Bool → Bool → Bool) : Bit × GenState :=
  emitLut s [a, b, c, d] fun
    | [x0, x1, x2, x3] => f x0 x1 x2 x3
    | _                => false

def emitLut5 (s : GenState) (a b c d e : Bit)
    (f : Bool → Bool → Bool → Bool → Bool → Bool) : Bit × GenState :=
  emitLut s [a, b, c, d, e] fun
    | [x0, x1, x2, x3, x4] => f x0 x1 x2 x3 x4
    | _                    => false

def emitLut6 (s : GenState) (a b c d e g : Bit)
    (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bit × GenState :=
  emitLut s [a, b, c, d, e, g] fun
    | [x0, x1, x2, x3, x4, x5] => f x0 x1 x2 x3 x4 x5
    | _                        => false

theorem emitLut1_extends (s : GenState) (a : Bit) (f : Bool → Bool) :
    GenExtends s (emitLut1 s a f).2 := emitLut_extends _ _ _
theorem emitLut2_extends (s : GenState) (a b : Bit) (f : Bool → Bool → Bool) :
    GenExtends s (emitLut2 s a b f).2 := emitLut_extends _ _ _
theorem emitLut3_extends (s : GenState) (a b c : Bit) (f : Bool → Bool → Bool → Bool) :
    GenExtends s (emitLut3 s a b c f).2 := emitLut_extends _ _ _
theorem emitLut4_extends (s : GenState) (a b c d : Bit) (f : Bool → Bool → Bool → Bool → Bool) :
    GenExtends s (emitLut4 s a b c d f).2 := emitLut_extends _ _ _
theorem emitLut5_extends (s : GenState) (a b c d e : Bit)
    (f : Bool → Bool → Bool → Bool → Bool → Bool) :
    GenExtends s (emitLut5 s a b c d e f).2 := emitLut_extends _ _ _
theorem emitLut6_extends (s : GenState) (a b c d e g : Bit)
    (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool) :
    GenExtends s (emitLut6 s a b c d e g f).2 := emitLut_extends _ _ _

theorem emitLut1_val {env : NetEnv} {s : GenState} {a : Bit} {f : Bool → Bool}
    (hOk : GenOk env (emitLut1 s a f).2) (t : Nat) :
    evalBitAt (env t) (emitLut1 s a f).1 = f (evalBitAt (env t) a) :=
  emitLut_val hOk t

theorem emitLut2_val {env : NetEnv} {s : GenState} {a b : Bit} {f : Bool → Bool → Bool}
    (hOk : GenOk env (emitLut2 s a b f).2) (t : Nat) :
    evalBitAt (env t) (emitLut2 s a b f).1 = f (evalBitAt (env t) a) (evalBitAt (env t) b) :=
  emitLut_val hOk t

theorem emitLut3_val {env : NetEnv} {s : GenState} {a b c : Bit}
    {f : Bool → Bool → Bool → Bool}
    (hOk : GenOk env (emitLut3 s a b c f).2) (t : Nat) :
    evalBitAt (env t) (emitLut3 s a b c f).1 =
      f (evalBitAt (env t) a) (evalBitAt (env t) b) (evalBitAt (env t) c) :=
  emitLut_val hOk t

theorem emitLut4_val {env : NetEnv} {s : GenState} {a b c d : Bit}
    {f : Bool → Bool → Bool → Bool → Bool}
    (hOk : GenOk env (emitLut4 s a b c d f).2) (t : Nat) :
    evalBitAt (env t) (emitLut4 s a b c d f).1 =
      f (evalBitAt (env t) a) (evalBitAt (env t) b) (evalBitAt (env t) c)
        (evalBitAt (env t) d) :=
  emitLut_val hOk t

theorem emitLut5_val {env : NetEnv} {s : GenState} {a b c d e : Bit}
    {f : Bool → Bool → Bool → Bool → Bool → Bool}
    (hOk : GenOk env (emitLut5 s a b c d e f).2) (t : Nat) :
    evalBitAt (env t) (emitLut5 s a b c d e f).1 =
      f (evalBitAt (env t) a) (evalBitAt (env t) b) (evalBitAt (env t) c)
        (evalBitAt (env t) d) (evalBitAt (env t) e) :=
  emitLut_val hOk t

theorem emitLut6_val {env : NetEnv} {s : GenState} {a b c d e g : Bit}
    {f : Bool → Bool → Bool → Bool → Bool → Bool → Bool}
    (hOk : GenOk env (emitLut6 s a b c d e g f).2) (t : Nat) :
    evalBitAt (env t) (emitLut6 s a b c d e g f).1 =
      f (evalBitAt (env t) a) (evalBitAt (env t) b) (evalBitAt (env t) c)
        (evalBitAt (env t) d) (evalBitAt (env t) e) (evalBitAt (env t) g) :=
  emitLut_val hOk t

/-! ## 2. Output-Recoverable `1.0` LUT-6/bit Ripple Adder, Subtractor, Add/Sub & Sub-Mux -/

/-- Recover carry-out of a 1-bit full adder from `(x, y, s)` alone! -/
@[simp] def recovCarry (x y s : Bool) : Bool :=
  (x && y) || ((x != y) && !s)

/-- Recover borrow-out of a 1-bit full subtractor from `(x, y, d)` alone! -/
@[simp] def recovBorrow (x y d : Bool) : Bool :=
  (!x && y) || (!(x != y) && d)

theorem recovCarry_spec (x y c : Bool) :
    recovCarry x y (xor (xor x y) c) = ((x && y) || (c && (x != y))) := by
  cases x <;> cases y <;> cases c <;> rfl

theorem recovBorrow_spec (x y b : Bool) :
    recovBorrow x y (xor (xor x y) b) = ((!x && y) || (b && !(x != y))) := by
  cases x <;> cases y <;> cases b <;> rfl

theorem fa_bool_arith (x y c : Bool) :
    b2n (xor (xor x y) c) + 2 * b2n ((x && y) || (c && (x != y))) = b2n x + b2n y + b2n c := by
  cases x <;> cases y <;> cases c <;> decide

theorem fs_bool_arith (x y b : Bool) :
    b2n (xor (xor x y) b) + b2n y + b2n b = b2n x + 2 * b2n ((!x && y) || (b && !(x != y))) := by
  cases x <;> cases y <;> cases b <;> decide

/-- Loop emitting 1 output-recoverable 5-input `$lut` per bit for `X + Y`. -/
def emitRippleAddLoop (s : GenState) (xp yp sp : Bit) (needCout : Bool) :
    List Bit → List Bit → List Bit × Bit × GenState
  | [], _ | _, [] =>
    if needCout then
      let (co, s1) := emitLut3 s xp yp sp recovCarry
      ([], co, s1)
    else
      ([], .zero, s)
  | x :: xs, y :: ys =>
    let (si, s1) := emitLut5 s xp yp sp x y fun a b c xi yi =>
      xor (xor xi yi) (recovCarry a b c)
    let (rest, co, s2) := emitRippleAddLoop s1 x y si needCout xs ys
    (si :: rest, co, s2)

theorem emitRippleAddLoop_spec (s : GenState) (xp yp sp : Bit) (needCout : Bool)
    (xs ys : List Bit) (hlen : xs.length = ys.length) :
    let r := emitRippleAddLoop s xp yp sp needCout xs ys
    GenExtends s r.2.2 ∧ r.1.length = xs.length ∧
    ∀ (env : NetEnv), GenOk env r.2.2 → ∀ t,
      let cin := recovCarry (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) sp)
      if needCout then
        bitsVal (env t) r.1 + 2 ^ xs.length * b2n (evalBitAt (env t) r.2.1) =
          bitsVal (env t) xs + bitsVal (env t) ys + b2n cin
      else
        bitsVal (env t) r.1 = (bitsVal (env t) xs + bitsVal (env t) ys + b2n cin) % 2 ^ xs.length := by
  induction xs generalizing s xp yp sp ys with
  | nil =>
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      cases needCout with
      | false =>
        refine ⟨GenExtends.refl s, rfl, fun env _ t => by simp [emitRippleAddLoop, bitsVal, Nat.mod_one]⟩
      | true =>
        refine ⟨emitLut3_extends _ _ _ _ _, rfl, fun env hOk t => ?_⟩
        simp only [emitRippleAddLoop, ↓reduceIte, bitsVal, List.length_nil, Nat.pow_zero,
          Nat.one_mul, Nat.zero_add] at hOk ⊢
        rw [emitLut3_val hOk t]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simp at hlen; omega
      simp only [emitRippleAddLoop]
      set si_s1 := emitLut5 s xp yp sp x y fun a b c xi yi => xor (xor xi yi) (recovCarry a b c)
      have hRec := ih si_s1.2 x y si_s1.1 ys hlen'
      set r := emitRippleAddLoop si_s1.2 x y si_s1.1 needCout xs ys
      refine ⟨(emitLut5_extends _ _ _ _ _ _ _).trans hRec.1, by simp [hRec.2.1], fun env hOk t => ?_⟩
      have hOk1 : GenOk env si_s1.2 := hOk.of_extends hRec.1
      have hsi : evalBitAt (env t) si_s1.1 =
          xor (xor (evalBitAt (env t) x) (evalBitAt (env t) y))
              (recovCarry (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) sp)) :=
        emitLut5_val hOk1 t
      have hcNext : recovCarry (evalBitAt (env t) x) (evalBitAt (env t) y) (evalBitAt (env t) si_s1.1) =
          ((evalBitAt (env t) x && evalBitAt (env t) y) ||
           (recovCarry (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) sp) &&
            (evalBitAt (env t) x != evalBitAt (env t) y))) := by
        rw [hsi]; apply recovCarry_spec
      have hfa := fa_bool_arith (evalBitAt (env t) x) (evalBitAt (env t) y)
        (recovCarry (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) sp))
      have hIH := hRec.2.2 env hOk t
      cases needCout with
      | true =>
        simp only [↓reduceIte] at hIH ⊢
        simp only [bitsVal, List.length_cons, Nat.pow_succ, hsi]
        rw [hcNext] at hIH
        grind
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hIH ⊢
        simp only [bitsVal, List.length_cons, Nat.pow_succ, hsi]
        rw [hcNext] at hIH
        rw [hIH]
        set cin := recovCarry (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) sp)
        set co0 := (evalBitAt (env t) x && evalBitAt (env t) y) || (cin && (evalBitAt (env t) x != evalBitAt (env t) y))
        set s0 := xor (xor (evalBitAt (env t) x) (evalBitAt (env t) y)) cin
        have hs0lt : b2n s0 < 2 := by cases s0 <;> decide
        have hEq : b2n (evalBitAt (env t) x) + 2 * bitsVal (env t) xs +
            (b2n (evalBitAt (env t) y) + 2 * bitsVal (env t) ys) + b2n cin =
            b2n s0 + 2 * (bitsVal (env t) xs + bitsVal (env t) ys + b2n co0) := by omega
        rw [hEq, Nat.mul_comm (2 ^ xs.length) 2]
        have hmod : ∀ a b k : Nat, a < 2 → (a + 2 * b) % (2 * k) = a + 2 * (b % k) := by
          intro a b k ha
          have hk := Nat.div_add_mod b k
          have h1 : a + 2 * b = a + 2 * (b % k) + (2 * k) * (b / k) := by grind
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have hlt : a + 2 * (b % k) < 2 * k := by
              have := Nat.mod_lt b (Nat.pos_of_ne_zero hk0); omega
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        symm; apply hmod _ _ _ hs0lt

/-- `1.0` LUT-6/bit output-recoverable ripple adder `X + Y + cin`. -/
def emitRippleAddLut (s : GenState) (xs ys : List Bit) (cin : Bit := .zero)
    (needCout : Bool := false) : List Bit × Bit × GenState :=
  match xs, ys with
  | [], _ | _, [] => ([], cin, s)
  | x :: xs', y :: ys' =>
    let (s0, s1) := emitLut3 s x y cin fun a b c => xor (xor a b) c
    let (rest, co, s2) := emitRippleAddLoop s1 x y s0 needCout xs' ys'
    (s0 :: rest, co, s2)

theorem emitRippleAddLut_spec (s : GenState) (xs ys : List Bit) (cin : Bit) (needCout : Bool)
    (hlen : xs.length = ys.length) :
    let r := emitRippleAddLut s xs ys cin needCout
    GenExtends s r.2.2 ∧ r.1.length = xs.length ∧
    ∀ (env : NetEnv), GenOk env r.2.2 → ∀ t,
      if needCout then
        bitsVal (env t) r.1 + 2 ^ xs.length * b2n (evalBitAt (env t) r.2.1) =
          bitsVal (env t) xs + bitsVal (env t) ys + b2n (evalBitAt (env t) cin)
      else
        bitsVal (env t) r.1 =
          (bitsVal (env t) xs + bitsVal (env t) ys + b2n (evalBitAt (env t) cin)) % 2 ^ xs.length := by
  cases xs with
  | nil =>
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      cases needCout <;> refine ⟨GenExtends.refl s, rfl, fun env _ t => by simp [emitRippleAddLut, bitsVal, Nat.mod_one]⟩
  | cons x xs' =>
    cases ys with
    | nil => simp at hlen
    | cons y ys' =>
      have hlen' : xs'.length = ys'.length := by simp at hlen; omega
      simp only [emitRippleAddLut]
      set s0_s1 := emitLut3 s x y cin fun a b c => xor (xor a b) c
      have hLoop := emitRippleAddLoop_spec s0_s1.2 x y s0_s1.1 needCout xs' ys' hlen'
      set r := emitRippleAddLoop s0_s1.2 x y s0_s1.1 needCout xs' ys'
      refine ⟨(emitLut3_extends _ _ _ _ _).trans hLoop.1, by simp [hLoop.2.1], fun env hOk t => ?_⟩
      have hOk1 : GenOk env s0_s1.2 := hOk.of_extends hLoop.1
      have hs0 : evalBitAt (env t) s0_s1.1 =
          xor (xor (evalBitAt (env t) x) (evalBitAt (env t) y)) (evalBitAt (env t) cin) :=
        emitLut3_val hOk1 t
      have hc0 : recovCarry (evalBitAt (env t) x) (evalBitAt (env t) y) (evalBitAt (env t) s0_s1.1) =
          ((evalBitAt (env t) x && evalBitAt (env t) y) ||
           (evalBitAt (env t) cin && (evalBitAt (env t) x != evalBitAt (env t) y))) := by
        rw [hs0]; apply recovCarry_spec
      have hfa := fa_bool_arith (evalBitAt (env t) x) (evalBitAt (env t) y) (evalBitAt (env t) cin)
      have hIH := hLoop.2.2 env hOk t
      cases needCout with
      | true =>
        simp only [↓reduceIte] at hIH ⊢
        simp only [bitsVal, List.length_cons, Nat.pow_succ, hs0]
        rw [hc0] at hIH
        grind
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hIH ⊢
        simp only [bitsVal, List.length_cons, Nat.pow_succ, hs0]
        rw [hc0] at hIH
        rw [hIH]
        set co0 := (evalBitAt (env t) x && evalBitAt (env t) y) ||
                   (evalBitAt (env t) cin && (evalBitAt (env t) x != evalBitAt (env t) y))
        set s0v := xor (xor (evalBitAt (env t) x) (evalBitAt (env t) y)) (evalBitAt (env t) cin)
        have hs0lt : b2n s0v < 2 := by cases s0v <;> decide
        have hEq : b2n (evalBitAt (env t) x) + 2 * bitsVal (env t) xs' +
            (b2n (evalBitAt (env t) y) + 2 * bitsVal (env t) ys') + b2n (evalBitAt (env t) cin) =
            b2n s0v + 2 * (bitsVal (env t) xs' + bitsVal (env t) ys' + b2n co0) := by omega
        rw [hEq, Nat.mul_comm (2 ^ xs'.length) 2]
        have hmod : ∀ a b k : Nat, a < 2 → (a + 2 * b) % (2 * k) = a + 2 * (b % k) := by
          intro a b k ha
          have hk := Nat.div_add_mod b k
          have h1 : a + 2 * b = a + 2 * (b % k) + (2 * k) * (b / k) := by grind
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have hlt : a + 2 * (b % k) < 2 * k := by
              have := Nat.mod_lt b (Nat.pos_of_ne_zero hk0); omega
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        symm; apply hmod _ _ _ hs0lt

/-- Loop emitting 1 output-recoverable 5-input `$lut` per bit for `X - Y` (ZERO inverters!). -/
def emitRippleSubLoop (s : GenState) (xp yp dp : Bit) :
    List Bit → List Bit → List Bit × Bit × GenState
  | [], _ | _, [] => ([], .zero, s)
  | x :: xs, y :: ys =>
    let (di, s1) := emitLut5 s xp yp dp x y fun a b c xi yi =>
      xor (xor xi yi) (recovBorrow a b c)
    let (rest, bo, s2) := emitRippleSubLoop s1 x y di xs ys
    (di :: rest, bo, s2)

theorem emitRippleSubLoop_spec (s : GenState) (xp yp dp : Bit) (xs ys : List Bit)
    (hlen : xs.length = ys.length) :
    let r := emitRippleSubLoop s xp yp dp xs ys
    GenExtends s r.2.2 ∧ r.1.length = xs.length ∧
    ∀ (env : NetEnv), GenOk env r.2.2 → ∀ t,
      let bin := recovBorrow (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) dp)
      (bitsVal (env t) r.1 + bitsVal (env t) ys + b2n bin) % 2 ^ xs.length =
        bitsVal (env t) xs % 2 ^ xs.length := by
  induction xs generalizing s xp yp dp ys with
  | nil =>
    cases ys with
    | cons _ _ => simp at hlen
    | nil => refine ⟨GenExtends.refl s, rfl, fun env _ t => by simp [emitRippleSubLoop, bitsVal, Nat.mod_one]⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simp at hlen; omega
      simp only [emitRippleSubLoop]
      set di_s1 := emitLut5 s xp yp dp x y fun a b c xi yi => xor (xor xi yi) (recovBorrow a b c)
      have hRec := ih di_s1.2 x y di_s1.1 ys hlen'
      refine ⟨(emitLut5_extends _ _ _ _ _ _ _).trans hRec.1, by simp [hRec.2.1], fun env hOk t => ?_⟩
      have hOk1 : GenOk env di_s1.2 := hOk.of_extends hRec.1
      have hdi : evalBitAt (env t) di_s1.1 =
          xor (xor (evalBitAt (env t) x) (evalBitAt (env t) y))
              (recovBorrow (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) dp)) :=
        emitLut5_val hOk1 t
      have hbNext : recovBorrow (evalBitAt (env t) x) (evalBitAt (env t) y) (evalBitAt (env t) di_s1.1) =
          ((!evalBitAt (env t) x && evalBitAt (env t) y) ||
           (recovBorrow (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) dp) &&
            !(evalBitAt (env t) x != evalBitAt (env t) y))) := by
        rw [hdi]; apply recovBorrow_spec
      have hfs := fs_bool_arith (evalBitAt (env t) x) (evalBitAt (env t) y)
        (recovBorrow (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) dp))
      have hIH := hRec.2.2 env hOk t
      rw [hbNext] at hIH
      set bin := recovBorrow (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) dp)
      set bo0 := (!evalBitAt (env t) x && evalBitAt (env t) y) || (bin && !(evalBitAt (env t) x != evalBitAt (env t) y))
      set d0 := xor (xor (evalBitAt (env t) x) (evalBitAt (env t) y)) bin
      simp only [bitsVal, List.length_cons, Nat.pow_succ, hdi]
      have hL : b2n d0 + 2 * bitsVal (env t) (emitRippleSubLoop di_s1.2 x y di_s1.1 xs ys).1 +
          (b2n (evalBitAt (env t) y) + 2 * bitsVal (env t) ys) + b2n bin =
          b2n (evalBitAt (env t) x) +
          2 * (bitsVal (env t) (emitRippleSubLoop di_s1.2 x y di_s1.1 xs ys).1 + bitsVal (env t) ys + b2n bo0) := by
        omega
      rw [hL, Nat.mul_comm (2 ^ xs.length) 2]
      have hxlt : b2n (evalBitAt (env t) x) < 2 := by cases evalBitAt (env t) x <;> decide
      have hmod : ∀ a b k : Nat, a < 2 → (a + 2 * b) % (2 * k) = a + 2 * (b % k) := by
        intro a b k ha
        have hk := Nat.div_add_mod b k
        have h1 : a + 2 * b = a + 2 * (b % k) + (2 * k) * (b / k) := by grind
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hlt : a + 2 * (b % k) < 2 * k := by
            have := Nat.mod_lt b (Nat.pos_of_ne_zero hk0); omega
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [hmod _ _ _ hxlt, hmod _ _ _ hxlt, hIH]

/-- `1.0` LUT-6/bit zero-inverter output-recoverable ripple subtractor `X - Y` (mod `2^W`). -/
def emitRippleSubLut (s : GenState) (xs ys : List Bit) : List Bit × GenState :=
  match xs, ys with
  | [], _ | _, [] => ([], s)
  | x :: xs', y :: ys' =>
    let (d0, s1) := emitLut2 s x y xor
    let (rest, _, s2) := emitRippleSubLoop s1 x y d0 xs' ys'
    (d0 :: rest, s2)

theorem emitRippleSubLut_spec (s : GenState) (xs ys : List Bit) (hlen : xs.length = ys.length) :
    let r := emitRippleSubLut s xs ys
    GenExtends s r.2 ∧ r.1.length = xs.length ∧
    ∀ (env : NetEnv), GenOk env r.2 → ∀ t,
      (bitsVal (env t) r.1 + bitsVal (env t) ys) % 2 ^ xs.length =
        bitsVal (env t) xs % 2 ^ xs.length := by
  cases xs with
  | nil =>
    cases ys with
    | cons _ _ => simp at hlen
    | nil => refine ⟨GenExtends.refl s, rfl, fun env _ t => by simp [emitRippleSubLut, bitsVal]⟩
  | cons x xs' =>
    cases ys with
    | nil => simp at hlen
    | cons y ys' =>
      have hlen' : xs'.length = ys'.length := by simp at hlen; omega
      simp only [emitRippleSubLut]
      set d0_s1 := emitLut2 s x y xor
      have hLoop := emitRippleSubLoop_spec d0_s1.2 x y d0_s1.1 xs' ys' hlen'
      refine ⟨(emitLut2_extends _ _ _ _).trans hLoop.1, by simp [hLoop.2.1], fun env hOk t => ?_⟩
      have hOk1 : GenOk env d0_s1.2 := hOk.of_extends hLoop.1
      have hd0 : evalBitAt (env t) d0_s1.1 = xor (evalBitAt (env t) x) (evalBitAt (env t) y) :=
        emitLut2_val hOk1 t
      have hb0 : recovBorrow (evalBitAt (env t) x) (evalBitAt (env t) y) (evalBitAt (env t) d0_s1.1) =
          (!evalBitAt (env t) x && evalBitAt (env t) y) := by
        rw [hd0]; cases evalBitAt (env t) x <;> cases evalBitAt (env t) y <;> rfl
      have hIH := hLoop.2.2 env hOk t
      rw [hb0] at hIH
      have hfs0 : b2n (xor (evalBitAt (env t) x) (evalBitAt (env t) y)) + b2n (evalBitAt (env t) y) =
          b2n (evalBitAt (env t) x) + 2 * b2n (!evalBitAt (env t) x && evalBitAt (env t) y) := by
        cases evalBitAt (env t) x <;> cases evalBitAt (env t) y <;> decide
      simp only [bitsVal, List.length_cons, Nat.pow_succ, hd0]
      have hL : b2n (xor (evalBitAt (env t) x) (evalBitAt (env t) y)) +
          2 * bitsVal (env t) (emitRippleSubLoop d0_s1.2 x y d0_s1.1 xs' ys').1 +
          (b2n (evalBitAt (env t) y) + 2 * bitsVal (env t) ys') =
          b2n (evalBitAt (env t) x) +
          2 * (bitsVal (env t) (emitRippleSubLoop d0_s1.2 x y d0_s1.1 xs' ys').1 +
               bitsVal (env t) ys' + b2n (!evalBitAt (env t) x && evalBitAt (env t) y)) := by omega
      rw [hL, Nat.mul_comm (2 ^ xs'.length) 2]
      have hxlt : b2n (evalBitAt (env t) x) < 2 := by cases evalBitAt (env t) x <;> decide
      have hmod : ∀ a b k : Nat, a < 2 → (a + 2 * b) % (2 * k) = a + 2 * (b % k) := by
        intro a b k ha
        have hk := Nat.div_add_mod b k
        have h1 : a + 2 * b = a + 2 * (b % k) + (2 * k) * (b / k) := by grind
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hlt : a + 2 * (b % k) < 2 * k := by
            have := Nat.mod_lt b (Nat.pos_of_ne_zero hk0); omega
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [hmod _ _ _ hxlt, hmod _ _ _ hxlt, hIH]

/-- `1.0` LUT-6/bit conditional add/sub (`subMode ? X - Y : X + Y`, mod `2^W`), with optional
    negation of the MSB output bit (`negTop = true` emits `!(sign)` directly for `sqrt_size`
    with ZERO inverter LUTs!). -/
@[simp] def recovAddSub (sub x y r : Bool) : Bool :=
  if sub then recovBorrow x y r else recovCarry x y r

def emitAddSubLoop (s : GenState) (xp yp rp subMode : Bit) (negTop : Bool) :
    List Bit → List Bit → List Bit × GenState
  | [], _ | _, [] => ([], s)
  | [x], [y] =>
    let (ri, s1) := emitLut6 s xp yp rp x y subMode fun a b c xi yi sm =>
      let raw := xor (xor xi yi) (recovAddSub sm a b c)
      if negTop then !raw else raw
    ([ri], s1)
  | x :: xs, y :: ys =>
    let (ri, s1) := emitLut6 s xp yp rp x y subMode fun a b c xi yi sm =>
      xor (xor xi yi) (recovAddSub sm a b c)
    let (rest, s2) := emitAddSubLoop s1 x y ri subMode negTop xs ys
    (ri :: rest, s2)

/-- Undo the optional MSB negation in the semantic spec. -/
def undoNegTop (negTop : Bool) (st : Nat → Bool) : List Bit → Nat
  | [] => 0
  | [b] => b2n (if negTop then !evalBitAt st b else evalBitAt st b)
  | b :: bs => b2n (evalBitAt st b) + 2 * undoNegTop negTop st bs

theorem undoNegTop_false (st : Nat → Bool) (bs : List Bit) :
    undoNegTop false st bs = bitsVal st bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil => simp [undoNegTop, bitsVal]
    | cons b2 bs2 => simp only [undoNegTop, bitsVal, ih]

theorem undoNegTop_topBit (st : Nat → Bool) (bs : List Bit) (hne : bs ≠ []) :
    (undoNegTop true st bs).testBit (bs.length - 1) = !evalBitAt st (bs.getLast hne) := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [undoNegTop, List.length_singleton, Nat.sub_self, List.getLast_singleton, b2n]
      cases evalBitAt st b <;> decide
    | cons b2 bs2 =>
      simp only [undoNegTop, List.length_cons, Nat.add_sub_cancel, List.getLast_cons_cons]
      have hdiv : (b2n (evalBitAt st b) + 2 * undoNegTop true st (b2 :: bs2)) / 2 =
          undoNegTop true st (b2 :: bs2) := by
        cases evalBitAt st b <;> simp [b2n] <;> omega
      rw [Nat.testBit_succ, hdiv]
      simpa using ih (by simp)

theorem undoNegTop_lt (negTop : Bool) (st : Nat → Bool) (bs : List Bit) :
    undoNegTop negTop st bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [undoNegTop]
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [undoNegTop, List.length_singleton, Nat.pow_one, b2n]
      cases negTop <;> cases evalBitAt st b <;> decide
    | cons b2 bs2 =>
      simp only [undoNegTop, List.length_cons, Nat.pow_succ, b2n] at ih ⊢
      cases evalBitAt st b <;> simp <;> omega

theorem emitAddSubLoop_spec (s : GenState) (xp yp rp subMode : Bit) (negTop : Bool)
    (xs ys : List Bit) (hlen : xs.length = ys.length) :
    let r := emitAddSubLoop s xp yp rp subMode negTop xs ys
    GenExtends s r.2 ∧ r.1.length = xs.length ∧
    ∀ (env : NetEnv), GenOk env r.2 → ∀ t,
      let sm := evalBitAt (env t) subMode
      let cin := recovAddSub sm (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) rp)
      if sm then
        (undoNegTop negTop (env t) r.1 + bitsVal (env t) ys + b2n cin) % 2 ^ xs.length =
          bitsVal (env t) xs % 2 ^ xs.length
      else
        undoNegTop negTop (env t) r.1 =
          (bitsVal (env t) xs + bitsVal (env t) ys + b2n cin) % 2 ^ xs.length := by
  induction xs generalizing s xp yp rp ys with
  | nil =>
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨GenExtends.refl s, rfl, fun env _ t => ?_⟩
      cases evalBitAt (env t) subMode <;> simp [emitAddSubLoop, undoNegTop, bitsVal, Nat.mod_one]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      cases xs with
      | nil =>
        cases ys with
        | cons _ _ => simp at hlen
        | nil =>
          simp only [emitAddSubLoop]
          refine ⟨emitLut6_extends _ _ _ _ _ _ _ _, rfl, fun env hOk t => ?_⟩
          have hri := emitLut6_val hOk t
          simp only [undoNegTop, bitsVal, List.length_singleton, Nat.pow_one, hri, Nat.mul_zero, Nat.add_zero]
          cases evalBitAt (env t) subMode <;> cases negTop <;>
            cases evalBitAt (env t) x <;> cases evalBitAt (env t) y <;>
            cases evalBitAt (env t) xp <;> cases evalBitAt (env t) yp <;> cases evalBitAt (env t) rp <;>
            decide
      | cons x2 xs2 =>
        cases ys with
        | nil => simp at hlen
        | cons y2 ys2 =>
          have hlen' : (x2 :: xs2).length = (y2 :: ys2).length := by simp at hlen ⊢; omega
          simp only [emitAddSubLoop]
          set ri_s1 := emitLut6 s xp yp rp x y subMode fun a b c xi yi sm =>
            xor (xor xi yi) (recovAddSub sm a b c)
          have hRec := ih ri_s1.2 x y ri_s1.1 (y2 :: ys2) hlen'
          set r := emitAddSubLoop ri_s1.2 x y ri_s1.1 subMode negTop (x2 :: xs2) (y2 :: ys2)
          have hne : r.1 ≠ [] := by
            intro h; have := hRec.2.1; rw [h] at this; simp at this
          refine ⟨(emitLut6_extends _ _ _ _ _ _ _ _).trans hRec.1, by simp [hRec.2.1], fun env hOk t => ?_⟩
          have hOk1 : GenOk env ri_s1.2 := hOk.of_extends hRec.1
          have hri : evalBitAt (env t) ri_s1.1 =
              xor (xor (evalBitAt (env t) x) (evalBitAt (env t) y))
                  (recovAddSub (evalBitAt (env t) subMode) (evalBitAt (env t) xp)
                    (evalBitAt (env t) yp) (evalBitAt (env t) rp)) :=
            emitLut6_val hOk1 t
          have hIH := hRec.2.2 env hOk t
          have hundo : undoNegTop negTop (env t) (ri_s1.1 :: r.1) =
              b2n (evalBitAt (env t) ri_s1.1) + 2 * undoNegTop negTop (env t) r.1 := by
            cases hr : r.1 with
            | nil => contradiction
            | cons _ _ => rfl
          have hmod : ∀ a b k : Nat, a < 2 → (a + 2 * b) % (2 * k) = a + 2 * (b % k) := by
            intro a b k ha
            have hk := Nat.div_add_mod b k
            have h1 : a + 2 * b = a + 2 * (b % k) + (2 * k) * (b / k) := by grind
            by_cases hk0 : k = 0
            · subst hk0; simp
            · have hlt : a + 2 * (b % k) < 2 * k := by
                have := Nat.mod_lt b (Nat.pos_of_ne_zero hk0); omega
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
          set xs' := x2 :: xs2
          set ys' := y2 :: ys2
          cases hsm : evalBitAt (env t) subMode with
          | true =>
            simp only [hsm, ↓reduceIte, recovAddSub] at hIH hri ⊢
            rw [hundo]
            have hbNext : recovBorrow (evalBitAt (env t) x) (evalBitAt (env t) y) (evalBitAt (env t) ri_s1.1) =
                ((!evalBitAt (env t) x && evalBitAt (env t) y) ||
                 (recovBorrow (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) rp) &&
                  !(evalBitAt (env t) x != evalBitAt (env t) y))) := by
              rw [hri]; apply recovBorrow_spec
            have hfs := fs_bool_arith (evalBitAt (env t) x) (evalBitAt (env t) y)
              (recovBorrow (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) rp))
            rw [hbNext] at hIH
            rw [show (x :: xs').length = xs'.length + 1 by rfl, Nat.pow_succ,
                show bitsVal (env t) (x :: xs') = b2n (evalBitAt (env t) x) + 2 * bitsVal (env t) xs' by rfl,
                show bitsVal (env t) (y :: ys') = b2n (evalBitAt (env t) y) + 2 * bitsVal (env t) ys' by rfl, hri]
            set bin := recovBorrow (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) rp)
            set bo0 := (!evalBitAt (env t) x && evalBitAt (env t) y) ||
                       (bin && !(evalBitAt (env t) x != evalBitAt (env t) y))
            have hL : b2n (xor (xor (evalBitAt (env t) x) (evalBitAt (env t) y)) bin) +
                2 * undoNegTop negTop (env t) r.1 + (b2n (evalBitAt (env t) y) + 2 * bitsVal (env t) ys') + b2n bin =
                b2n (evalBitAt (env t) x) + 2 * (undoNegTop negTop (env t) r.1 + bitsVal (env t) ys' + b2n bo0) := by
              omega
            have hxlt : b2n (evalBitAt (env t) x) < 2 := by cases evalBitAt (env t) x <;> decide
            rw [hL, Nat.mul_comm (2 ^ xs'.length) 2, hmod _ _ _ hxlt, hmod _ _ _ hxlt, hIH]
          | false =>
            simp only [hsm, Bool.false_eq_true, ↓reduceIte, recovAddSub] at hIH hri ⊢
            rw [hundo]
            have hcNext : recovCarry (evalBitAt (env t) x) (evalBitAt (env t) y) (evalBitAt (env t) ri_s1.1) =
                ((evalBitAt (env t) x && evalBitAt (env t) y) ||
                 (recovCarry (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) rp) &&
                  (evalBitAt (env t) x != evalBitAt (env t) y))) := by
              rw [hri]; apply recovCarry_spec
            have hfa := fa_bool_arith (evalBitAt (env t) x) (evalBitAt (env t) y)
              (recovCarry (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) rp))
            rw [hcNext] at hIH
            rw [show (x :: xs').length = xs'.length + 1 by rfl, Nat.pow_succ,
                show bitsVal (env t) (x :: xs') = b2n (evalBitAt (env t) x) + 2 * bitsVal (env t) xs' by rfl,
                show bitsVal (env t) (y :: ys') = b2n (evalBitAt (env t) y) + 2 * bitsVal (env t) ys' by rfl, hri, hIH]
            set cin := recovCarry (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) rp)
            set co0 := (evalBitAt (env t) x && evalBitAt (env t) y) ||
                       (cin && (evalBitAt (env t) x != evalBitAt (env t) y))
            set s0 := xor (xor (evalBitAt (env t) x) (evalBitAt (env t) y)) cin
            have hs0lt : b2n s0 < 2 := by cases s0 <;> decide
            have hEq : b2n (evalBitAt (env t) x) + 2 * bitsVal (env t) xs' +
                (b2n (evalBitAt (env t) y) + 2 * bitsVal (env t) ys') + b2n cin =
                b2n s0 + 2 * (bitsVal (env t) xs' + bitsVal (env t) ys' + b2n co0) := by omega
            rw [hEq, Nat.mul_comm (2 ^ xs'.length) 2, hmod _ _ _ hs0lt]

/-- `1.0` LUT-6/bit conditional add/sub (`subMode ? X - Y : X + Y`, mod `2^W`). -/
def emitAddSubLut (s : GenState) (xs ys : List Bit) (subMode : Bit) (negTop : Bool := false) :
    List Bit × GenState :=
  match xs, ys with
  | [], _ | _, [] => ([], s)
  | [x], [y] =>
    let (r0, s1) := emitLut2 s x y fun a b => if negTop then !(xor a b) else xor a b
    ([r0], s1)
  | x :: xs', y :: ys' =>
    let (r0, s1) := emitLut2 s x y xor
    let (rest, s2) := emitAddSubLoop s1 x y r0 subMode negTop xs' ys'
    (r0 :: rest, s2)

theorem emitAddSubLut_spec (s : GenState) (xs ys : List Bit) (subMode : Bit) (negTop : Bool)
    (hlen : xs.length = ys.length) :
    let r := emitAddSubLut s xs ys subMode negTop
    GenExtends s r.2 ∧ r.1.length = xs.length ∧
    ∀ (env : NetEnv), GenOk env r.2 → ∀ t,
      if evalBitAt (env t) subMode then
        (undoNegTop negTop (env t) r.1 + bitsVal (env t) ys) % 2 ^ xs.length =
          bitsVal (env t) xs % 2 ^ xs.length
      else
        undoNegTop negTop (env t) r.1 =
          (bitsVal (env t) xs + bitsVal (env t) ys) % 2 ^ xs.length := by
  cases xs with
  | nil =>
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨GenExtends.refl s, rfl, fun env _ t => ?_⟩
      cases evalBitAt (env t) subMode <;> simp [emitAddSubLut, undoNegTop, bitsVal]
  | cons x xs' =>
    cases ys with
    | nil => simp at hlen
    | cons y ys' =>
      cases xs' with
      | nil =>
        cases ys' with
        | cons _ _ => simp at hlen
        | nil =>
          simp only [emitAddSubLut]
          refine ⟨emitLut2_extends _ _ _ _, rfl, fun env hOk t => ?_⟩
          have hr0 := emitLut2_val hOk t
          simp only [undoNegTop, bitsVal, List.length_singleton, Nat.pow_one, hr0, Nat.mul_zero, Nat.add_zero]
          cases evalBitAt (env t) subMode <;> cases negTop <;>
            cases evalBitAt (env t) x <;> cases evalBitAt (env t) y <;> decide
      | cons x2 xs2 =>
        cases ys' with
        | nil => simp at hlen
        | cons y2 ys2 =>
          have hlen' : (x2 :: xs2).length = (y2 :: ys2).length := by simp at hlen ⊢; omega
          simp only [emitAddSubLut]
          set r0_s1 := emitLut2 s x y xor
          have hLoop := emitAddSubLoop_spec r0_s1.2 x y r0_s1.1 subMode negTop (x2 :: xs2) (y2 :: ys2) hlen'
          set r := emitAddSubLoop r0_s1.2 x y r0_s1.1 subMode negTop (x2 :: xs2) (y2 :: ys2)
          have hne : r.1 ≠ [] := by
            intro h; have := hLoop.2.1; rw [h] at this; simp at this
          refine ⟨(emitLut2_extends _ _ _ _).trans hLoop.1, by simp [hLoop.2.1], fun env hOk t => ?_⟩
          have hOk1 : GenOk env r0_s1.2 := hOk.of_extends hLoop.1
          have hr0 : evalBitAt (env t) r0_s1.1 = xor (evalBitAt (env t) x) (evalBitAt (env t) y) :=
            emitLut2_val hOk1 t
          have hIH := hLoop.2.2 env hOk t
          have hundo : undoNegTop negTop (env t) (r0_s1.1 :: r.1) =
              b2n (evalBitAt (env t) r0_s1.1) + 2 * undoNegTop negTop (env t) r.1 := by
            cases hr : r.1 with
            | nil => contradiction
            | cons _ _ => rfl
          have hmod : ∀ a b k : Nat, a < 2 → (a + 2 * b) % (2 * k) = a + 2 * (b % k) := by
            intro a b k ha
            have hk := Nat.div_add_mod b k
            have h1 : a + 2 * b = a + 2 * (b % k) + (2 * k) * (b / k) := by grind
            by_cases hk0 : k = 0
            · subst hk0; simp
            · have hlt : a + 2 * (b % k) < 2 * k := by
                have := Nat.mod_lt b (Nat.pos_of_ne_zero hk0); omega
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
          set xs_t := x2 :: xs2
          set ys_t := y2 :: ys2
          cases hsm : evalBitAt (env t) subMode with
          | true =>
            simp only [hsm, ↓reduceIte, recovAddSub] at hIH ⊢
            rw [hundo]
            have hb0 : recovBorrow (evalBitAt (env t) x) (evalBitAt (env t) y) (evalBitAt (env t) r0_s1.1) =
                (!evalBitAt (env t) x && evalBitAt (env t) y) := by
              rw [hr0]; cases evalBitAt (env t) x <;> cases evalBitAt (env t) y <;> rfl
            rw [hb0] at hIH
            have hfs0 : b2n (xor (evalBitAt (env t) x) (evalBitAt (env t) y)) + b2n (evalBitAt (env t) y) =
                b2n (evalBitAt (env t) x) + 2 * b2n (!evalBitAt (env t) x && evalBitAt (env t) y) := by
              cases evalBitAt (env t) x <;> cases evalBitAt (env t) y <;> decide
            rw [show (x :: xs_t).length = xs_t.length + 1 by rfl, Nat.pow_succ,
                show bitsVal (env t) (x :: xs_t) = b2n (evalBitAt (env t) x) + 2 * bitsVal (env t) xs_t by rfl,
                show bitsVal (env t) (y :: ys_t) = b2n (evalBitAt (env t) y) + 2 * bitsVal (env t) ys_t by rfl, hr0]
            have hL : b2n (xor (evalBitAt (env t) x) (evalBitAt (env t) y)) + 2 * undoNegTop negTop (env t) r.1 +
                (b2n (evalBitAt (env t) y) + 2 * bitsVal (env t) ys_t) =
                b2n (evalBitAt (env t) x) + 2 * (undoNegTop negTop (env t) r.1 + bitsVal (env t) ys_t +
                b2n (!evalBitAt (env t) x && evalBitAt (env t) y)) := by omega
            have hxlt : b2n (evalBitAt (env t) x) < 2 := by cases evalBitAt (env t) x <;> decide
            rw [hL, Nat.mul_comm (2 ^ xs_t.length) 2, hmod _ _ _ hxlt, hmod _ _ _ hxlt, hIH]
          | false =>
            simp only [hsm, Bool.false_eq_true, ↓reduceIte, recovAddSub] at hIH ⊢
            rw [hundo]
            have hc0 : recovCarry (evalBitAt (env t) x) (evalBitAt (env t) y) (evalBitAt (env t) r0_s1.1) =
                (evalBitAt (env t) x && evalBitAt (env t) y) := by
              rw [hr0]; cases evalBitAt (env t) x <;> cases evalBitAt (env t) y <;> rfl
            rw [hc0] at hIH
            have hfa0 : b2n (xor (evalBitAt (env t) x) (evalBitAt (env t) y)) +
                2 * b2n (evalBitAt (env t) x && evalBitAt (env t) y) =
                b2n (evalBitAt (env t) x) + b2n (evalBitAt (env t) y) := by
              cases evalBitAt (env t) x <;> cases evalBitAt (env t) y <;> decide
            rw [show (x :: xs_t).length = xs_t.length + 1 by rfl, Nat.pow_succ,
                show bitsVal (env t) (x :: xs_t) = b2n (evalBitAt (env t) x) + 2 * bitsVal (env t) xs_t by rfl,
                show bitsVal (env t) (y :: ys_t) = b2n (evalBitAt (env t) y) + 2 * bitsVal (env t) ys_t by rfl, hr0, hIH]
            set s0 := xor (evalBitAt (env t) x) (evalBitAt (env t) y)
            have hs0lt : b2n s0 < 2 := by cases s0 <;> decide
            have hEq : b2n (evalBitAt (env t) x) + 2 * bitsVal (env t) xs_t +
                (b2n (evalBitAt (env t) y) + 2 * bitsVal (env t) ys_t) =
                b2n s0 + 2 * (bitsVal (env t) xs_t + bitsVal (env t) ys_t +
                b2n (evalBitAt (env t) x && evalBitAt (env t) y)) := by omega
            rw [hEq, Nat.mul_comm (2 ^ xs_t.length) 2, hmod _ _ _ hs0lt]

/-- `1.0` LUT-6/bit fused output-recoverable restoring sub-mux: `ge ? (X - Y) : X` (mod `2^W`). -/
def emitSubMuxLoop (s : GenState) (xp yp rp ge : Bit) :
    List Bit → List Bit → List Bit × GenState
  | [], _ | _, [] => ([], s)
  | x :: xs, y :: ys =>
    let (ri, s1) := emitLut6 s xp yp rp x y ge fun a b c xi yi g =>
      if g then xor (xor xi yi) (recovBorrow a b c) else xi
    let (rest, s2) := emitSubMuxLoop s1 x y ri ge xs ys
    (ri :: rest, s2)

theorem emitSubMuxLoop_spec (s : GenState) (xp yp rp ge : Bit) (xs ys : List Bit)
    (hlen : xs.length = ys.length) :
    let r := emitSubMuxLoop s xp yp rp ge xs ys
    GenExtends s r.2 ∧ r.1.length = xs.length ∧
    ∀ (env : NetEnv), GenOk env r.2 → ∀ t,
      if evalBitAt (env t) ge then
        let bin := recovBorrow (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) rp)
        (bitsVal (env t) r.1 + bitsVal (env t) ys + b2n bin) % 2 ^ xs.length =
          bitsVal (env t) xs % 2 ^ xs.length
      else
        bitsVal (env t) r.1 = bitsVal (env t) xs := by
  induction xs generalizing s xp yp rp ys with
  | nil =>
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨GenExtends.refl s, rfl, fun env _ t => ?_⟩
      cases evalBitAt (env t) ge <;> simp [emitSubMuxLoop, bitsVal, Nat.mod_one]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simp at hlen; omega
      simp only [emitSubMuxLoop]
      set ri_s1 := emitLut6 s xp yp rp x y ge fun a b c xi yi g =>
        if g then xor (xor xi yi) (recovBorrow a b c) else xi
      have hRec := ih ri_s1.2 x y ri_s1.1 ys hlen'
      refine ⟨(emitLut6_extends _ _ _ _ _ _ _ _).trans hRec.1, by simp [hRec.2.1], fun env hOk t => ?_⟩
      have hOk1 : GenOk env ri_s1.2 := hOk.of_extends hRec.1
      have hri : evalBitAt (env t) ri_s1.1 =
          if evalBitAt (env t) ge then
            xor (xor (evalBitAt (env t) x) (evalBitAt (env t) y))
                (recovBorrow (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) rp))
          else evalBitAt (env t) x :=
        emitLut6_val hOk1 t
      have hIH := hRec.2.2 env hOk t
      cases hge : evalBitAt (env t) ge with
      | false =>
        simp only [hge, Bool.false_eq_true, ↓reduceIte] at hIH hri ⊢
        simp [bitsVal, hri, hIH]
      | true =>
        simp only [hge, ↓reduceIte] at hIH hri ⊢
        have hbNext : recovBorrow (evalBitAt (env t) x) (evalBitAt (env t) y) (evalBitAt (env t) ri_s1.1) =
            ((!evalBitAt (env t) x && evalBitAt (env t) y) ||
             (recovBorrow (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) rp) &&
              !(evalBitAt (env t) x != evalBitAt (env t) y))) := by
          rw [hri]; apply recovBorrow_spec
        have hfs := fs_bool_arith (evalBitAt (env t) x) (evalBitAt (env t) y)
          (recovBorrow (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) rp))
        rw [hbNext] at hIH
        simp only [bitsVal, List.length_cons, Nat.pow_succ, hri]
        set bin := recovBorrow (evalBitAt (env t) xp) (evalBitAt (env t) yp) (evalBitAt (env t) rp)
        set bo0 := (!evalBitAt (env t) x && evalBitAt (env t) y) ||
                   (bin && !(evalBitAt (env t) x != evalBitAt (env t) y))
        have hL : b2n (xor (xor (evalBitAt (env t) x) (evalBitAt (env t) y)) bin) +
            2 * bitsVal (env t) (emitSubMuxLoop ri_s1.2 x y ri_s1.1 ge xs ys).1 +
            (b2n (evalBitAt (env t) y) + 2 * bitsVal (env t) ys) + b2n bin =
            b2n (evalBitAt (env t) x) +
            2 * (bitsVal (env t) (emitSubMuxLoop ri_s1.2 x y ri_s1.1 ge xs ys).1 + bitsVal (env t) ys + b2n bo0) := by
          omega
        have hxlt : b2n (evalBitAt (env t) x) < 2 := by cases evalBitAt (env t) x <;> decide
        have hmod : ∀ a b k : Nat, a < 2 → (a + 2 * b) % (2 * k) = a + 2 * (b % k) := by
          intro a b k ha
          have hk := Nat.div_add_mod b k
          have h1 : a + 2 * b = a + 2 * (b % k) + (2 * k) * (b / k) := by grind
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have hlt : a + 2 * (b % k) < 2 * k := by
              have := Nat.mod_lt b (Nat.pos_of_ne_zero hk0); omega
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        rw [hL, Nat.mul_comm (2 ^ xs.length) 2, hmod _ _ _ hxlt, hmod _ _ _ hxlt, hIH]

def emitSubMuxLut (s : GenState) (xs ys : List Bit) (ge : Bit) : List Bit × GenState :=
  match xs, ys with
  | [], _ | _, [] => ([], s)
  | x :: xs', y :: ys' =>
    let (r0, s1) := emitLut3 s x y ge fun a b g => if g then xor a b else a
    let (rest, s2) := emitSubMuxLoop s1 x y r0 ge xs' ys'
    (r0 :: rest, s2)

theorem emitSubMuxLut_spec (s : GenState) (xs ys : List Bit) (ge : Bit)
    (hlen : xs.length = ys.length) :
    let r := emitSubMuxLut s xs ys ge
    GenExtends s r.2 ∧ r.1.length = xs.length ∧
    ∀ (env : NetEnv), GenOk env r.2 → ∀ t,
      if evalBitAt (env t) ge then
        (bitsVal (env t) r.1 + bitsVal (env t) ys) % 2 ^ xs.length =
          bitsVal (env t) xs % 2 ^ xs.length
      else
        bitsVal (env t) r.1 = bitsVal (env t) xs := by
  cases xs with
  | nil =>
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨GenExtends.refl s, rfl, fun env _ t => ?_⟩
      cases evalBitAt (env t) ge <;> simp [emitSubMuxLut, bitsVal]
  | cons x xs' =>
    cases ys with
    | nil => simp at hlen
    | cons y ys' =>
      have hlen' : xs'.length = ys'.length := by simp at hlen; omega
      simp only [emitSubMuxLut]
      set r0_s1 := emitLut3 s x y ge fun a b g => if g then xor a b else a
      have hLoop := emitSubMuxLoop_spec r0_s1.2 x y r0_s1.1 ge xs' ys' hlen'
      refine ⟨(emitLut3_extends _ _ _ _ _).trans hLoop.1, by simp [hLoop.2.1], fun env hOk t => ?_⟩
      have hOk1 : GenOk env r0_s1.2 := hOk.of_extends hLoop.1
      have hr0 : evalBitAt (env t) r0_s1.1 =
          if evalBitAt (env t) ge then xor (evalBitAt (env t) x) (evalBitAt (env t) y)
          else evalBitAt (env t) x :=
        emitLut3_val hOk1 t
      have hIH := hLoop.2.2 env hOk t
      cases hge : evalBitAt (env t) ge with
      | false =>
        simp only [hge, Bool.false_eq_true, ↓reduceIte] at hIH hr0 ⊢
        simp [bitsVal, hr0, hIH]
      | true =>
        simp only [hge, ↓reduceIte] at hIH hr0 ⊢
        have hb0 : recovBorrow (evalBitAt (env t) x) (evalBitAt (env t) y) (evalBitAt (env t) r0_s1.1) =
            (!evalBitAt (env t) x && evalBitAt (env t) y) := by
          rw [hr0]; cases evalBitAt (env t) x <;> cases evalBitAt (env t) y <;> rfl
        rw [hb0] at hIH
        have hfs0 : b2n (xor (evalBitAt (env t) x) (evalBitAt (env t) y)) + b2n (evalBitAt (env t) y) =
            b2n (evalBitAt (env t) x) + 2 * b2n (!evalBitAt (env t) x && evalBitAt (env t) y) := by
          cases evalBitAt (env t) x <;> cases evalBitAt (env t) y <;> decide
        simp only [bitsVal, List.length_cons, Nat.pow_succ, hr0]
        have hL : b2n (xor (evalBitAt (env t) x) (evalBitAt (env t) y)) +
            2 * bitsVal (env t) (emitSubMuxLoop r0_s1.2 x y r0_s1.1 ge xs' ys').1 +
            (b2n (evalBitAt (env t) y) + 2 * bitsVal (env t) ys') =
            b2n (evalBitAt (env t) x) +
            2 * (bitsVal (env t) (emitSubMuxLoop r0_s1.2 x y r0_s1.1 ge xs' ys').1 +
                 bitsVal (env t) ys' + b2n (!evalBitAt (env t) x && evalBitAt (env t) y)) := by omega
        have hxlt : b2n (evalBitAt (env t) x) < 2 := by cases evalBitAt (env t) x <;> decide
        have hmod : ∀ a b k : Nat, a < 2 → (a + 2 * b) % (2 * k) = a + 2 * (b % k) := by
          intro a b k ha
          have hk := Nat.div_add_mod b k
          have h1 : a + 2 * b = a + 2 * (b % k) + (2 * k) * (b / k) := by grind
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have hlt : a + 2 * (b % k) < 2 * k := by
              have := Nat.mod_lt b (Nat.pos_of_ne_zero hk0); omega
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        rw [hL, Nat.mul_comm (2 ^ xs'.length) 2, hmod _ _ _ hxlt, hmod _ _ _ hxlt, hIH]

/-! ## 3. Verified Fast 3-Bit-Block Carry-Select Radix-3 `$lut` Adder / Subtractor -/

/-- Exact carry chain over block `(P, G)` pairs `[lo .. hi]` (inclusive). -/
def pgRange (ps gs : Nat → Bool) (lo : Nat) : Nat → Bool × Bool
  | 0 => (ps lo, gs lo)
  | len + 1 =>
    let (pLo, gLo) := pgRange ps gs lo len
    let hi := lo + len + 1
    (ps hi && pLo, gs hi || (ps hi && gLo))

theorem pgRange_comb2 (ps gs : Nat → Bool) (lo a b : Nat) :
    let (p0, g0) := pgRange ps gs lo a
    let (p1, g1) := pgRange ps gs (lo + a + 1) b
    pgRange ps gs lo (a + 1 + b) = (p1 && p0, g1 || (p1 && g0)) := by
  induction b with
  | zero => simp [pgRange]
  | succ b ih =>
    dsimp only at ih ⊢
    rw [show a + 1 + (b + 1) = (a + 1 + b) + 1 by omega]
    simp only [pgRange]
    rw [show lo + (a + 1 + b) + 1 = lo + a + 1 + b + 1 by omega]
    rw [ih]
    cases ps (lo + a + 1 + b + 1) <;> cases gs (lo + a + 1 + b + 1) <;>
      cases (pgRange ps gs (lo + a + 1) b).1 <;> cases (pgRange ps gs (lo + a + 1) b).2 <;>
      cases (pgRange ps gs lo a).1 <;> cases (pgRange ps gs lo a).2 <;> rfl

theorem pgRange_comb3 (ps gs : Nat → Bool) (lo a b c : Nat) :
    let (p0, g0) := pgRange ps gs lo a
    let (p1, g1) := pgRange ps gs (lo + a + 1) b
    let (p2, g2) := pgRange ps gs (lo + a + 1 + b + 1) c
    pgRange ps gs lo (a + 1 + b + 1 + c) =
      (p2 && p1 && p0, g2 || (p2 && (g1 || (p1 && g0)))) := by
  dsimp only
  have h1 := pgRange_comb2 ps gs lo a b
  have h2 := pgRange_comb2 ps gs lo (a + 1 + b) c
  dsimp only at h1 h2
  rw [show lo + (a + 1 + b) + 1 = lo + a + 1 + b + 1 by omega] at h2
  rw [h2, h1]
  cases (pgRange ps gs (lo + a + 1 + b + 1) c).1 <;>
    cases (pgRange ps gs (lo + a + 1 + b + 1) c).2 <;>
    cases (pgRange ps gs (lo + a + 1) b).1 <;>
    cases (pgRange ps gs (lo + a + 1) b).2 <;>
    cases (pgRange ps gs lo a).1 <;>
    cases (pgRange ps gs lo a).2 <;> rfl

/-- Emit one radix-3 prefix round at `stride`, updating every block `j < m`. -/
def emitRadix3RoundAux (s : GenState) (ps gs : Array Bit) (stride m j : Nat)
    (accP accG : Array Bit) : Array Bit × Array Bit × GenState :=
  if h : j < m then
    let q := j / stride
    let r := q % 3
    if r == 1 then
      let src0 := q * stride - 1
      let p1 := ps.getD j .zero; let g1 := gs.getD j .zero
      let p0 := ps.getD src0 .zero; let g0 := gs.getD src0 .zero
      let (pOut, s1) := emitLut2 s p1 p0 fun a b => a && b
      let (gOut, s2) := emitLut3 s1 p1 g1 g0 fun a b c => b || (a && c)
      emitRadix3RoundAux s2 ps gs stride m (j + 1) (accP.push pOut) (accG.push gOut)
    else if r == 2 then
      let src1 := q * stride - 1
      let src0 := src1 - stride
      let p2 := ps.getD j .zero; let g2 := gs.getD j .zero
      let p1 := ps.getD src1 .zero; let g1 := gs.getD src1 .zero
      let p0 := ps.getD src0 .zero; let g0 := gs.getD src0 .zero
      let (pOut, s1) := emitLut3 s p2 p1 p0 fun a b c => a && b && c
      let (gOut, s2) := emitLut5 s1 p2 g2 p1 g1 g0 fun a b c d e => b || (a && (d || (c && e)))
      emitRadix3RoundAux s2 ps gs stride m (j + 1) (accP.push pOut) (accG.push gOut)
    else
      emitRadix3RoundAux s ps gs stride m (j + 1)
        (accP.push (ps.getD j .zero)) (accG.push (gs.getD j .zero))
  else (accP, accG, s)
termination_by m - j

def emitRadix3Round (s : GenState) (ps gs : Array Bit) (stride m : Nat) :
    Array Bit × Array Bit × GenState :=
  emitRadix3RoundAux s ps gs stride m 0 #[] #[]

theorem emitRadix3RoundAux_spec (s : GenState) (ps gs : Array Bit) (stride m j : Nat)
    (accP accG : Array Bit) (hStride : 0 < stride) (hjm : j ≤ m)
    (hAccP : accP.size = j) (hAccG : accG.size = j)
    (hPs : ps.size = m) (hGs : gs.size = m)
    (P0 G0 : Nat → Bool) (env : NetEnv) (t : Nat) :
    let res := emitRadix3RoundAux s ps gs stride m j accP accG
    GenExtends s res.2.2 ∧ res.1.size = m ∧ res.2.1.size = m ∧
    (GenOk env res.2.2 →
     (∀ k < j, (evalBitAt (env t) (accP.getD k .zero), evalBitAt (env t) (accG.getD k .zero)) =
        pgRange P0 G0 ((k / (3 * stride)) * (3 * stride)) (k % (3 * stride))) →
     (∀ k < m, (evalBitAt (env t) (ps.getD k .zero), evalBitAt (env t) (gs.getD k .zero)) =
        pgRange P0 G0 ((k / stride) * stride) (k % stride)) →
     ∀ k < m, (evalBitAt (env t) (res.1.getD k .zero), evalBitAt (env t) (res.2.1.getD k .zero)) =
        pgRange P0 G0 ((k / (3 * stride)) * (3 * stride)) (k % (3 * stride))) := by
  have hterm : ∀ rem, ∀ j s accP accG, m - j = rem → j ≤ m → accP.size = j → accG.size = j →
      let res := emitRadix3RoundAux s ps gs stride m j accP accG
      GenExtends s res.2.2 ∧ res.1.size = m ∧ res.2.1.size = m ∧
      (GenOk env res.2.2 →
       (∀ k < j, (evalBitAt (env t) (accP.getD k .zero), evalBitAt (env t) (accG.getD k .zero)) =
          pgRange P0 G0 ((k / (3 * stride)) * (3 * stride)) (k % (3 * stride))) →
       (∀ k < m, (evalBitAt (env t) (ps.getD k .zero), evalBitAt (env t) (gs.getD k .zero)) =
          pgRange P0 G0 ((k / stride) * stride) (k % stride)) →
       ∀ k < m, (evalBitAt (env t) (res.1.getD k .zero), evalBitAt (env t) (res.2.1.getD k .zero)) =
          pgRange P0 G0 ((k / (3 * stride)) * (3 * stride)) (k % (3 * stride))) := by
    intro rem
    induction rem with
    | zero =>
      intro j s accP accG hrem hjm hAP hAG
      have hjeq : j = m := by omega
      subst hjeq
      unfold emitRadix3RoundAux
      simp only [Nat.lt_irrefl, ↓reduceDIte]
      refine ⟨GenExtends.refl s, hAP, hAG, fun _ hAcc _ k hk => hAcc k hk⟩
    | succ rem ih =>
      intro j s accP accG hrem hjm hAP hAG
      have hjlt : j < m := by omega
      unfold emitRadix3RoundAux
      simp only [hjlt, ↓reduceDIte]
      have hpush : ∀ (arr : Array Bit) (v : Bit) (k : Nat), arr.size = j → k < j + 1 →
          (arr.push v).getD k .zero = if k < j then arr.getD k .zero else v := by
        intro arr v k hsz hk
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
        by_cases hkj : k < j
        · have hne : k ≠ j := by omega
          simp [hkj, hne, hsz, Array.getD_eq_getD_getElem?]
        · have hkeq : k = arr.size := by omega
          simp [hkj, hkeq, hsz]
      have hqdiv : j / (3 * stride) = (j / stride) / 3 := by rw [Nat.mul_comm 3 stride, Nat.div_div_eq_div_mul]
      split
      · next hr1 =>
        have hr1' : (j / stride) % 3 = 1 := by simpa using hr1
        set src0 := (j / stride) * stride - 1
        set p1_s1 := emitLut2 s (ps.getD j .zero) (ps.getD src0 .zero) fun a b => a && b
        set g1_s2 := emitLut3 p1_s1.2 (ps.getD j .zero) (gs.getD j .zero) (gs.getD src0 .zero)
          fun a b c => b || (a && c)
        have hRec := ih (j + 1) g1_s2.2 (accP.push p1_s1.1) (accG.push g1_s2.1)
          (by omega) (by omega) (by simp [hAP]) (by simp [hAG])
        refine ⟨(emitLut2_extends _ _ _ _).trans ((emitLut3_extends _ _ _ _ _).trans hRec.1),
          hRec.2.1, hRec.2.2.1, fun hOk hAcc hIn k hk => ?_⟩
        apply hRec.2.2.2 hOk (fun i hi => ?_) hIn k hk
        rw [hpush accP p1_s1.1 i hAP hi, hpush accG g1_s2.1 i hAG hi]
        by_cases hij : i < j
        · simp only [hij, ↓reduceIte]; apply hAcc i hij
        · have hieq : i = j := by omega
          subst i
          simp only [Nat.lt_irrefl, ↓reduceIte]
          have hOk2 : GenOk env g1_s2.2 := hOk.of_extends hRec.1
          have hOk1 : GenOk env p1_s1.2 := hOk2.of_extends (emitLut3_extends _ _ _ _ _)
          have hpv : evalBitAt (env t) p1_s1.1 = (evalBitAt (env t) (ps.getD j .zero) && evalBitAt (env t) (ps.getD src0 .zero)) :=
            emitLut2_val hOk1 t
          have hgv : evalBitAt (env t) g1_s2.1 =
              (evalBitAt (env t) (gs.getD j .zero) ||
               (evalBitAt (env t) (ps.getD j .zero) && evalBitAt (env t) (gs.getD src0 .zero))) :=
            emitLut3_val hOk2 t
          have hq : j / stride = 3 * (j / (3 * stride)) + 1 := by
            rw [hqdiv]; have := Nat.div_add_mod (j / stride) 3; omega
          have hqmul : (j / stride) * stride = 3 * (j / (3 * stride)) * stride + stride := by
            rw [hq, Nat.add_mul, Nat.one_mul]
          have hsrc0_eq : src0 = (3 * (j / (3 * stride))) * stride + (stride - 1) := by
            dsimp only [src0]; rw [hqmul]; omega
          have hsrc0lt : src0 < m := by
            have hle : (j / stride) * stride ≤ j := Nat.div_mul_le_self j stride
            dsimp only [src0]; omega
          have hInJ := hIn j hjlt
          have hIn0 := hIn src0 hsrc0lt
          have hdiv0 : src0 / stride = 3 * (j / (3 * stride)) := by
            rw [hsrc0_eq, Nat.add_comm, Nat.add_mul_div_right _ _ hStride,
                Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hlo : (j / (3 * stride)) * (3 * stride) = (src0 / stride) * stride := by
            rw [hdiv0]; grind
          have hmod0 : src0 % stride = stride - 1 := by
            rw [hsrc0_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hmodJ : j % (3 * stride) = (stride - 1) + 1 + (j % stride) := by
            have h1 := Nat.div_add_mod j (3 * stride)
            have h2 := Nat.div_add_mod j stride
            have h3 : 3 * stride * (j / (3 * stride)) + stride = stride * (j / stride) := by
              rw [Nat.mul_comm stride (j / stride), hqmul]; grind
            omega
          have hcomb := pgRange_comb2 P0 G0 ((j / (3 * stride)) * (3 * stride)) (stride - 1) (j % stride)
          dsimp only at hcomb
          have hhi : (j / (3 * stride)) * (3 * stride) + (stride - 1) + 1 = (j / stride) * stride := by
            rw [hqmul]; grind
          rw [hmodJ, hcomb, hhi, hlo]
          rw [hmod0] at hIn0
          rw [← hIn0, ← hInJ]
          simp [hpv, hgv]
      · split
        · next hr1 hr2 =>
          have hr2' : (j / stride) % 3 = 2 := by simpa using hr2
          set src1 := (j / stride) * stride - 1
          set src0 := src1 - stride
          set p2_s1 := emitLut3 s (ps.getD j .zero) (ps.getD src1 .zero) (ps.getD src0 .zero)
            fun a b c => a && b && c
          set g2_s2 := emitLut5 p2_s1.2 (ps.getD j .zero) (gs.getD j .zero)
            (ps.getD src1 .zero) (gs.getD src1 .zero) (gs.getD src0 .zero)
            fun a b c d e => b || (a && (d || (c && e)))
          have hRec := ih (j + 1) g2_s2.2 (accP.push p2_s1.1) (accG.push g2_s2.1)
            (by omega) (by omega) (by simp [hAP]) (by simp [hAG])
          refine ⟨(emitLut3_extends _ _ _ _ _).trans ((emitLut5_extends _ _ _ _ _ _ _).trans hRec.1),
            hRec.2.1, hRec.2.2.1, fun hOk hAcc hIn k hk => ?_⟩
          apply hRec.2.2.2 hOk (fun i hi => ?_) hIn k hk
          rw [hpush accP p2_s1.1 i hAP hi, hpush accG g2_s2.1 i hAG hi]
          by_cases hij : i < j
          · simp only [hij, ↓reduceIte]; apply hAcc i hij
          · have hieq : i = j := by omega
            subst i
            simp only [Nat.lt_irrefl, ↓reduceIte]
            have hOk2 : GenOk env g2_s2.2 := hOk.of_extends hRec.1
            have hOk1 : GenOk env p2_s1.2 := hOk2.of_extends (emitLut5_extends _ _ _ _ _ _ _)
            have hpv : evalBitAt (env t) p2_s1.1 =
                (evalBitAt (env t) (ps.getD j .zero) && evalBitAt (env t) (ps.getD src1 .zero) &&
                 evalBitAt (env t) (ps.getD src0 .zero)) := emitLut3_val hOk1 t
            have hgv : evalBitAt (env t) g2_s2.1 =
                (evalBitAt (env t) (gs.getD j .zero) ||
                 (evalBitAt (env t) (ps.getD j .zero) &&
                  (evalBitAt (env t) (gs.getD src1 .zero) ||
                   (evalBitAt (env t) (ps.getD src1 .zero) && evalBitAt (env t) (gs.getD src0 .zero))))) :=
              emitLut5_val hOk2 t
            have hq : j / stride = 3 * (j / (3 * stride)) + 2 := by
              rw [hqdiv]; have := Nat.div_add_mod (j / stride) 3; omega
            have hqmul : (j / stride) * stride = (3 * (j / (3 * stride)) + 1) * stride + stride := by
              rw [hq]; grind
            have hsrc1_eq : src1 = (3 * (j / (3 * stride)) + 1) * stride + (stride - 1) := by
              dsimp only [src1]; rw [hqmul]; omega
            have hsrc0_eq : src0 = (3 * (j / (3 * stride))) * stride + (stride - 1) := by
              have h1 : (3 * (j / (3 * stride)) + 1) * stride = 3 * (j / (3 * stride)) * stride + stride := by
                grind
              dsimp only [src0]; rw [hsrc1_eq, h1]; omega
            have hsrc1lt : src1 < m := by
              have hle : (j / stride) * stride ≤ j := Nat.div_mul_le_self j stride
              dsimp only [src1]; omega
            have hsrc0lt : src0 < m := by dsimp only [src0]; omega
            have hInJ := hIn j hjlt
            have hIn1 := hIn src1 hsrc1lt
            have hIn0 := hIn src0 hsrc0lt
            have hdiv0 : src0 / stride = 3 * (j / (3 * stride)) := by
              rw [hsrc0_eq, Nat.add_comm, Nat.add_mul_div_right _ _ hStride,
                  Nat.div_eq_of_lt (by omega), Nat.zero_add]
            have hmod0 : src0 % stride = stride - 1 := by
              rw [hsrc0_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hdiv1 : src1 / stride = 3 * (j / (3 * stride)) + 1 := by
              rw [hsrc1_eq, Nat.add_comm, Nat.add_mul_div_right _ _ hStride,
                  Nat.div_eq_of_lt (by omega), Nat.zero_add]
            have hmod1 : src1 % stride = stride - 1 := by
              rw [hsrc1_eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hmodJ : j % (3 * stride) = (stride - 1) + 1 + (stride - 1) + 1 + (j % stride) := by
              have h1 := Nat.div_add_mod j (3 * stride)
              have h2 := Nat.div_add_mod j stride
              have h3 : 3 * stride * (j / (3 * stride)) + 2 * stride = stride * (j / stride) := by
                rw [Nat.mul_comm stride (j / stride), hqmul]; grind
              omega
            have hcomb := pgRange_comb3 P0 G0 ((j / (3 * stride)) * (3 * stride))
              (stride - 1) (stride - 1) (j % stride)
            dsimp only at hcomb
            have hlo0 : (j / (3 * stride)) * (3 * stride) = (src0 / stride) * stride := by
              rw [hdiv0]; grind
            have hlo1 : (j / (3 * stride)) * (3 * stride) + (stride - 1) + 1 = (src1 / stride) * stride := by
              rw [hdiv1]; grind
            have hlo2 : (j / (3 * stride)) * (3 * stride) + (stride - 1) + 1 + (stride - 1) + 1 =
                (j / stride) * stride := by rw [hqmul]; grind
            rw [hmodJ, hcomb, hlo2, hlo1, hlo0]
            rw [hmod0] at hIn0; rw [hmod1] at hIn1
            rw [← hIn0, ← hIn1, ← hInJ]
            simp [hpv, hgv]
        · next hr1 hr2 =>
          have hr0 : (j / stride) % 3 = 0 := by
            have h1 : (j / stride) % 3 ≠ 1 := by simpa using hr1
            have h2 : (j / stride) % 3 ≠ 2 := by simpa using hr2
            omega
          have hRec := ih (j + 1) s (accP.push (ps.getD j .zero)) (accG.push (gs.getD j .zero))
            (by omega) (by omega) (by simp [hAP]) (by simp [hAG])
          refine ⟨hRec.1, hRec.2.1, hRec.2.2.1, fun hOk hAcc hIn k hk => ?_⟩
          apply hRec.2.2.2 hOk (fun i hi => ?_) hIn k hk
          rw [hpush accP _ i hAP hi, hpush accG _ i hAG hi]
          by_cases hij : i < j
          · simp only [hij, ↓reduceIte]; apply hAcc i hij
          · have hieq : i = j := by omega
            subst i
            simp only [Nat.lt_irrefl, ↓reduceIte]
            have hq : j / stride = 3 * (j / (3 * stride)) := by
              rw [hqdiv]; have := Nat.div_add_mod (j / stride) 3; omega
            have hlo : (j / (3 * stride)) * (3 * stride) = (j / stride) * stride := by
              rw [hq]; grind
            have hmod : j % (3 * stride) = j % stride := by
              have h1 := Nat.div_add_mod j (3 * stride)
              have h2 := Nat.div_add_mod j stride
              have h3 : 3 * stride * (j / (3 * stride)) = stride * (j / stride) := by
                rw [hq]; grind
              omega
            rw [hlo, hmod]
            apply hIn j hjlt
  apply hterm (m - j) j s accP accG rfl hjm hAccP hAccG

/-- Run radix-3 prefix rounds until `stride ≥ m` (when `fusedLast = false`) or
    `stride * 2 ≥ m` (when `fusedLast = true`), returning `(curP, curG, finalStride, s)`. -/
def emitRadix3Loop (fuel : Nat) (s : GenState) (ps gs : Array Bit) (stride m : Nat)
    (fusedLast : Bool) : Array Bit × Array Bit × Nat × GenState :=
  match fuel with
  | 0 => (ps, gs, stride, s)
  | fuel' + 1 =>
    let cont := if fusedLast then stride * 2 < m else stride < m
    if cont then
      let (ps', gs', s1) := emitRadix3Round s ps gs stride m
      emitRadix3Loop fuel' s1 ps' gs' (3 * stride) m fusedLast
    else (ps, gs, stride, s)

theorem emitRadix3Loop_spec (fuel : Nat) (s : GenState) (ps gs : Array Bit) (stride m : Nat)
    (fusedLast : Bool) (hStride : 0 < stride) (hFuel : m ≤ stride * 3 ^ fuel)
    (hPs : ps.size = m) (hGs : gs.size = m) (P0 G0 : Nat → Bool) (env : NetEnv) (t : Nat) :
    let res := emitRadix3Loop fuel s ps gs stride m fusedLast
    GenExtends s res.2.2.2 ∧ res.1.size = m ∧ res.2.1.size = m ∧ 0 < res.2.2.1 ∧
    (if fusedLast then m ≤ res.2.2.1 * 2 else m ≤ res.2.2.1) ∧
    (GenOk env res.2.2.2 →
     (∀ k < m, (evalBitAt (env t) (ps.getD k .zero), evalBitAt (env t) (gs.getD k .zero)) =
        pgRange P0 G0 ((k / stride) * stride) (k % stride)) →
     ∀ k < m, (evalBitAt (env t) (res.1.getD k .zero), evalBitAt (env t) (res.2.1.getD k .zero)) =
        pgRange P0 G0 ((k / res.2.2.1) * res.2.2.1) (k % res.2.2.1)) := by
  induction fuel generalizing s ps gs stride with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at hFuel
    refine ⟨GenExtends.refl s, hPs, hGs, hStride, ?_, fun _ hIn k hk => hIn k hk⟩
    cases fusedLast <;> simp [emitRadix3Loop] <;> omega
  | succ fuel' ih =>
    by_cases hcont : (if fusedLast then stride * 2 < m else stride < m)
    · simp only [emitRadix3Loop, hcont, ↓reduceIte]
      have hRound := emitRadix3RoundAux_spec s ps gs stride m 0 #[] #[] hStride (Nat.zero_le m)
        rfl rfl hPs hGs P0 G0 env t
      dsimp only [emitRadix3Round]
      set rd := emitRadix3RoundAux s ps gs stride m 0 #[] #[]
      have hFuel' : m ≤ (3 * stride) * 3 ^ fuel' := by
        rw [Nat.pow_succ] at hFuel; grind
      have hRec := ih rd.2.2 rd.1 rd.2.1 (3 * stride) (by omega) hFuel' hRound.2.1 hRound.2.2.1
      refine ⟨hRound.1.trans hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2.1,
        fun hOk hIn k hk => ?_⟩
      apply hRec.2.2.2.2.2 hOk ?_ k hk
      apply hRound.2.2.2 (hOk.of_extends hRec.1) (fun _ hk0 => by omega) hIn
    · simp only [emitRadix3Loop, hcont, ↓reduceIte]
      refine ⟨GenExtends.refl s, hPs, hGs, hStride, ?_, fun _ hIn k hk => hIn k hk⟩
      cases fusedLast <;> simp at hcont ⊢ <;> omega

/-- 3-bit block effective `Y` value with optional bitwise inversion (`invY`). -/
@[simp] def effY (invY : Bool) (b : Bool) : Bool := if invY then !b else b

/-- 3-bit natural value from 3 booleans. -/
@[simp] def v3 (b0 b1 b2 : Bool) : Nat := b2n b0 + 2 * b2n b1 + 4 * b2n b2

/-- Block `j` carry-in spec after radix-3 prefix: single bit or fused 2-group `(gh, ph, gl)`. -/
inductive CarrySpec where
  | single (c : Bit)
  | pair   (gh ph gl : Bit)

def evalCarrySpec (st : Nat → Bool) : CarrySpec → Bool
  | .single c       => evalBitAt st c
  | .pair gh ph gl  => evalBitAt st gh || (evalBitAt st ph && evalBitAt st gl)

def getBlockCarryIn (curP curG : Array Bit) (stride : Nat) (cin : Bit) (j : Nat) : CarrySpec :=
  if j == 0 then .single cin
  else if j - 1 < stride then .single (curG.getD (j - 1) .zero)
  else .pair (curG.getD (j - 1) .zero) (curP.getD (j - 1) .zero) (curG.getD (stride - 1) .zero)

/-- Emit 3-bit block PG arrays `(P, G)` of length `m` for `xs` and `ys` (padded to `3*m`
    with `x = 0, y_eff = 1` beyond `W`, so upper padding propagates carry unchanged!). -/
def emitBlockPGsAux (s : GenState) (xs ys : Array Bit) (w m : Nat) (invY : Bool) (c0Val : Bool)
    (j : Nat) (accP accG : Array Bit) : Array Bit × Array Bit × GenState :=
  if h : j < m then
    let yPad : Bit := if invY then .zero else .one
    let x0 := if 3 * j < w then xs.getD (3 * j) .zero else .zero
    let x1 := if 3 * j + 1 < w then xs.getD (3 * j + 1) .zero else .zero
    let x2 := if 3 * j + 2 < w then xs.getD (3 * j + 2) .zero else .zero
    let y0 := if 3 * j < w then ys.getD (3 * j) .zero else yPad
    let y1 := if 3 * j + 1 < w then ys.getD (3 * j + 1) .zero else yPad
    let y2 := if 3 * j + 2 < w then ys.getD (3 * j + 2) .zero else yPad
    if j == 0 then
      let (g0, s1) := emitLut6 s x0 x1 x2 y0 y1 y2 fun a0 a1 a2 b0 b1 b2 =>
        decide (v3 a0 a1 a2 + v3 (effY invY b0) (effY invY b1) (effY invY b2) + b2n c0Val ≥ 8)
      emitBlockPGsAux s1 xs ys w m invY c0Val (j + 1) (accP.push .zero) (accG.push g0)
    else
      let (gj, s1) := emitLut6 s x0 x1 x2 y0 y1 y2 fun a0 a1 a2 b0 b1 b2 =>
        decide (v3 a0 a1 a2 + v3 (effY invY b0) (effY invY b1) (effY invY b2) ≥ 8)
      let (pj, s2) := emitLut6 s1 x0 x1 x2 y0 y1 y2 fun a0 a1 a2 b0 b1 b2 =>
        decide (v3 a0 a1 a2 + v3 (effY invY b0) (effY invY b1) (effY invY b2) == 7)
      emitBlockPGsAux s2 xs ys w m invY c0Val (j + 1) (accP.push pj) (accG.push gj)
  else (accP, accG, s)
termination_by m - j

/-- Emit sum bits `0 .. w - 1` from 3-bit blocks and carry-in specs (carry-select on bits 1 & 2
    so depth stays minimal!). -/
def emitBlockSumsAux (s : GenState) (xs ys curP curG : Array Bit) (w m stride : Nat)
    (invY : Bool) (c0Val : Bool) (j : Nat) (acc : Array Bit) : Array Bit × GenState :=
  if h : j < m then
    let i0 := 3 * j
    let x0 := xs.getD i0 .zero; let y0 := ys.getD i0 .zero
    let cspec := getBlockCarryIn curP curG stride (if c0Val then .one else .zero) j
    match cspec with
    | .single cin =>
      let (s0, s1) := emitLut3 s x0 y0 cin fun a0 b0 c => xor (xor a0 (effY invY b0)) c
      let acc1 := if i0 < w then acc.push s0 else acc
      let (acc2, s2) :=
        if i0 + 1 < w then
          let x1 := xs.getD (i0 + 1) .zero; let y1 := ys.getD (i0 + 1) .zero
          let (sb1, s') := emitLut5 s1 x0 y0 x1 y1 cin fun a0 b0 a1 b1 c =>
            xor (xor a1 (effY invY b1)) (decide (b2n a0 + b2n (effY invY b0) + b2n c ≥ 2))
          (acc1.push sb1, s')
        else (acc1, s1)
      let (acc3, s3) :=
        if i0 + 2 < w then
          let x1 := xs.getD (i0 + 1) .zero; let y1 := ys.getD (i0 + 1) .zero
          let x2 := xs.getD (i0 + 2) .zero; let y2 := ys.getD (i0 + 2) .zero
          if j == 0 then
            let (sb2, s') := emitLut6 s2 x0 y0 x1 y1 x2 y2 fun a0 b0 a1 b1 a2 b2 =>
              xor (xor a2 (effY invY b2))
                (decide (b2n a0 + 2 * b2n a1 + b2n (effY invY b0) + 2 * b2n (effY invY b1) + b2n c0Val ≥ 4))
            (acc2.push sb2, s')
          else
            let (s20, s2a) := emitLut6 s2 x0 y0 x1 y1 x2 y2 fun a0 b0 a1 b1 a2 b2 =>
              xor (xor a2 (effY invY b2))
                (decide (b2n a0 + 2 * b2n a1 + b2n (effY invY b0) + 2 * b2n (effY invY b1) ≥ 4))
            let (s21, s2b) := emitLut6 s2a x0 y0 x1 y1 x2 y2 fun a0 b0 a1 b1 a2 b2 =>
              xor (xor a2 (effY invY b2))
                (decide (b2n a0 + 2 * b2n a1 + b2n (effY invY b0) + 2 * b2n (effY invY b1) + 1 ≥ 4))
            let (sb2, s2c) := emitLut3 s2b s20 s21 cin fun v0 v1 c => if c then v1 else v0
            (acc2.push sb2, s2c)
        else (acc2, s2)
      emitBlockSumsAux s3 xs ys curP curG w m stride invY c0Val (j + 1) acc3
    | .pair gh ph gl =>
      let (s0, s1) := emitLut5 s x0 y0 gh ph gl fun a0 b0 g1 p1 g0 =>
        xor (xor a0 (effY invY b0)) (g1 || (p1 && g0))
      let acc1 := if i0 < w then acc.push s0 else acc
      let (acc2, s2) :=
        if i0 + 1 < w then
          let x1 := xs.getD (i0 + 1) .zero; let y1 := ys.getD (i0 + 1) .zero
          let (s10, s1a) := emitLut4 s1 x0 y0 x1 y1 fun a0 b0 a1 b1 =>
            xor (xor a1 (effY invY b1)) (decide (b2n a0 + b2n (effY invY b0) ≥ 2))
          let (s11, s1b) := emitLut4 s1a x0 y0 x1 y1 fun a0 b0 a1 b1 =>
            xor (xor a1 (effY invY b1)) (decide (b2n a0 + b2n (effY invY b0) + 1 ≥ 2))
          let (sb1, s1c) := emitLut5 s1b s10 s11 gh ph gl fun v0 v1 g1 p1 g0 =>
            if (g1 || (p1 && g0)) then v1 else v0
          (acc1.push sb1, s1c)
        else (acc1, s1)
      let (acc3, s3) :=
        if i0 + 2 < w then
          let x1 := xs.getD (i0 + 1) .zero; let y1 := ys.getD (i0 + 1) .zero
          let x2 := xs.getD (i0 + 2) .zero; let y2 := ys.getD (i0 + 2) .zero
          let (s20, s2a) := emitLut6 s2 x0 y0 x1 y1 x2 y2 fun a0 b0 a1 b1 a2 b2 =>
            xor (xor a2 (effY invY b2))
              (decide (b2n a0 + 2 * b2n a1 + b2n (effY invY b0) + 2 * b2n (effY invY b1) ≥ 4))
          let (s21, s2b) := emitLut6 s2a x0 y0 x1 y1 x2 y2 fun a0 b0 a1 b1 a2 b2 =>
            xor (xor a2 (effY invY b2))
              (decide (b2n a0 + 2 * b2n a1 + b2n (effY invY b0) + 2 * b2n (effY invY b1) + 1 ≥ 4))
          let (sb2, s2c) := emitLut5 s2b s20 s21 gh ph gl fun v0 v1 g1 p1 g0 =>
            if (g1 || (p1 && g0)) then v1 else v0
          (acc2.push sb2, s2c)
        else (acc2, s2)
      emitBlockSumsAux s3 xs ys curP curG w m stride invY c0Val (j + 1) acc3
  else (acc, s)
termination_by m - j

/-- Unified fast 3-bit-block carry-select radix-3 `$lut` adder/subtractor!
    - `invY = false, c0Val = false, fusedLast = true`  → 5-level 128/256-bit CPA (`square`, `multiplier`, `hyp`)
    - `invY = false, c0Val = true,  fusedLast = false` → 4-level CSA-merge adder (`sqrt_depth`, `hyp_depth`)
    - `invY = true,  c0Val = true,  fusedLast = false` → 4-level subtractor with `cout = ge` (`div_depth`, `sqrt_depth`) -/
def emitAdd3Bit (s : GenState) (xs ys : List Bit) (c0Val : Bool := false) (invY : Bool := false)
    (fusedLast : Bool := false) (needSum : Bool := true) (needCout : Bool := true) :
    List Bit × Bit × GenState :=
  let w := xs.length
  if w == 0 then ([], if c0Val then .one else .zero, s)
  else
    let m := (w + 2) / 3
    let xa := xs.toArray; let ya := ys.toArray
    let (ps0, gs0, s1) := emitBlockPGsAux s xa ya w m invY c0Val 0 #[] #[]
    let (curP, curG, stride, s2) := emitRadix3Loop w s1 ps0 gs0 1 m fusedLast
    let (sumArr, s3) :=
      if needSum then emitBlockSumsAux s2 xa ya curP curG w m stride invY c0Val 0 #[]
      else (#[], s2)
    let (cout, s4) :=
      if needCout then
        if m - 1 < stride then (curG.getD (m - 1) .zero, s3)
        else emitLut3 s3 (curG.getD (m - 1) .zero) (curP.getD (m - 1) .zero)
               (curG.getD (stride - 1) .zero) fun g1 p1 g0 => g1 || (p1 && g0)
      else (.zero, s3)
    (sumArr.toList, cout, s4)

/-! ### Proof of `emitAdd3Bit_spec` -/

private def bitAtPad (st : Nat → Bool) (arr : Array Bit) (w : Nat) (pad : Bool) (k : Nat) : Bool :=
  if k < w then evalBitAt st (arr.getD k .zero) else pad

private def blockX (st : Nat → Bool) (xa : Array Bit) (w j : Nat) : Nat :=
  v3 (bitAtPad st xa w false (3 * j))
     (bitAtPad st xa w false (3 * j + 1))
     (bitAtPad st xa w false (3 * j + 2))

private def blockY (st : Nat → Bool) (ya : Array Bit) (w : Nat) (invY : Bool) (j : Nat) : Nat :=
  v3 (effY invY (bitAtPad st ya w (!invY) (3 * j)))
     (effY invY (bitAtPad st ya w (!invY) (3 * j + 1)))
     (effY invY (bitAtPad st ya w (!invY) (3 * j + 2)))

private def blockP (st : Nat → Bool) (xa ya : Array Bit) (w : Nat) (invY : Bool) (j : Nat) : Bool :=
  if j == 0 then false else decide (blockX st xa w j + blockY st ya w invY j == 7)

private def blockG (st : Nat → Bool) (xa ya : Array Bit) (w : Nat) (invY c0Val : Bool) (j : Nat) : Bool :=
  if j == 0 then decide (blockX st xa w 0 + blockY st ya w invY 0 + b2n c0Val ≥ 8)
  else decide (blockX st xa w j + blockY st ya w invY j ≥ 8)

private theorem v3_lt (a b c : Bool) : v3 a b c < 8 := by
  cases a <;> cases b <;> cases c <;> decide

private theorem blockCarry_step (x y : Nat) (c : Bool) (hx : x < 8) (hy : y < 8) :
    decide (x + y + b2n c ≥ 8) = (decide (x + y ≥ 8) || (decide ((x + y == 7) = true) && c)) := by
  cases c <;> by_cases h7 : x + y = 7 <;> by_cases h8 : x + y ≥ 8 <;> simp [b2n, h7, h8] <;> omega

/-- Exact prefix carry out of block `j` (`0 ≤ j`) equals `(pgRange P0 G0 0 j).2`! -/
private def exactBlockCarry (st : Nat → Bool) (xa ya : Array Bit) (w : Nat)
    (invY c0Val : Bool) : Nat → Bool
  | 0 => c0Val
  | j + 1 => decide (blockX st xa w j + blockY st ya w invY j +
               b2n (exactBlockCarry st xa ya w invY c0Val j) ≥ 8)

private theorem pgRange_eq_exactBlockCarry (st : Nat → Bool) (xa ya : Array Bit) (w : Nat)
    (invY c0Val : Bool) (j : Nat) :
    (pgRange (blockP st xa ya w invY) (blockG st xa ya w invY c0Val) 0 j).2 =
      exactBlockCarry st xa ya w invY c0Val (j + 1) := by
  induction j with
  | zero =>
    simp [pgRange, blockG, exactBlockCarry]
  | succ j ih =>
    simp only [pgRange, Nat.zero_add]
    rw [ih]
    conv_rhs => rw [exactBlockCarry]
    have hx : blockX st xa w (j + 1) < 8 := v3_lt _ _ _
    have hy : blockY st ya w invY (j + 1) < 8 := v3_lt _ _ _
    rw [blockCarry_step _ _ _ hx hy]
    simp [blockG, blockP]

private theorem emitBlockPGsAux_spec (s : GenState) (xs ys : Array Bit) (w m : Nat)
    (invY c0Val : Bool) (j : Nat) (accP accG : Array Bit) (hjm : j ≤ m)
    (hAP : accP.size = j) (hAG : accG.size = j) (env : NetEnv) (t : Nat) :
    let res := emitBlockPGsAux s xs ys w m invY c0Val j accP accG
    GenExtends s res.2.2 ∧ res.1.size = m ∧ res.2.1.size = m ∧
    (GenOk env res.2.2 →
     (∀ k < j, (evalBitAt (env t) (accP.getD k .zero), evalBitAt (env t) (accG.getD k .zero)) =
        (blockP (env t) xs ys w invY k, blockG (env t) xs ys w invY c0Val k)) →
     ∀ k < m, (evalBitAt (env t) (res.1.getD k .zero), evalBitAt (env t) (res.2.1.getD k .zero)) =
        (blockP (env t) xs ys w invY k, blockG (env t) xs ys w invY c0Val k)) := by
  have hterm : ∀ rem, ∀ j s accP accG, m - j = rem → j ≤ m → accP.size = j → accG.size = j →
      let res := emitBlockPGsAux s xs ys w m invY c0Val j accP accG
      GenExtends s res.2.2 ∧ res.1.size = m ∧ res.2.1.size = m ∧
      (GenOk env res.2.2 →
       (∀ k < j, (evalBitAt (env t) (accP.getD k .zero), evalBitAt (env t) (accG.getD k .zero)) =
          (blockP (env t) xs ys w invY k, blockG (env t) xs ys w invY c0Val k)) →
       ∀ k < m, (evalBitAt (env t) (res.1.getD k .zero), evalBitAt (env t) (res.2.1.getD k .zero)) =
          (blockP (env t) xs ys w invY k, blockG (env t) xs ys w invY c0Val k)) := by
    intro rem
    induction rem with
    | zero =>
      intro j s accP accG hrem hjm hAP hAG
      have hjeq : j = m := by omega
      subst hjeq
      unfold emitBlockPGsAux
      simp only [Nat.lt_irrefl, ↓reduceDIte]
      refine ⟨GenExtends.refl s, hAP, hAG, fun _ hAcc k hk => hAcc k hk⟩
    | succ rem ih =>
      intro j s accP accG hrem hjm hAP hAG
      have hjlt : j < m := by omega
      unfold emitBlockPGsAux
      simp only [hjlt, ↓reduceDIte]
      have hpush : ∀ (arr : Array Bit) (v : Bit) (k : Nat), arr.size = j → k < j + 1 →
          (arr.push v).getD k .zero = if k < j then arr.getD k .zero else v := by
        intro arr v k hsz hk
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
        by_cases hkj : k < j
        · have hne : k ≠ j := by omega
          simp [hkj, hne, hsz, Array.getD_eq_getD_getElem?]
        · have hkeq : k = arr.size := by omega
          simp [hkj, hkeq, hsz]
      have hEvalPadX : ∀ k, evalBitAt (env t) (if k < w then xs.getD k .zero else .zero) =
          bitAtPad (env t) xs w false k := by
        intro k; by_cases hk : k < w <;> simp [bitAtPad, hk, evalBitAt]
      have hEvalPadY : ∀ k, evalBitAt (env t) (if k < w then ys.getD k .zero else if invY then .zero else .one) =
          bitAtPad (env t) ys w (!invY) k := by
        intro k; by_cases hk : k < w <;> cases invY <;> simp [bitAtPad, hk, evalBitAt]
      split
      · next hj0 =>
        have hj0' : j = 0 := by simpa using hj0
        set g0_s1 := emitLut6 s _ _ _ _ _ _ _
        have hRec := ih (j + 1) g0_s1.2 (accP.push .zero) (accG.push g0_s1.1)
          (by omega) (by omega) (by simp [hAP]) (by simp [hAG])
        refine ⟨(emitLut6_extends _ _ _ _ _ _ _ _).trans hRec.1, hRec.2.1, hRec.2.2.1,
          fun hOk hAcc k hk => ?_⟩
        apply hRec.2.2.2 hOk (fun i hi => ?_) k hk
        rw [hpush accP .zero i hAP hi, hpush accG g0_s1.1 i hAG hi]
        by_cases hij : i < j
        · simp only [hij, ↓reduceIte]; apply hAcc i hij
        · have hieq : i = j := by omega
          subst i
          simp only [Nat.lt_irrefl, ↓reduceIte]
          have hg0 : evalBitAt (env t) g0_s1.1 = _ := emitLut6_val (hOk.of_extends hRec.1) t
          rw [hg0]
          simp only [hEvalPadX, hEvalPadY]
          simp [evalBitAt, blockP, blockG, blockX, blockY, hj0']
      · next hjne =>
        set gj_s1 := emitLut6 s _ _ _ _ _ _ _
        set pj_s2 := emitLut6 gj_s1.2 _ _ _ _ _ _ _
        have hRec := ih (j + 1) pj_s2.2 (accP.push pj_s2.1) (accG.push gj_s1.1)
          (by omega) (by omega) (by simp [hAP]) (by simp [hAG])
        refine ⟨(emitLut6_extends _ _ _ _ _ _ _ _).trans ((emitLut6_extends _ _ _ _ _ _ _ _).trans hRec.1),
          hRec.2.1, hRec.2.2.1, fun hOk hAcc k hk => ?_⟩
        apply hRec.2.2.2 hOk (fun i hi => ?_) k hk
        rw [hpush accP pj_s2.1 i hAP hi, hpush accG gj_s1.1 i hAG hi]
        by_cases hij : i < j
        · simp only [hij, ↓reduceIte]; apply hAcc i hij
        · have hieq : i = j := by omega
          subst i
          simp only [Nat.lt_irrefl, ↓reduceIte]
          have hOk2 := hOk.of_extends hRec.1
          have hOk1 := hOk2.of_extends (emitLut6_extends _ _ _ _ _ _ _ _)
          have hgj : evalBitAt (env t) gj_s1.1 = _ := emitLut6_val hOk1 t
          have hpj : evalBitAt (env t) pj_s2.1 = _ := emitLut6_val hOk2 t
          rw [hpj, hgj]
          simp only [hEvalPadX, hEvalPadY]
          simp [blockP, blockG, blockX, blockY, hjne]
  apply hterm (m - j) j s accP accG rfl hjm hAP hAG

/-- Value of bits `0 .. k - 1` of an `Array Bit`. -/
private def arrBitsVal (st : Nat → Bool) (arr : Array Bit) : Nat → Nat
  | 0 => 0
  | k + 1 => arrBitsVal st arr k + 2 ^ k * b2n (evalBitAt st (arr.getD k .zero))

private theorem arrBitsVal_toList (st : Nat → Bool) (arr : Array Bit) :
    bitsVal st arr.toList = arrBitsVal st arr arr.size := by
  have hgen : ∀ (l : List Bit), bitsVal st l = arrBitsVal st l.toArray l.length := by
    intro l
    have hrec : ∀ (xs : List Bit) (k : Nat), k ≤ xs.length →
        bitsVal st (xs.take k) = arrBitsVal st xs.toArray k := by
      intro xs k
      induction k with
      | zero => intro _; simp [bitsVal, arrBitsVal]
      | succ k ih =>
        intro hk
        have htake : xs.take (k + 1) = xs.take k ++ [xs[k]'(by omega)] := by
          rw [List.take_succ_eq_append_getElem (by omega)]
        rw [htake, bitsVal_append, List.length_take_of_le (by omega), ih (by omega)]
        simp only [bitsVal, Nat.mul_zero, Nat.add_zero, arrBitsVal, Array.getD, List.size_toArray]
        have hlt : k < xs.length := by omega
        simp [hlt, Nat.mul_comm]
    have h := hrec l l.length (Nat.le_refl _)
    simpa using h
  have := hgen arr.toList
  simpa using this

private theorem arrBitsVal_push (st : Nat → Bool) (arr : Array Bit) (v : Bit) :
    arrBitsVal st (arr.push v) (arr.size + 1) =
      arrBitsVal st arr arr.size + 2 ^ arr.size * b2n (evalBitAt st v) := by
  have hlt : ∀ k ≤ arr.size, arrBitsVal st (arr.push v) k = arrBitsVal st arr k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [arrBitsVal, ih (by omega), Array.getD, Array.size_push]
      have h1 : k < arr.size := by omega
      have h2 : k < arr.size + 1 := by omega
      simp [h1, h2, Array.getElem_push_lt]
  simp only [arrBitsVal, hlt arr.size (Nat.le_refl _)]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  simp

/-- Value of padded effective `X` / `Y` over `0 .. k - 1`. -/
private def padVal (st : Nat → Bool) (arr : Array Bit) (w : Nat) (inv pad : Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => padVal st arr w inv pad k + 2 ^ k * b2n (effY inv (bitAtPad st arr w pad k))

private theorem padVal_eq_arrBitsVal_false (st : Nat → Bool) (arr : Array Bit) (w : Nat) (pad : Bool) :
    padVal st arr w false pad w = arrBitsVal st arr w := by
  have h : ∀ k ≤ w, padVal st arr w false pad k = arrBitsVal st arr k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [padVal, arrBitsVal, ih (by omega), effY, bitAtPad]
      have hlt : k < w := by omega
      simp [hlt]
  apply h w (Nat.le_refl w)

private theorem padVal_eq_inv_true (st : Nat → Bool) (arr : Array Bit) (w : Nat) (pad : Bool) :
    padVal st arr w true pad w + arrBitsVal st arr w = 2 ^ w - 1 := by
  have h : ∀ k ≤ w, padVal st arr w true pad k + arrBitsVal st arr k = 2 ^ k - 1 := by
    intro k
    induction k with
    | zero => intro _; simp [padVal, arrBitsVal]
    | succ k ih =>
      intro hk
      have hlt : k < w := by omega
      simp only [padVal, arrBitsVal, effY, bitAtPad, hlt, ↓reduceIte]
      have hih := ih (by omega)
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      cases evalBitAt st (arr.getD k .zero) <;> simp [b2n, hpow] <;> omega
  apply h w (Nat.le_refl w)

private theorem padVal_block_step (st : Nat → Bool) (xa ya : Array Bit) (w : Nat) (invY : Bool) (j : Nat) :
    padVal st xa w false false (3 * (j + 1)) = padVal st xa w false false (3 * j) + 2 ^ (3 * j) * blockX st xa w j ∧
    padVal st ya w invY (!invY) (3 * (j + 1)) = padVal st ya w invY (!invY) (3 * j) + 2 ^ (3 * j) * blockY st ya w invY j := by
  have h3 : 3 * (j + 1) = 3 * j + 2 + 1 := by omega
  have hp1 : 2 ^ (3 * j + 1) = 2 ^ (3 * j) * 2 := by rw [Nat.pow_succ]
  have hp2 : 2 ^ (3 * j + 2) = 2 ^ (3 * j) * 4 := by rw [Nat.pow_succ, hp1]; grind
  constructor
  · rw [h3]; simp only [padVal, effY, Bool.false_eq_true, ↓reduceIte, blockX, v3, hp1, hp2]; grind
  · rw [h3]; simp only [padVal, blockY, v3, hp1, hp2]; grind

/-- Padding bits `k ∈ [w, 3*m)` satisfy `x_k = 0, y_eff_k = 1`, so `padX = padX_w` and
    `padY = padY_w + (2^(3*m) - 2^w)`! -/
private theorem padVal_above_w (st : Nat → Bool) (xa ya : Array Bit) (w k : Nat) (invY : Bool)
    (hwk : w ≤ k) :
    padVal st xa w false false k = padVal st xa w false false w ∧
    padVal st ya w invY (!invY) k = padVal st ya w invY (!invY) w + (2 ^ k - 2 ^ w) := by
  induction k with
  | zero =>
    have hw0 : w = 0 := by omega
    subst hw0; simp
  | succ k ih =>
    by_cases hle : w ≤ k
    · obtain ⟨hx, hy⟩ := ih hle
      have hnot : ¬(k < w) := by omega
      have hle2 : 2 ^ w ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      constructor
      · simp only [padVal, effY, bitAtPad, hnot, ↓reduceIte, Bool.false_eq_true, b2n, Nat.mul_zero, Nat.add_zero, hx]
      · simp only [padVal, bitAtPad, hnot, ↓reduceIte, hy]
        have heff : b2n (effY invY (!invY)) = 1 := by cases invY <;> decide
        have hposK : 0 < 2 ^ k := Nat.pow_pos (by omega)
        have hposW : 0 < 2 ^ w := Nat.pow_pos (by omega)
        rw [heff, Nat.mul_one, show 2 ^ (k + 1) = 2 ^ k + 2 ^ k from hpow]; omega
    · have hweq : w = k + 1 := by omega
      subst hweq; simp

private theorem block3_sum_arith (a0 a1 a2 b0 b1 b2 c : Bool) :
    let s0 := xor (xor a0 b0) c
    let s1 := xor (xor a1 b1) (decide (b2n a0 + b2n b0 + b2n c ≥ 2))
    let s2 := xor (xor a2 b2) (decide (b2n a0 + 2 * b2n a1 + b2n b0 + 2 * b2n b1 + b2n c ≥ 4))
    let co := decide (v3 a0 a1 a2 + v3 b0 b1 b2 + b2n c ≥ 8)
    b2n s0 + 2 * b2n s1 + 4 * b2n s2 + 8 * b2n co = v3 a0 a1 a2 + v3 b0 b1 b2 + b2n c := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> cases c <;> decide

private theorem block2_sum_arith (a0 a1 b0 b1 c : Bool) :
    let s0 := xor (xor a0 b0) c
    let s1 := xor (xor a1 b1) (decide (b2n a0 + b2n b0 + b2n c ≥ 2))
    let co := decide (b2n a0 + 2 * b2n a1 + b2n b0 + 2 * b2n b1 + b2n c ≥ 4)
    b2n s0 + 2 * b2n s1 + 4 * b2n co = b2n a0 + 2 * b2n a1 + b2n b0 + 2 * b2n b1 + b2n c := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c <;> decide

private theorem block1_sum_arith (a0 b0 c : Bool) :
    let s0 := xor (xor a0 b0) c
    let co := decide (b2n a0 + b2n b0 + b2n c ≥ 2)
    b2n s0 + 2 * b2n co = b2n a0 + b2n b0 + b2n c := by
  cases a0 <;> cases b0 <;> cases c <;> decide

/-- Telescoping exact carry invariant: for `0 ≤ j ≤ m`,
    `padX(3*j) + padY(3*j) + c0 = sum(3*j) + 2^(3*j) * exactBlockCarry j`! -/
private theorem exactBlockCarry_eq_div (st : Nat → Bool) (xa ya : Array Bit) (w : Nat)
    (invY c0Val : Bool) (j : Nat) :
    b2n (exactBlockCarry st xa ya w invY c0Val j) =
      (padVal st xa w false false (3 * j) + padVal st ya w invY (!invY) (3 * j) + b2n c0Val) / 2 ^ (3 * j) := by
  induction j with
  | zero => simp [exactBlockCarry, padVal]
  | succ j ih =>
    obtain ⟨hx, hy⟩ := padVal_block_step st xa ya w invY j
    have hltX : padVal st xa w false false (3 * j) < 2 ^ (3 * j) := by
      have h : ∀ k, padVal st xa w false false k < 2 ^ k := by
        intro k; induction k with
        | zero => simp [padVal]
        | succ k ik =>
          simp only [padVal, Nat.pow_succ]
          have : 2 ^ k * b2n (effY false (bitAtPad st xa w false k)) ≤ 2 ^ k := by
            cases bitAtPad st xa w false k <;> simp [effY, b2n]
          omega
      apply h
    have hltY : padVal st ya w invY (!invY) (3 * j) < 2 ^ (3 * j) := by
      have h : ∀ k, padVal st ya w invY (!invY) k < 2 ^ k := by
        intro k; induction k with
        | zero => simp [padVal]
        | succ k ik =>
          simp only [padVal, Nat.pow_succ]
          have : 2 ^ k * b2n (effY invY (bitAtPad st ya w (!invY) k)) ≤ 2 ^ k := by
            cases effY invY (bitAtPad st ya w (!invY) k) <;> simp [b2n]
          omega
      apply h
    set S := padVal st xa w false false (3 * j) + padVal st ya w invY (!invY) (3 * j) + b2n c0Val
    have hSlt : S < 2 * 2 ^ (3 * j) := by
      have : b2n c0Val ≤ 1 := by cases c0Val <;> decide
      omega
    have hdivS : S / 2 ^ (3 * j) = b2n (exactBlockCarry st xa ya w invY c0Val j) := ih.symm
    have hmodS := Nat.div_add_mod S (2 ^ (3 * j))
    have hpow : 2 ^ (3 * (j + 1)) = 8 * 2 ^ (3 * j) := by
      rw [show 3 * (j + 1) = 3 * j + 3 by omega, Nat.pow_add]; grind
    have hpos : 0 < 2 ^ (3 * j) := Nat.pow_pos (by omega)
    rw [hx, hy, hpow]
    have htot : padVal st xa w false false (3 * j) + 2 ^ (3 * j) * blockX st xa w j +
        (padVal st ya w invY (!invY) (3 * j) + 2 ^ (3 * j) * blockY st ya w invY j) + b2n c0Val =
        S % 2 ^ (3 * j) + 2 ^ (3 * j) * (blockX st xa w j + blockY st ya w invY j + b2n (exactBlockCarry st xa ya w invY c0Val j)) := by
      rw [← hdivS]; grind
    rw [htot, Nat.mul_comm 8 (2 ^ (3 * j)), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (Nat.mod_lt S hpos), Nat.zero_add]
    simp only [exactBlockCarry]
    have hbx : blockX st xa w j < 8 := v3_lt _ _ _
    have hby : blockY st ya w invY j < 8 := v3_lt _ _ _
    set c := b2n (exactBlockCarry st xa ya w invY c0Val j)
    have hbc : c ≤ 1 := by dsimp only [c]; cases exactBlockCarry st xa ya w invY c0Val j <;> decide
    by_cases hge : blockX st xa w j + blockY st ya w invY j + c ≥ 8
    · simp only [hge, decide_true, b2n, ↓reduceIte]; omega
    · simp only [hge, decide_false, b2n, Bool.false_eq_true, ↓reduceIte]; omega

private theorem emitBlockSumsAux_spec (s : GenState) (xs ys curP curG : Array Bit)
    (w m stride : Nat) (invY c0Val : Bool) (j : Nat) (acc : Array Bit)
    (hwpos : 0 < w) (hm : m = (w + 2) / 3) (hjm : j ≤ m)
    (hAccSz : acc.size = min (3 * j) w)
    (env : NetEnv) (t : Nat) :
    let res := emitBlockSumsAux s xs ys curP curG w m stride invY c0Val j acc
    GenExtends s res.2 ∧ res.1.size = w ∧
    (GenOk env res.2 →
     (∀ jb < m, evalCarrySpec (env t) (getBlockCarryIn curP curG stride (if c0Val then .one else .zero) jb) =
        exactBlockCarry (env t) xs ys w invY c0Val jb) →
     arrBitsVal (env t) acc (min (3 * j) w) =
       (padVal (env t) xs w false false (min (3 * j) w) +
        padVal (env t) ys w invY (!invY) (min (3 * j) w) + b2n c0Val) % 2 ^ (min (3 * j) w) →
     arrBitsVal (env t) res.1 w =
       (padVal (env t) xs w false false w + padVal (env t) ys w invY (!invY) w + b2n c0Val) % 2 ^ w) := by
  have hterm : ∀ rem, ∀ j s acc, m - j = rem → j ≤ m → acc.size = min (3 * j) w →
      let res := emitBlockSumsAux s xs ys curP curG w m stride invY c0Val j acc
      GenExtends s res.2 ∧ res.1.size = w ∧
      (GenOk env res.2 →
       (∀ jb < m, evalCarrySpec (env t) (getBlockCarryIn curP curG stride (if c0Val then .one else .zero) jb) =
          exactBlockCarry (env t) xs ys w invY c0Val jb) →
       arrBitsVal (env t) acc (min (3 * j) w) =
         (padVal (env t) xs w false false (min (3 * j) w) +
          padVal (env t) ys w invY (!invY) (min (3 * j) w) + b2n c0Val) % 2 ^ (min (3 * j) w) →
       arrBitsVal (env t) res.1 w =
         (padVal (env t) xs w false false w + padVal (env t) ys w invY (!invY) w + b2n c0Val) % 2 ^ w) := by
    intro rem
    induction rem with
    | zero =>
      intro j s acc hrem hjm hSz
      have hjeq : j = m := by omega
      subst j
      have hmin : min (3 * m) w = w := by omega
      unfold emitBlockSumsAux
      simp only [Nat.lt_irrefl, ↓reduceDIte]
      rw [hmin] at hSz
      refine ⟨GenExtends.refl s, hSz, fun _ _ hAcc => by simpa [hmin] using hAcc⟩
    | succ rem ih =>
      intro j s acc hrem hjm hSz
      have hjlt : j < m := by omega
      have h3j_lt_w : 3 * j < w := by omega
      have hminJ : min (3 * j) w = 3 * j := by omega
      rw [hminJ] at hSz
      -- Factor out the common 3-bit step proof regardless of `single` vs `pair` carry spec!
      have hStepArith : ∀ (s0 b1 b2 : Bit) (acc' : Array Bit),
          (∀ (b0v : Bool),
            evalBitAt (env t) s0 = xor (xor (evalBitAt (env t) (xs.getD (3 * j) .zero))
              (effY invY (evalBitAt (env t) (ys.getD (3 * j) .zero)))) b0v →
            (3 * j + 1 < w →
              evalBitAt (env t) b1 = xor (xor (evalBitAt (env t) (xs.getD (3 * j + 1) .zero))
                (effY invY (evalBitAt (env t) (ys.getD (3 * j + 1) .zero))))
                (decide (b2n (evalBitAt (env t) (xs.getD (3 * j) .zero)) +
                         b2n (effY invY (evalBitAt (env t) (ys.getD (3 * j) .zero))) + b2n b0v ≥ 2))) →
            (3 * j + 2 < w →
              evalBitAt (env t) b2 = xor (xor (evalBitAt (env t) (xs.getD (3 * j + 2) .zero))
                (effY invY (evalBitAt (env t) (ys.getD (3 * j + 2) .zero))))
                (decide (b2n (evalBitAt (env t) (xs.getD (3 * j) .zero)) +
                         2 * b2n (evalBitAt (env t) (xs.getD (3 * j + 1) .zero)) +
                         b2n (effY invY (evalBitAt (env t) (ys.getD (3 * j) .zero))) +
                         2 * b2n (effY invY (evalBitAt (env t) (ys.getD (3 * j + 1) .zero))) + b2n b0v ≥ 4))) →
            b0v = exactBlockCarry (env t) xs ys w invY c0Val j →
            acc' = (let a1 := acc.push s0
                    let a2 := if 3 * j + 1 < w then a1.push b1 else a1
                    if 3 * j + 2 < w then a2.push b2 else a2) →
            arrBitsVal (env t) acc (3 * j) =
              (padVal (env t) xs w false false (3 * j) + padVal (env t) ys w invY (!invY) (3 * j) + b2n c0Val) % 2 ^ (3 * j) →
            acc'.size = min (3 * (j + 1)) w ∧
            arrBitsVal (env t) acc' (min (3 * (j + 1)) w) =
              (padVal (env t) xs w false false (min (3 * (j + 1)) w) +
               padVal (env t) ys w invY (!invY) (min (3 * (j + 1)) w) + b2n c0Val) % 2 ^ (min (3 * (j + 1)) w)) := by
        intro s0 b1 b2 acc' b0v hs0 hb1 hb2 hcin hacc' hPrev
        subst hacc'
        set P := padVal (env t) xs w false false (3 * j) + padVal (env t) ys w invY (!invY) (3 * j) + b2n c0Val
        have hdiv : P / 2 ^ (3 * j) = b2n b0v := by
          rw [hcin]; symm; apply exactBlockCarry_eq_div
        have hPeq : P = P % 2 ^ (3 * j) + 2 ^ (3 * j) * b2n b0v := by
          rw [← hdiv]; have := Nat.div_add_mod P (2 ^ (3 * j)); grind
        have hPmodLt : P % 2 ^ (3 * j) < 2 ^ (3 * j) := Nat.mod_lt P (Nat.pow_pos (by omega))
        set a0 := evalBitAt (env t) (xs.getD (3 * j) .zero)
        set y0 := effY invY (evalBitAt (env t) (ys.getD (3 * j) .zero))
        have hpa0 : effY false (bitAtPad (env t) xs w false (3 * j)) = a0 := by simp [effY, bitAtPad, h3j_lt_w, a0]
        have hpy0 : effY invY (bitAtPad (env t) ys w (!invY) (3 * j)) = y0 := by simp [bitAtPad, h3j_lt_w, y0]
        by_cases h2 : 3 * j + 2 < w
        · have h1 : 3 * j + 1 < w := by omega
          have hmin' : min (3 * (j + 1)) w = 3 * j + 3 := by omega
          simp only [h1, h2, ↓reduceIte, Array.size_push, hSz, hmin']
          refine ⟨trivial, ?_⟩
          have hsz1 : (acc.push s0).size = 3 * j + 1 := by simp [hSz]
          have hsz2 : ((acc.push s0).push b1).size = 3 * j + 2 := by simp [hSz]
          have hval := arrBitsVal_push (env t) ((acc.push s0).push b1) b2
          rw [hsz2] at hval; rw [hval]
          have hval2 := arrBitsVal_push (env t) (acc.push s0) b1
          rw [hsz1] at hval2; rw [hval2]
          have hval1 := arrBitsVal_push (env t) acc s0
          rw [hSz] at hval1; rw [hval1, hPrev, hs0, hb1 h1, hb2 h2]
          set a1 := evalBitAt (env t) (xs.getD (3 * j + 1) .zero)
          set y1 := effY invY (evalBitAt (env t) (ys.getD (3 * j + 1) .zero))
          set a2 := evalBitAt (env t) (xs.getD (3 * j + 2) .zero)
          set y2 := effY invY (evalBitAt (env t) (ys.getD (3 * j + 2) .zero))
          have har := block3_sum_arith a0 a1 a2 y0 y1 y2 b0v
          have hpa1 : effY false (bitAtPad (env t) xs w false (3 * j + 1)) = a1 := by simp [effY, bitAtPad, h1, a1]
          have hpy1 : effY invY (bitAtPad (env t) ys w (!invY) (3 * j + 1)) = y1 := by simp [bitAtPad, h1, y1]
          have hpa2 : effY false (bitAtPad (env t) xs w false (3 * j + 2)) = a2 := by simp [effY, bitAtPad, h2, a2]
          have hpy2 : effY invY (bitAtPad (env t) ys w (!invY) (3 * j + 2)) = y2 := by simp [bitAtPad, h2, y2]
          have hpad : padVal (env t) xs w false false (3 * j + 3) +
              padVal (env t) ys w invY (!invY) (3 * j + 3) + b2n c0Val =
              P % 2 ^ (3 * j) + 2 ^ (3 * j) * (v3 a0 a1 a2 + v3 y0 y1 y2 + b2n b0v) := by
            have hp1 : 2 ^ (3 * j + 1) = 2 ^ (3 * j) * 2 := by rw [Nat.pow_succ]
            have hp2 : 2 ^ (3 * j + 2) = 2 ^ (3 * j) * 4 := by rw [Nat.pow_succ, hp1]; grind
            simp only [padVal, hpa0, hpy0, hpa1, hpy1, hpa2, hpy2, v3, hp1, hp2]
            grind
          rw [hpad, ← har]
          set s0v := xor (xor a0 y0) b0v
          set s1v := xor (xor a1 y1) (decide (b2n a0 + b2n y0 + b2n b0v ≥ 2))
          set s2v := xor (xor a2 y2) (decide (b2n a0 + 2 * b2n a1 + b2n y0 + 2 * b2n y1 + b2n b0v ≥ 4))
          set cov := decide (v3 a0 a1 a2 + v3 y0 y1 y2 + b2n b0v ≥ 8)
          have hpow3 : 2 ^ (3 * j + 3) = 2 ^ (3 * j) * 8 := by rw [Nat.pow_add]
          have hLHS : P % 2 ^ (3 * j) + 2 ^ (3 * j) * b2n s0v + 2 ^ (3 * j + 1) * b2n s1v +
              2 ^ (3 * j + 2) * b2n s2v =
              P % 2 ^ (3 * j) + 2 ^ (3 * j) * (b2n s0v + 2 * b2n s1v + 4 * b2n s2v) := by
            have hp1 : 2 ^ (3 * j + 1) = 2 ^ (3 * j) * 2 := by rw [Nat.pow_succ]
            have hp2 : 2 ^ (3 * j + 2) = 2 ^ (3 * j) * 4 := by rw [Nat.pow_succ, hp1]; grind
            rw [hp1, hp2]; grind
          have hsumLt : P % 2 ^ (3 * j) + 2 ^ (3 * j) * (b2n s0v + 2 * b2n s1v + 4 * b2n s2v) < 2 ^ (3 * j + 3) := by
            have hlt8 : b2n s0v + 2 * b2n s1v + 4 * b2n s2v ≤ 7 := by cases s0v <;> cases s1v <;> cases s2v <;> decide
            have hmul : 2 ^ (3 * j) * (b2n s0v + 2 * b2n s1v + 4 * b2n s2v) ≤ 2 ^ (3 * j) * 7 :=
              Nat.mul_le_mul_left _ hlt8
            rw [hpow3]; omega
          have hRHS : P % 2 ^ (3 * j) + 2 ^ (3 * j) * (b2n s0v + 2 * b2n s1v + 4 * b2n s2v + 8 * b2n cov) =
              (P % 2 ^ (3 * j) + 2 ^ (3 * j) * (b2n s0v + 2 * b2n s1v + 4 * b2n s2v)) +
              2 ^ (3 * j + 3) * b2n cov := by rw [hpow3]; grind
          rw [hLHS, hRHS, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsumLt]
        · by_cases h1 : 3 * j + 1 < w
          · have hmin' : min (3 * (j + 1)) w = 3 * j + 2 := by omega
            simp only [h1, h2, ↓reduceIte, Array.size_push, hSz, hmin']
            refine ⟨trivial, ?_⟩
            have hsz1 : (acc.push s0).size = 3 * j + 1 := by simp [hSz]
            have hval2 := arrBitsVal_push (env t) (acc.push s0) b1
            rw [hsz1] at hval2; rw [hval2]
            have hval1 := arrBitsVal_push (env t) acc s0
            rw [hSz] at hval1; rw [hval1, hPrev, hs0, hb1 h1]
            set a1 := evalBitAt (env t) (xs.getD (3 * j + 1) .zero)
            set y1 := effY invY (evalBitAt (env t) (ys.getD (3 * j + 1) .zero))
            have har := block2_sum_arith a0 a1 y0 y1 b0v
            have hpa1 : effY false (bitAtPad (env t) xs w false (3 * j + 1)) = a1 := by simp [effY, bitAtPad, h1, a1]
            have hpy1 : effY invY (bitAtPad (env t) ys w (!invY) (3 * j + 1)) = y1 := by simp [bitAtPad, h1, y1]
            have hpad : padVal (env t) xs w false false (3 * j + 2) +
                padVal (env t) ys w invY (!invY) (3 * j + 2) + b2n c0Val =
                P % 2 ^ (3 * j) + 2 ^ (3 * j) * (b2n a0 + 2 * b2n a1 + b2n y0 + 2 * b2n y1 + b2n b0v) := by
              have hp1 : 2 ^ (3 * j + 1) = 2 ^ (3 * j) * 2 := by rw [Nat.pow_succ]
              simp only [padVal, hpa0, hpy0, hpa1, hpy1, hp1]; grind
            rw [hpad, ← har]
            set s0v := xor (xor a0 y0) b0v
            set s1v := xor (xor a1 y1) (decide (b2n a0 + b2n y0 + b2n b0v ≥ 2))
            set cov := decide (b2n a0 + 2 * b2n a1 + b2n y0 + 2 * b2n y1 + b2n b0v ≥ 4)
            have hpow2 : 2 ^ (3 * j + 2) = 2 ^ (3 * j) * 4 := by rw [Nat.pow_add]
            have hLHS : P % 2 ^ (3 * j) + 2 ^ (3 * j) * b2n s0v + 2 ^ (3 * j + 1) * b2n s1v =
                P % 2 ^ (3 * j) + 2 ^ (3 * j) * (b2n s0v + 2 * b2n s1v) := by
              have hp1 : 2 ^ (3 * j + 1) = 2 ^ (3 * j) * 2 := by rw [Nat.pow_succ]
              rw [hp1]; grind
            have hsumLt : P % 2 ^ (3 * j) + 2 ^ (3 * j) * (b2n s0v + 2 * b2n s1v) < 2 ^ (3 * j + 2) := by
              have hlt4 : b2n s0v + 2 * b2n s1v ≤ 3 := by cases s0v <;> cases s1v <;> decide
              have hmul : 2 ^ (3 * j) * (b2n s0v + 2 * b2n s1v) ≤ 2 ^ (3 * j) * 3 :=
                Nat.mul_le_mul_left _ hlt4
              rw [hpow2]; omega
            have hRHS : P % 2 ^ (3 * j) + 2 ^ (3 * j) * (b2n s0v + 2 * b2n s1v + 4 * b2n cov) =
                (P % 2 ^ (3 * j) + 2 ^ (3 * j) * (b2n s0v + 2 * b2n s1v)) + 2 ^ (3 * j + 2) * b2n cov := by
              rw [hpow2]; grind
            rw [hLHS, hRHS, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsumLt]
          · have hmin' : min (3 * (j + 1)) w = 3 * j + 1 := by omega
            simp only [h1, h2, ↓reduceIte, Array.size_push, hSz, hmin']
            refine ⟨trivial, ?_⟩
            have hval1 := arrBitsVal_push (env t) acc s0
            rw [hSz] at hval1; rw [hval1, hPrev, hs0]
            have har := block1_sum_arith a0 y0 b0v
            have hpad : padVal (env t) xs w false false (3 * j + 1) +
                padVal (env t) ys w invY (!invY) (3 * j + 1) + b2n c0Val =
                P % 2 ^ (3 * j) + 2 ^ (3 * j) * (b2n a0 + b2n y0 + b2n b0v) := by
              simp only [padVal, hpa0, hpy0]; grind
            rw [hpad, ← har]
            set s0v := xor (xor a0 y0) b0v
            set cov := decide (b2n a0 + b2n y0 + b2n b0v ≥ 2)
            have hpow1 : 2 ^ (3 * j + 1) = 2 ^ (3 * j) * 2 := by rw [Nat.pow_succ]
            have hsumLt : P % 2 ^ (3 * j) + 2 ^ (3 * j) * b2n s0v < 2 ^ (3 * j + 1) := by
              have hlt2 : b2n s0v ≤ 1 := by cases s0v <;> decide
              have hmul : 2 ^ (3 * j) * b2n s0v ≤ 2 ^ (3 * j) * 1 := Nat.mul_le_mul_left _ hlt2
              rw [hpow1]; omega
            have hRHS : P % 2 ^ (3 * j) + 2 ^ (3 * j) * (b2n s0v + 2 * b2n cov) =
                (P % 2 ^ (3 * j) + 2 ^ (3 * j) * b2n s0v) + 2 ^ (3 * j + 1) * b2n cov := by
              rw [hpow1]; grind
            rw [hRHS, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsumLt]
      -- Now instantiate `emitBlockSumsAux` on `single` vs `pair`!
      unfold emitBlockSumsAux
      simp only [hjlt, ↓reduceDIte, h3j_lt_w, ↓reduceIte]
      cases hcs : getBlockCarryIn curP curG stride (if c0Val then .one else .zero) j with
      | single cin =>
        dsimp only
        set s0_s1 := emitLut3 s (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero) cin
          fun a0 b0 c => xor (xor a0 (effY invY b0)) c
        set p2 :=
          if 3 * j + 1 < w then
            let x1 := xs.getD (3 * j + 1) .zero; let y1 := ys.getD (3 * j + 1) .zero
            let (sb1, s') := emitLut5 s0_s1.2 (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero) x1 y1 cin
              fun a0 b0 a1 b1 c => xor (xor a1 (effY invY b1)) (decide (b2n a0 + b2n (effY invY b0) + b2n c ≥ 2))
            ((acc.push s0_s1.1).push sb1, s')
          else (acc.push s0_s1.1, s0_s1.2)
        set p3 :=
          if 3 * j + 2 < w then
            let x1 := xs.getD (3 * j + 1) .zero; let y1 := ys.getD (3 * j + 1) .zero
            let x2 := xs.getD (3 * j + 2) .zero; let y2 := ys.getD (3 * j + 2) .zero
            if j == 0 then
              let (sb2, s') := emitLut6 p2.2 (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero) x1 y1 x2 y2
                fun a0 b0 a1 b1 a2 b2 =>
                  xor (xor a2 (effY invY b2))
                    (decide (b2n a0 + 2 * b2n a1 + b2n (effY invY b0) + 2 * b2n (effY invY b1) + b2n c0Val ≥ 4))
              (p2.1.push sb2, s')
            else
              let (s20, s2a) := emitLut6 p2.2 (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero) x1 y1 x2 y2
                fun a0 b0 a1 b1 a2 b2 =>
                  xor (xor a2 (effY invY b2))
                    (decide (b2n a0 + 2 * b2n a1 + b2n (effY invY b0) + 2 * b2n (effY invY b1) ≥ 4))
              let (s21, s2b) := emitLut6 s2a (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero) x1 y1 x2 y2
                fun a0 b0 a1 b1 a2 b2 =>
                  xor (xor a2 (effY invY b2))
                    (decide (b2n a0 + 2 * b2n a1 + b2n (effY invY b0) + 2 * b2n (effY invY b1) + 1 ≥ 4))
              let (sb2, s2c) := emitLut3 s2b s20 s21 cin fun v0 v1 c => if c then v1 else v0
              (p2.1.push sb2, s2c)
          else p2
        have hExt1 : GenExtends s0_s1.2 p2.2 := by
          dsimp only [p2]; split
          · apply emitLut5_extends
          · apply GenExtends.refl
        have hExt2 : GenExtends p2.2 p3.2 := by
          dsimp only [p3]; split
          · split
            · apply emitLut6_extends
            · apply (emitLut6_extends _ _ _ _ _ _ _ _).trans
                ((emitLut6_extends _ _ _ _ _ _ _ _).trans (emitLut3_extends _ _ _ _ _))
          · apply GenExtends.refl
        have hSzP3 : p3.1.size = min (3 * (j + 1)) w := by
          dsimp only [p3, p2]
          by_cases h2 : 3 * j + 2 < w
          · have h1 : 3 * j + 1 < w := by omega
            simp only [h1, h2, ↓reduceIte]
            split <;> simp [hSz] <;> omega
          · by_cases h1 : 3 * j + 1 < w
            · simp [h1, h2, hSz]; omega
            · simp [h1, h2, hSz]; omega
        have hRec := ih (j + 1) p3.2 p3.1 (by omega) (by omega) hSzP3
        refine ⟨(emitLut3_extends _ _ _ _ _).trans (hExt1.trans (hExt2.trans hRec.1)), hRec.2.1,
          fun hOk hCar hPrev => ?_⟩
        apply hRec.2.2 hOk hCar
        have hOk3 := hOk.of_extends hRec.1
        have hOk2 := hOk3.of_extends hExt2
        have hOk1 := hOk2.of_extends hExt1
        have hcinEq : evalBitAt (env t) cin = exactBlockCarry (env t) xs ys w invY c0Val j := by
          have := hCar j hjlt; rw [hcs] at this; apply this
        have hs0 := emitLut3_val hOk1 t
        set b1 : Bit :=
          if 3 * j + 1 < w then
            (emitLut5 s0_s1.2 (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero)
              (xs.getD (3 * j + 1) .zero) (ys.getD (3 * j + 1) .zero) cin
              fun a0 b0 a1 b1 c => xor (xor a1 (effY invY b1)) (decide (b2n a0 + b2n (effY invY b0) + b2n c ≥ 2))).1
          else .zero
        set b2 : Bit :=
          if 3 * j + 2 < w then
            if j == 0 then
              (emitLut6 p2.2 (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero)
                (xs.getD (3 * j + 1) .zero) (ys.getD (3 * j + 1) .zero)
                (xs.getD (3 * j + 2) .zero) (ys.getD (3 * j + 2) .zero)
                fun a0 b0 a1 b1 a2 b2 =>
                  xor (xor a2 (effY invY b2))
                    (decide (b2n a0 + 2 * b2n a1 + b2n (effY invY b0) + 2 * b2n (effY invY b1) + b2n c0Val ≥ 4))).1
            else
              let x1 := xs.getD (3 * j + 1) .zero; let y1 := ys.getD (3 * j + 1) .zero
              let x2 := xs.getD (3 * j + 2) .zero; let y2 := ys.getD (3 * j + 2) .zero
              let (s20, s2a) := emitLut6 p2.2 (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero) x1 y1 x2 y2
                fun a0 b0 a1 b1 a2 b2 =>
                  xor (xor a2 (effY invY b2))
                    (decide (b2n a0 + 2 * b2n a1 + b2n (effY invY b0) + 2 * b2n (effY invY b1) ≥ 4))
              let (s21, s2b) := emitLut6 s2a (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero) x1 y1 x2 y2
                fun a0 b0 a1 b1 a2 b2 =>
                  xor (xor a2 (effY invY b2))
                    (decide (b2n a0 + 2 * b2n a1 + b2n (effY invY b0) + 2 * b2n (effY invY b1) + 1 ≥ 4))
              (emitLut3 s2b s20 s21 cin fun v0 v1 c => if c then v1 else v0).1
          else .zero
        have hAr := (hStepArith s0_s1.1 b1 b2 p3.1 (evalBitAt (env t) cin) hs0
          (fun h1 => by
            dsimp only [b1]; simp only [h1, ↓reduceIte]
            dsimp only [p2] at hOk2; simp only [h1, ↓reduceIte] at hOk2
            apply emitLut5_val hOk2 t)
          (fun h2 => by
            dsimp only [b2]; simp only [h2, ↓reduceIte]
            dsimp only [p3] at hOk3; simp only [h2, ↓reduceIte] at hOk3
            split at hOk3
            · next hj0 =>
              have hj0' : j = 0 := by simpa using hj0
              simp only [hj0, ↓reduceIte]
              have hv := emitLut6_val hOk3 t
              have hc0 : evalBitAt (env t) cin = c0Val := by
                rw [hcinEq, hj0']; rfl
              simpa [hc0] using hv
            · next hjne =>
              simp only [hjne, Bool.false_eq_true, ↓reduceIte]
              have hOk2b := hOk3.of_extends (emitLut3_extends _ _ _ _ _)
              have hOk2a := hOk2b.of_extends (emitLut6_extends _ _ _ _ _ _ _ _)
              rw [emitLut3_val hOk3 t, emitLut6_val hOk2a t, emitLut6_val hOk2b t]
              cases evalBitAt (env t) cin <;> simp [b2n])
          hcinEq
          (by
            dsimp only [p3, p2, b1, b2]
            by_cases h2 : 3 * j + 2 < w
            · have h1 : 3 * j + 1 < w := by omega
              simp only [h1, h2, ↓reduceIte]
              split <;> rfl
            · by_cases h1 : 3 * j + 1 < w
              · simp [h1, h2]
              · simp [h1, h2])
          (by simpa [hminJ] using hPrev)).2
        apply hAr
      | pair gh ph gl =>
        dsimp only
        set s0_s1 := emitLut5 s (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero) gh ph gl
          fun a0 b0 g1 p1 g0 => xor (xor a0 (effY invY b0)) (g1 || (p1 && g0))
        set p2 :=
          if 3 * j + 1 < w then
            let x1 := xs.getD (3 * j + 1) .zero; let y1 := ys.getD (3 * j + 1) .zero
            let (s10, s1a) := emitLut4 s0_s1.2 (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero) x1 y1
              fun a0 b0 a1 b1 => xor (xor a1 (effY invY b1)) (decide (b2n a0 + b2n (effY invY b0) ≥ 2))
            let (s11, s1b) := emitLut4 s1a (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero) x1 y1
              fun a0 b0 a1 b1 => xor (xor a1 (effY invY b1)) (decide (b2n a0 + b2n (effY invY b0) + 1 ≥ 2))
            let (sb1, s1c) := emitLut5 s1b s10 s11 gh ph gl fun v0 v1 g1 p1 g0 =>
              if (g1 || (p1 && g0)) then v1 else v0
            ((acc.push s0_s1.1).push sb1, s1c)
          else (acc.push s0_s1.1, s0_s1.2)
        set p3 :=
          if 3 * j + 2 < w then
            let x1 := xs.getD (3 * j + 1) .zero; let y1 := ys.getD (3 * j + 1) .zero
            let x2 := xs.getD (3 * j + 2) .zero; let y2 := ys.getD (3 * j + 2) .zero
            let (s20, s2a) := emitLut6 p2.2 (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero) x1 y1 x2 y2
              fun a0 b0 a1 b1 a2 b2 =>
                xor (xor a2 (effY invY b2))
                  (decide (b2n a0 + 2 * b2n a1 + b2n (effY invY b0) + 2 * b2n (effY invY b1) ≥ 4))
            let (s21, s2b) := emitLut6 s2a (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero) x1 y1 x2 y2
              fun a0 b0 a1 b1 a2 b2 =>
                xor (xor a2 (effY invY b2))
                  (decide (b2n a0 + 2 * b2n a1 + b2n (effY invY b0) + 2 * b2n (effY invY b1) + 1 ≥ 4))
            let (sb2, s2c) := emitLut5 s2b s20 s21 gh ph gl fun v0 v1 g1 p1 g0 =>
              if (g1 || (p1 && g0)) then v1 else v0
            (p2.1.push sb2, s2c)
          else p2
        have hExt1 : GenExtends s0_s1.2 p2.2 := by
          dsimp only [p2]; split
          · apply (emitLut4_extends _ _ _ _ _ _).trans
              ((emitLut4_extends _ _ _ _ _ _).trans (emitLut5_extends _ _ _ _ _ _ _))
          · apply GenExtends.refl
        have hExt2 : GenExtends p2.2 p3.2 := by
          dsimp only [p3]; split
          · apply (emitLut6_extends _ _ _ _ _ _ _ _).trans
              ((emitLut6_extends _ _ _ _ _ _ _ _).trans (emitLut5_extends _ _ _ _ _ _ _))
          · apply GenExtends.refl
        have hSzP3 : p3.1.size = min (3 * (j + 1)) w := by
          dsimp only [p3, p2]
          by_cases h2 : 3 * j + 2 < w
          · have h1 : 3 * j + 1 < w := by omega
            simp [h1, h2, hSz]; omega
          · by_cases h1 : 3 * j + 1 < w
            · simp [h1, h2, hSz]; omega
            · simp [h1, h2, hSz]; omega
        have hRec := ih (j + 1) p3.2 p3.1 (by omega) (by omega) hSzP3
        refine ⟨(emitLut5_extends _ _ _ _ _ _ _).trans (hExt1.trans (hExt2.trans hRec.1)), hRec.2.1,
          fun hOk hCar hPrev => ?_⟩
        apply hRec.2.2 hOk hCar
        have hOk3 := hOk.of_extends hRec.1
        have hOk2 := hOk3.of_extends hExt2
        have hOk1 := hOk2.of_extends hExt1
        set cv := evalBitAt (env t) gh || (evalBitAt (env t) ph && evalBitAt (env t) gl)
        have hcinEq : cv = exactBlockCarry (env t) xs ys w invY c0Val j := by
          have := hCar j hjlt; rw [hcs] at this; apply this
        have hs0 := emitLut5_val hOk1 t
        set b1 : Bit :=
          if 3 * j + 1 < w then
            let x1 := xs.getD (3 * j + 1) .zero; let y1 := ys.getD (3 * j + 1) .zero
            let (s10, s1a) := emitLut4 s0_s1.2 (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero) x1 y1
              fun a0 b0 a1 b1 => xor (xor a1 (effY invY b1)) (decide (b2n a0 + b2n (effY invY b0) ≥ 2))
            let (s11, s1b) := emitLut4 s1a (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero) x1 y1
              fun a0 b0 a1 b1 => xor (xor a1 (effY invY b1)) (decide (b2n a0 + b2n (effY invY b0) + 1 ≥ 2))
            (emitLut5 s1b s10 s11 gh ph gl fun v0 v1 g1 p1 g0 =>
              if (g1 || (p1 && g0)) then v1 else v0).1
          else .zero
        set b2 : Bit :=
          if 3 * j + 2 < w then
            let x1 := xs.getD (3 * j + 1) .zero; let y1 := ys.getD (3 * j + 1) .zero
            let x2 := xs.getD (3 * j + 2) .zero; let y2 := ys.getD (3 * j + 2) .zero
            let (s20, s2a) := emitLut6 p2.2 (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero) x1 y1 x2 y2
              fun a0 b0 a1 b1 a2 b2 =>
                xor (xor a2 (effY invY b2))
                  (decide (b2n a0 + 2 * b2n a1 + b2n (effY invY b0) + 2 * b2n (effY invY b1) ≥ 4))
            let (s21, s2b) := emitLut6 s2a (xs.getD (3 * j) .zero) (ys.getD (3 * j) .zero) x1 y1 x2 y2
              fun a0 b0 a1 b1 a2 b2 =>
                xor (xor a2 (effY invY b2))
                  (decide (b2n a0 + 2 * b2n a1 + b2n (effY invY b0) + 2 * b2n (effY invY b1) + 1 ≥ 4))
            (emitLut5 s2b s20 s21 gh ph gl fun v0 v1 g1 p1 g0 =>
              if (g1 || (p1 && g0)) then v1 else v0).1
          else .zero
        have hAr := (hStepArith s0_s1.1 b1 b2 p3.1 cv hs0
          (fun h1 => by
            dsimp only [b1]; simp only [h1, ↓reduceIte]
            dsimp only [p2] at hOk2; simp only [h1, ↓reduceIte] at hOk2
            have hOk1b := hOk2.of_extends (emitLut5_extends _ _ _ _ _ _ _)
            have hOk1a := hOk1b.of_extends (emitLut4_extends _ _ _ _ _ _)
            have hv := emitLut5_val hOk2 t
            have hv0 := emitLut4_val hOk1a t
            have hv1 := emitLut4_val hOk1b t
            rw [hv, hv0, hv1]
            cases hcv : cv <;> simp [cv, hcv, b2n])
          (fun h2 => by
            dsimp only [b2]; simp only [h2, ↓reduceIte]
            dsimp only [p3] at hOk3; simp only [h2, ↓reduceIte] at hOk3
            have hOk2b := hOk3.of_extends (emitLut5_extends _ _ _ _ _ _ _)
            have hOk2a := hOk2b.of_extends (emitLut6_extends _ _ _ _ _ _ _ _)
            have hv := emitLut5_val hOk3 t
            have hv0 := emitLut6_val hOk2a t
            have hv1 := emitLut6_val hOk2b t
            rw [hv, hv0, hv1]
            cases hcv : cv <;> simp [cv, hcv, b2n])
          hcinEq
          (by
            dsimp only [p3, p2, b1, b2]
            by_cases h2 : 3 * j + 2 < w
            · have h1 : 3 * j + 1 < w := by omega
              simp [h1, h2]
            · by_cases h1 : 3 * j + 1 < w
              · simp [h1, h2]
              · simp [h1, h2])
          (by simpa [hminJ] using hPrev)).2
        apply hAr
  apply hterm (m - j) j s acc rfl hjm hAccSz

/-- **Master Theorem for `emitAdd3Bit`**: works uniformly for ALL widths `W`, addition or
    subtraction (`invY`), carry-in `c0Val`, fused 5-level CPA (`fusedLast = true`) or 4-level
    prefix (`fusedLast = false`), and optional sum/cout pruning! -/
theorem emitAdd3Bit_spec (s : GenState) (xs ys : List Bit) (c0Val invY fusedLast needSum needCout : Bool)
    (hlen : xs.length = ys.length) :
    let r := emitAdd3Bit s xs ys c0Val invY fusedLast needSum needCout
    GenExtends s r.2.2 ∧ (needSum = true → r.1.length = xs.length) ∧
    ∀ (env : NetEnv), GenOk env r.2.2 → ∀ t,
      let X := bitsVal (env t) xs
      let Yeff := if invY then 2 ^ xs.length - 1 - bitsVal (env t) ys else bitsVal (env t) ys
      (needSum = true → bitsVal (env t) r.1 = (X + Yeff + b2n c0Val) % 2 ^ xs.length) ∧
      (needCout = true → evalBitAt (env t) r.2.1 = decide (X + Yeff + b2n c0Val ≥ 2 ^ xs.length)) := by
  by_cases hw0 : xs.length = 0
  · cases xs with
    | cons _ _ => simp at hw0
    | nil =>
      cases ys with
      | cons _ _ => simp at hlen
      | nil =>
        refine ⟨by simp [emitAdd3Bit, GenExtends.refl], fun _ => by simp [emitAdd3Bit],
          fun env _ t => ⟨fun _ => by simp [emitAdd3Bit, bitsVal, Nat.mod_one], fun _ => ?_⟩⟩
        simp only [emitAdd3Bit, List.length_nil, beq_self_eq_true, ↓reduceIte, bitsVal, Nat.pow_zero]
        cases invY <;> cases c0Val <;> simp [evalBitAt, b2n]
  · have hwpos : 0 < xs.length := Nat.pos_of_ne_zero hw0
    set w := xs.length
    set m := (w + 2) / 3
    have hmpos : 0 < m := by omega
    have hwm : w ≤ 3 * m := by omega
    have hpowFuel : m ≤ 1 * 3 ^ w := by
      have h1 : ∀ k, k ≤ 3 ^ k := by
        intro k; induction k with
        | zero => decide
        | succ k ik =>
          have hpos3 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by omega)
          rw [Nat.pow_succ]; omega
      have : m ≤ w := by omega
      have := h1 w; omega
    have hbeq0 : (xs.length == 0) = false := beq_false_of_ne hw0
    simp only [emitAdd3Bit, hbeq0, Bool.false_eq_true, ↓reduceIte]
    set xa := xs.toArray
    set ya := ys.toArray
    set pg := emitBlockPGsAux s xa ya w m invY c0Val 0 #[] #[]
    set lp := emitRadix3Loop w pg.2.2 pg.1 pg.2.1 1 m fusedLast
    set sm := if needSum then emitBlockSumsAux lp.2.2.2 xa ya lp.1 lp.2.1 w m lp.2.2.1 invY c0Val 0 #[] else (#[], lp.2.2.2)
    set co :=
      if needCout then
        if m - 1 < lp.2.2.1 then (lp.2.1.getD (m - 1) .zero, sm.2)
        else emitLut3 sm.2 (lp.2.1.getD (m - 1) .zero) (lp.1.getD (m - 1) .zero)
               (lp.2.1.getD (lp.2.2.1 - 1) .zero) fun g1 p1 g0 => g1 || (p1 && g0)
      else (.zero, sm.2)
    have hPG_ext : GenExtends s pg.2.2 :=
      (emitBlockPGsAux_spec s xa ya w m invY c0Val 0 #[] #[] (Nat.zero_le m) rfl rfl (fun _ _ => false) 0).1
    have hPG_szP : pg.1.size = m :=
      (emitBlockPGsAux_spec s xa ya w m invY c0Val 0 #[] #[] (Nat.zero_le m) rfl rfl (fun _ _ => false) 0).2.1
    have hPG_szG : pg.2.1.size = m :=
      (emitBlockPGsAux_spec s xa ya w m invY c0Val 0 #[] #[] (Nat.zero_le m) rfl rfl (fun _ _ => false) 0).2.2.1
    have hLP_all := fun env t =>
      emitRadix3Loop_spec w pg.2.2 pg.1 pg.2.1 1 m fusedLast (by omega) hpowFuel hPG_szP hPG_szG
        (blockP (env t) xa ya w invY) (blockG (env t) xa ya w invY c0Val) env t
    have hLP_ext : GenExtends pg.2.2 lp.2.2.2 := (hLP_all (fun _ _ => false) 0).1
    have hStridePos : 0 < lp.2.2.1 := (hLP_all (fun _ _ => false) 0).2.2.2.1
    have hStrideBound : if fusedLast then m ≤ lp.2.2.1 * 2 else m ≤ lp.2.2.1 :=
      (hLP_all (fun _ _ => false) 0).2.2.2.2.1
    have hSM_ext : GenExtends lp.2.2.2 sm.2 := by
      dsimp only [sm]; split
      · apply (emitBlockSumsAux_spec lp.2.2.2 xa ya lp.1 lp.2.1 w m lp.2.2.1 invY c0Val 0 #[]
          hwpos rfl (Nat.zero_le m) rfl (fun _ _ => false) 0).1
      · apply GenExtends.refl
    have hCO_ext : GenExtends sm.2 co.2 := by
      dsimp only [co]; split
      · split
        · apply GenExtends.refl
        · apply emitLut3_extends
      · apply GenExtends.refl
    refine ⟨hPG_ext.trans (hLP_ext.trans (hSM_ext.trans hCO_ext)), fun hns => ?_, fun env hOk t => ?_⟩
    · dsimp only [sm]; simp only [hns, ↓reduceIte, Array.length_toList]
      apply (emitBlockSumsAux_spec lp.2.2.2 xa ya lp.1 lp.2.1 w m lp.2.2.1 invY c0Val 0 #[]
        hwpos rfl (Nat.zero_le m) rfl (fun _ _ => false) 0).2.1
    · have hOkSM := hOk.of_extends hCO_ext
      have hOkLP := hOkSM.of_extends hSM_ext
      have hOkPG := hOkLP.of_extends hLP_ext
      have hPG_spec := (emitBlockPGsAux_spec s xa ya w m invY c0Val 0 #[] #[] (Nat.zero_le m) rfl rfl env t).2.2.2
        hOkPG (fun _ hk => by omega)
      have hLP_spec := (hLP_all env t).2.2.2.2.2 hOkLP (fun k hk => by
        have h := hPG_spec k hk
        simpa [pgRange, Nat.div_one, Nat.mod_one, pg] using h)
      -- Helper: for any `k < m`, the prefix carry OUT of block `k` is `exactBlockCarry (k + 1)`!
      have hCarryOut : ∀ k < m,
          (if k < lp.2.2.1 then evalBitAt (env t) (lp.2.1.getD k .zero)
           else evalBitAt (env t) (lp.2.1.getD k .zero) ||
                (evalBitAt (env t) (lp.1.getD k .zero) &&
                 evalBitAt (env t) (lp.2.1.getD (lp.2.2.1 - 1) .zero))) =
          exactBlockCarry (env t) xs.toArray ys.toArray w invY c0Val (k + 1) := by
        intro k hk
        rw [← pgRange_eq_exactBlockCarry]
        by_cases hks : k < lp.2.2.1
        · simp only [hks, ↓reduceIte]
          have h := hLP_spec k hk
          have hd : k / lp.2.2.1 = 0 := Nat.div_eq_of_lt hks
          have hm0 : k % lp.2.2.1 = k := Nat.mod_eq_of_lt hks
          rw [hd, hm0, Nat.zero_mul] at h
          have := congrArg Prod.snd h; simpa using this
        · simp only [hks, ↓reduceIte]
          have hm2 : m ≤ lp.2.2.1 * 2 := by
            cases fusedLast <;> simp at hStrideBound <;> omega
          have hkdiv : k / lp.2.2.1 = 1 := by
            rw [show k = (k - lp.2.2.1) + lp.2.2.1 * 1 by omega,
                Nat.add_mul_div_left _ _ hStridePos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hkmod : k % lp.2.2.1 = k - lp.2.2.1 := by
            rw [show k = (k - lp.2.2.1) + lp.2.2.1 * 1 by omega,
                Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            omega
          have hK := hLP_spec k hk
          rw [hkdiv, hkmod, Nat.one_mul] at hK
          have hS1 := hLP_spec (lp.2.2.1 - 1) (by omega)
          have hd1 : (lp.2.2.1 - 1) / lp.2.2.1 = 0 := Nat.div_eq_of_lt (by omega)
          have hm1 : (lp.2.2.1 - 1) % lp.2.2.1 = lp.2.2.1 - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hd1, hm1, Nat.zero_mul] at hS1
          have hcomb := pgRange_comb2 (blockP (env t) xa ya w invY) (blockG (env t) xa ya w invY c0Val)
            0 (lp.2.2.1 - 1) (k - lp.2.2.1)
          dsimp only at hcomb
          have heq1 : 0 + (lp.2.2.1 - 1) + 1 = lp.2.2.1 := by omega
          have heq2 : (lp.2.2.1 - 1) + 1 + (k - lp.2.2.1) = k := by omega
          rw [heq1, heq2] at hcomb
          rw [hcomb, ← hS1, ← hK]
      have hPadX : padVal (env t) xa w false false w = bitsVal (env t) xs := by
        rw [padVal_eq_arrBitsVal_false]
        have := arrBitsVal_toList (env t) xa
        simpa [xa, w] using this.symm
      have hPadY : padVal (env t) ya w invY (!invY) w =
          if invY then 2 ^ w - 1 - bitsVal (env t) ys else bitsVal (env t) ys := by
        have hYarr : arrBitsVal (env t) ya w = bitsVal (env t) ys := by
          have := arrBitsVal_toList (env t) ya
          simpa [ya, w, hlen] using this.symm
        cases invY with
        | false =>
          have := padVal_eq_arrBitsVal_false (env t) ya w true
          simpa [hYarr] using this
        | true =>
          have := padVal_eq_inv_true (env t) ya w false
          have hlt : bitsVal (env t) ys < 2 ^ w := by
            rw [show w = ys.length from hlen]; apply bitsVal_lt
          simp only [Bool.not_true, ↓reduceIte]; omega
      constructor
      · intro hns
        have hSM_all := emitBlockSumsAux_spec lp.2.2.2 xa ya lp.1 lp.2.1 w m lp.2.2.1 invY c0Val 0 #[]
          hwpos rfl (Nat.zero_le m) rfl env t
        dsimp only [sm] at hOkSM ⊢
        simp only [hns, ↓reduceIte] at hOkSM ⊢
        have hSum := hSM_all.2.2 hOkSM (fun jb hjb => by
          simp only [getBlockCarryIn]
          by_cases h0 : jb = 0
          · subst h0; simp only [beq_self_eq_true, ↓reduceIte, evalCarrySpec, exactBlockCarry]
            cases c0Val <;> rfl
          · simp only [show (jb == 0) = false by simp [h0], Bool.false_eq_true, ↓reduceIte]
            have hc := hCarryOut (jb - 1) (by omega)
            rw [show jb - 1 + 1 = jb by omega] at hc
            split
            · next hlt => simp only [hlt, ↓reduceIte] at hc; apply hc
            · next hge => simp only [hge, ↓reduceIte] at hc; apply hc)
          (by simp [arrBitsVal, padVal, Nat.mod_one])
        have htoL := arrBitsVal_toList (env t) (emitBlockSumsAux lp.2.2.2 xa ya lp.1 lp.2.1 w m lp.2.2.1 invY c0Val 0 #[]).1
        rw [hSM_all.2.1] at htoL
        rw [htoL, hSum, hPadX, hPadY]
      · intro hnc
        dsimp only [co] at hOk ⊢
        simp only [hnc, ↓reduceIte] at hOk ⊢
        have hCoEq : evalBitAt (env t) co.1 = exactBlockCarry (env t) xa ya w invY c0Val m := by
          have hc := hCarryOut (m - 1) (by omega)
          rw [show m - 1 + 1 = m by omega] at hc
          dsimp only [co]
          simp only [hnc, ↓reduceIte]
          split at hOk
          · next hlt =>
            simp only [hlt, ↓reduceIte] at hc ⊢; apply hc
          · next hge =>
            simp only [hge, ↓reduceIte] at hc ⊢
            rw [emitLut3_val hOk t]; apply hc
        rw [show (if m - 1 < lp.2.2.1 then (lp.2.1.getD (m - 1) .zero, sm.2)
                 else emitLut3 sm.2 (lp.2.1.getD (m - 1) .zero) (lp.1.getD (m - 1) .zero)
                   (lp.2.1.getD (lp.2.2.1 - 1) .zero) fun g1 p1 g0 => g1 || (p1 && g0)).1 = co.1 by
              dsimp only [co]; simp [hnc]]
        rw [hCoEq]
        have hdiv := exactBlockCarry_eq_div (env t) xa ya w invY c0Val m
        obtain ⟨hAX, hAY⟩ := padVal_above_w (env t) xa ya w (3 * m) invY hwm
        rw [hAX, hAY, hPadX, hPadY] at hdiv
        set X := bitsVal (env t) xs
        set Yeff := if invY then 2 ^ w - 1 - bitsVal (env t) ys else bitsVal (env t) ys
        have hXlt : X < 2 ^ w := bitsVal_lt _ _
        have hYlt : Yeff < 2 ^ w := by
          cases invY with
          | false =>
            have : bitsVal (env t) ys < 2 ^ ys.length := bitsVal_lt _ _
            simpa [Yeff, w, hlen] using this
          | true =>
            have hpos : 0 < 2 ^ w := Nat.pow_pos (by omega)
            dsimp only [Yeff]; simp only [↓reduceIte]; omega
        have hle2 : 2 ^ w ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right (by omega) hwm
        have hc0le : b2n c0Val ≤ 1 := by cases c0Val <;> decide
        have hpos3 : 0 < 2 ^ (3 * m) := Nat.pow_pos (by omega)
        set V := X + (Yeff + (2 ^ (3 * m) - 2 ^ w)) + b2n c0Val
        by_cases hge : X + Yeff + b2n c0Val ≥ 2 ^ w
        · have h1 : 2 ^ (3 * m) ≤ V := by dsimp only [V]; omega
          have h2 : V < 2 * 2 ^ (3 * m) := by dsimp only [V]; omega
          have hd1 : V / 2 ^ (3 * m) = 1 := by
            rw [show V = (V - 2 ^ (3 * m)) + 2 ^ (3 * m) * 1 by omega,
                Nat.add_mul_div_left _ _ hpos3, Nat.div_eq_of_lt (by omega), Nat.zero_add]
          rw [hd1] at hdiv
          cases he : exactBlockCarry (env t) xa ya w invY c0Val m
          · simp [he, b2n] at hdiv
          · simp [hge]
        · have h1 : V < 2 ^ (3 * m) := by dsimp only [V]; omega
          have hd0 : V / 2 ^ (3 * m) = 0 := Nat.div_eq_of_lt h1
          rw [hd0] at hdiv
          cases he : exactBlockCarry (env t) xa ya w invY c0Val m
          · simp [hge]
          · simp [he, b2n] at hdiv

end Graphiti.RTLIL.VerifiedArithSizeDepth
