/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Gates
import Graphiti.Projects.AtomicActions.Lowering.Ram
import Graphiti.Projects.AtomicActions.Lowering.OnePass

/-!
# A netlist as equations between words

A big circuit is long to write as a list of RTLIL cells, because every gate needs numbers for its
nets, and every use of a part of a bus needs a lemma.  Here a circuit is a list of lines:

```
nets 100: a 32, b 32, c 32, up 1
[c ::= a + b, reg a (mux up c a) (some 0)]
```

An `Exp w` is a word of `w` bits, made of standard RTLIL cells: one for each operation.  Taking a
part of a word and putting words together are only wires.  `cellsOf` gives each gate its nets, and
`lines_hold` says once and for all that the cells mean what the lines say.  Then a proof about the
circuit uses equations between `BitVec`s (`Line.Holds`), and never sees a cell.
-/

namespace Graphiti.AtomicActions.Lowering

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

/-! ## Words -/

inductive Exp : Nat → Type
  | net (n : Nat) (w : Nat) : Exp w
  | lit (w n : Nat) : Exp w
  /-- `n` bits, from the bit `k` on. -/
  | part {w : Nat} (a : Exp w) (k n : Nat) : Exp n
  /-- The high bits first. -/
  | cat {m n : Nat} (a : Exp m) (b : Exp n) : Exp (m + n)
  | rep (w : Nat) (a : Exp 1) : Exp w
  | rev {w : Nat} (a : Exp w) : Exp w
  | not {w : Nat} (a : Exp w) : Exp w
  | bin {w : Nat} (o : BinaryOp) (a b : Exp w) : Exp w
  | eq {w : Nat} (a b : Exp w) : Exp 1
  /-- Is a bit 1? -/
  | any {w : Nat} (a : Exp w) : Exp 1
  | all {w : Nat} (a : Exp w) : Exp 1
  /-- If `s` then `a` else `b`. -/
  | mux {w : Nat} (s : Exp 1) (a b : Exp w) : Exp w

namespace Exp

variable {w m n : Nat}

instance : AndOp (Exp w) := ⟨.bin .and⟩
instance : OrOp (Exp w) := ⟨.bin .or⟩
instance : XorOp (Exp w) := ⟨.bin .xor⟩
instance : Add (Exp w) := ⟨.bin .add⟩
instance : Complement (Exp w) := ⟨.not⟩
instance : HAppend (Exp m) (Exp n) (Exp (m + n)) := ⟨.cat⟩
instance {k : Nat} : OfNat (Exp w) k := ⟨.lit w k⟩

/-- One bit. -/
abbrev bit (a : Exp w) (k : Nat) : Exp 1 := a.part k 1

/-- Is it this number? -/
abbrev is (a : Exp w) (n : Nat) : Exp 1 := a.eq (.lit w n)

/-- One word out of four, and out of eight. -/
def mux4 (s₁ s₀ : Exp 1) (x₀ x₁ x₂ x₃ : Exp w) : Exp w := mux s₁ (mux s₀ x₃ x₂) (mux s₀ x₁ x₀)
def mux8 (s₂ s₁ s₀ : Exp 1) (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : Exp w) : Exp w :=
  mux s₂ (mux4 s₁ s₀ x₄ x₅ x₆ x₇) (mux4 s₁ s₀ x₀ x₁ x₂ x₃)

/-- The nets are the bits of `σ`. -/
def eval (σ : Nat → Bool) : {w : Nat} → Exp w → BitVec w
  | _, net n w => Nets.eval σ w (bus w n)
  | _, lit w n => BitVec.ofNat w n
  | _, part a k n => (a.eval σ).extractLsb' k n
  | _, cat a b => a.eval σ ++ b.eval σ
  | _, rep w a => if (a.eval σ).getLsbD 0 then BitVec.allOnes w else 0#w
  | _, rev a => (a.eval σ).reverse
  | _, not a => ~~~a.eval σ
  | w, bin o a b => evalBinaryOp o false false w (a.eval σ) (b.eval σ)
  | _, eq a b => .ofBool (a.eval σ == b.eval σ)
  | _, any a => .ofBool (a.eval σ != 0)
  | _, all a => .ofBool (a.eval σ == BitVec.allOnes _)
  | _, mux s a b => if (s.eval σ).getLsbD 0 then a.eval σ else b.eval σ

/-- The value of a condition. -/
def on (σ : Nat → Bool) (a : Exp 1) : Bool := (a.eval σ).getLsbD 0

section

variable {σ : Nat → Bool} {a b : Exp w} {c d s : Exp 1}

@[simp] theorem eval_lit {k : Nat} : (lit w k).eval σ = BitVec.ofNat w k := rfl
@[simp] theorem eval_num {k : Nat} : (no_index (OfNat.ofNat k) : Exp w).eval σ = BitVec.ofNat w k := rfl
@[simp] theorem eval_part {k n : Nat} : (a.part k n).eval σ = (a.eval σ).extractLsb' k n := rfl
@[simp] theorem eval_cat {a : Exp m} {b : Exp n} : (a ++ b).eval σ = a.eval σ ++ b.eval σ := rfl
@[simp] theorem eval_rep : (rep w c).eval σ = if c.on σ then BitVec.allOnes w else 0#w := rfl
@[simp] theorem eval_rev : a.rev.eval σ = (a.eval σ).reverse := rfl
@[simp] theorem eval_not : (~~~a).eval σ = ~~~a.eval σ := rfl
@[simp] theorem eval_and : (a &&& b).eval σ = a.eval σ &&& b.eval σ := by
  change evalBinaryOp .and _ _ _ _ _ = _; simp
@[simp] theorem eval_or : (a ||| b).eval σ = a.eval σ ||| b.eval σ := by
  change evalBinaryOp .or _ _ _ _ _ = _; simp
@[simp] theorem eval_xor : (a ^^^ b).eval σ = a.eval σ ^^^ b.eval σ := by
  change evalBinaryOp .xor _ _ _ _ _ = _; simp
@[simp] theorem eval_add : (a + b).eval σ = a.eval σ + b.eval σ := by
  change evalBinaryOp .add _ _ _ _ _ = _; simp
@[simp] theorem eval_mux : (mux s a b).eval σ = if s.on σ then a.eval σ else b.eval σ := rfl

@[simp] theorem on_lit {k : Nat} : (lit 1 k).on σ = k.testBit 0 := by
  rw [on, eval_lit, BitVec.getLsbD_ofNat]; simp
@[simp] theorem on_num {k : Nat} : (no_index (OfNat.ofNat k) : Exp 1).on σ = k.testBit 0 := on_lit
@[simp] theorem on_part {k : Nat} : (a.part k 1).on σ = (a.eval σ).getLsbD k := by simp [on]
@[simp] theorem on_not : (~~~c).on σ = !c.on σ := by simp [on]
@[simp] theorem on_and : (c &&& d).on σ = (c.on σ && d.on σ) := by simp [on]
@[simp] theorem on_or : (c ||| d).on σ = (c.on σ || d.on σ) := by simp [on]
@[simp] theorem on_xor : (c ^^^ d).on σ = (c.on σ ^^ d.on σ) := by simp [on]
@[simp] theorem on_mux : (mux s c d).on σ = if s.on σ then c.on σ else d.on σ := by simp [on]; split <;> rfl
@[simp] theorem on_eq : (a.eq b).on σ = decide (a.eval σ = b.eval σ) := by
  simp [on, eval, beq_eq_decide]
@[simp] theorem on_any : a.any.on σ = decide (a.eval σ ≠ 0#w) := by
  simp [on, eval, bne, beq_eq_decide]
@[simp] theorem on_all : a.all.on σ = decide (a.eval σ = BitVec.allOnes w) := by
  simp [on, eval, beq_eq_decide]

theorem eval_bit : c.eval σ = .ofBool (c.on σ) := by
  rcases bit_cases (c.eval σ) with h | h <;> simp [on, h]

/-- Conditions are compared by their truth. -/
theorem bit_inj {τ : Nat → Bool} : c.eval σ = d.eval τ ↔ c.on σ = d.on τ := by
  rw [eval_bit, eval_bit (σ := τ)]
  cases c.on σ <;> cases d.on τ <;> simp

end

/-! ## Gates -/

/-- The bits, the next net that is free, and the gates.  `dst`: the nets that a gate should drive. -/
def build : {w : Nat} → Exp w → (dst : Option (List Bit)) → (n : Nat) → List Bit × Nat × List Cell
  | _, net n w, _, k => (bus w n, k, [])
  | _, lit w n, _, k => (constBits w n, k, [])
  | _, part a k n, _, i => let r := a.build none i; (((r.1 ++ List.replicate (k + n) Bit.zero).drop k).take n, r.2)
  | _, cat a b, _, i => let r := b.build none i; let s := a.build none r.2.1; (r.1 ++ s.1, s.2.1, r.2.2 ++ s.2.2)
  | _, rep w a, _, i => let r := a.build none i; (List.replicate w (r.1.headD .zero), r.2)
  | _, rev a, _, i => let r := a.build none i; (r.1.reverse, r.2)
  | w, not a, d, i => let r := a.build none i; let z := d.getD (bus w r.2.1)
    (z, r.2.1 + w, r.2.2 ++ [⟨"not", .unary .not false w w r.1 z⟩])
  | w, bin o a b, d, i => let r := a.build none i; let s := b.build none r.2.1; let z := d.getD (bus w s.2.1)
    (z, s.2.1 + w, r.2.2 ++ (s.2.2 ++ [⟨"op", .binary o false false w w w r.1 s.1 z⟩]))
  | _, eq (w := w) a b, d, i => let r := a.build none i; let s := b.build none r.2.1; let z := d.getD (bus 1 s.2.1)
    (z, s.2.1 + 1, r.2.2 ++ (s.2.2 ++ [⟨"eq", .binary .eq false false w w 1 r.1 s.1 z⟩]))
  | _, any (w := w) a, d, i => let r := a.build none i; let z := d.getD (bus 1 r.2.1)
    (z, r.2.1 + 1, r.2.2 ++ [⟨"any", .unary .reduceOr false w 1 r.1 z⟩])
  | _, all (w := w) a, d, i => let r := a.build none i; let z := d.getD (bus 1 r.2.1)
    (z, r.2.1 + 1, r.2.2 ++ [⟨"all", .unary .reduceAnd false w 1 r.1 z⟩])
  | w, mux s a b, d, i => let r := s.build none i; let x := a.build none r.2.1; let y := b.build none x.2.1
    let z := d.getD (bus w y.2.1)
    (z, y.2.1 + w, r.2.2 ++ (x.2.2 ++ (y.2.2 ++ [⟨"mux", .mux w y.1 x.1 r.1 z⟩])))

theorem eq_of_bits {env : NetEnv} {t w : Nat} {l : List Bit} {x : BitVec w} (hl : l.length = w)
    (h : ∀ i (hi : i < l.length), evalBit env t l[i] = x.getLsbD i) : evalBitsW env t w l = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [evalBitsW_getLsbD]
  simpa [hi, hl] using h i (hl ▸ hi)

theorem bits_of_eq {env : NetEnv} {t w : Nat} {l : List Bit} {x : BitVec w} (hl : l.length = w)
    (h : evalBitsW env t w l = x) : ∀ i (hi : i < l.length), evalBit env t l[i] = x.getLsbD i := by
  subst h
  intro i hi
  rw [evalBitsW_getLsbD]
  simp [hi, hl ▸ hi]

/-- **The gates compute the word.** -/
theorem build_eval {env : NetEnv} (e : Exp w) {d k} (hd : ∀ l ∈ d, l.length = w)
    (h : ∀ c ∈ (e.build d k).2.2, cellValid env c) : (e.build d k).1.length = w ∧
      ∀ t, evalBitsW env t w (e.build d k).1 = e.eval (env t) := by
  have dst : ∀ {w : Nat} {d : Option (List Bit)} {n}, (∀ l ∈ d, l.length = w) → (d.getD (bus w n)).length = w := by
    intro w d n h
    cases d <;> simp_all [bus_length]
  have none_ok : ∀ {w : Nat}, ∀ l ∈ (none : Option (List Bit)), l.length = w := by simp
  induction e generalizing d k with
  | net n w => exact ⟨bus_length, fun t => evalBitsW_eq_eval⟩
  | lit w n => exact ⟨by simp [build, constBits], fun t => constBits_eq⟩
  | part a i n ih =>
    obtain ⟨hl, ih⟩ := ih none_ok h
    refine ⟨by simp [build]; omega, fun t => eq_of_bits (by simp [build]; omega) fun j hj => ?_⟩
    have ih := bits_of_eq hl (ih t)
    simp only [build, List.length_take, List.length_drop, List.length_append, List.length_replicate, hl] at hj
    have : j < n := by omega
    simp only [build, List.getElem_take, List.getElem_drop, List.getElem_append, List.getElem_replicate, eval,
      BitVec.getLsbD_extractLsb', this, decide_true, Bool.true_and]
    split
    · exact ih _ _
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      rfl
  | cat a b iha ihb =>
    simp only [build, List.forall_mem_append] at h
    obtain ⟨la, iha⟩ := iha none_ok h.2
    obtain ⟨lb, ihb⟩ := ihb none_ok h.1
    exact ⟨by simp [build, la, lb]; omega, fun t => by simp only [build, append_eq lb, iha, ihb, eval]⟩
  | rep w a ih =>
    obtain ⟨hl, ih⟩ := ih none_ok h
    refine ⟨by simp [build], fun t => ?_⟩
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hl
    have := bits_of_eq hl (ih t) 0 (by omega)
    simp only [hb, List.getElem_cons_zero] at this
    simp only [build, hb, List.headD_cons, eval_replicate, evalBitsW_singleton, eval, this]
    cases (a.eval (env t)).getLsbD 0 <;> simp
  | rev a ih =>
    obtain ⟨hl, ih⟩ := ih none_ok h
    refine ⟨by simp [build, hl], fun t => eq_of_bits (by simp [build, hl]) fun j hj => ?_⟩
    have ih := bits_of_eq hl (ih t)
    simp only [build, List.length_reverse] at hj
    simp only [build, List.getElem_reverse, ih, eval, BitVec.getLsbD_reverse, BitVec.getMsbD, hl]
    simp [hl ▸ hj]
  | not a ih =>
    simp only [build, List.forall_mem_append, List.forall_mem_singleton] at h
    obtain ⟨hl, ih⟩ := ih none_ok h.1
    refine ⟨dst hd, fun t => ?_⟩
    exact (h.2 t).trans (by simp only [ih, evalUnaryOp, evalNot, rtlilExt_same, eval])
  | bin o a b iha ihb =>
    simp only [build, List.forall_mem_append, List.forall_mem_singleton] at h
    obtain ⟨-, iha⟩ := iha none_ok h.1
    obtain ⟨-, ihb⟩ := ihb none_ok h.2.1
    refine ⟨dst hd, fun t => ?_⟩
    exact (h.2.2 t).trans (by simp only [iha, ihb, eval])
  | eq a b iha ihb =>
    simp only [build, List.forall_mem_append, List.forall_mem_singleton] at h
    obtain ⟨-, iha⟩ := iha none_ok h.1
    obtain ⟨-, ihb⟩ := ihb none_ok h.2.1
    refine ⟨dst hd, fun t => ?_⟩
    exact (h.2.2 t).trans (by simp only [iha, ihb, evalBinaryOp, gate_eq, eval])
  | any a ih =>
    simp only [build, List.forall_mem_append, List.forall_mem_singleton] at h
    obtain ⟨-, ih⟩ := ih none_ok h.1
    refine ⟨dst hd, fun t => (h.2 t).trans ?_⟩
    simp [ih, eval]
  | all a ih =>
    simp only [build, List.forall_mem_append, List.forall_mem_singleton] at h
    obtain ⟨-, ih⟩ := ih none_ok h.1
    refine ⟨dst hd, fun t => (h.2 t).trans ?_⟩
    simp [ih, eval]
  | mux s a b ihs iha ihb =>
    simp only [build, List.forall_mem_append, List.forall_mem_singleton] at h
    obtain ⟨-, ihs⟩ := ihs none_ok h.1
    obtain ⟨-, iha⟩ := iha none_ok h.2.1
    obtain ⟨-, ihb⟩ := ihb none_ok h.2.2.1
    refine ⟨dst hd, fun t => (h.2.2.2 t).trans ?_⟩
    simp only [ihs, iha, ihb, gate_mux, eval]
    rcases bit_cases (s.eval (env t)) with e | e <;> simp [e]

end Exp

syntax netItem := ident num

/-- `nets 100: a 32, b 1` gives the names `a` and `b` to nets from 100 on, one word after the other.
`nets (n) 0: ...` counts from the number `n`, for a circuit that is used several times. -/
syntax "nets " ("(" ident ") ")? num ": " netItem,+ : command

macro_rules
  | `(nets $[($n:ident)]? $lo:num: $items:netItem,*) => do
    let mut k := lo.getNat
    let mut out : Array (Lean.TSyntax `command) := #[]
    for item in items.getElems do
      let `(netItem| $x:ident $w:num) := item | Lean.Macro.throwUnsupported
      let first := Lean.Syntax.mkNumLit (toString k)
      out := out.push (← match n with
        | some n => `(command| def $x ($n : Nat) : Exp $w := .net ($n + $first) $w)
        | none => `(command| def $x : Exp $w := .net $first $w))
      k := k + w.getNat
    return Lean.mkNullNode out

/-! ## Lines -/

inductive Line : Type
  /-- The nets `z` have the value `e`. -/
  | wire {w : Nat} (z e : Exp w)
  /-- A register `z`: its next value `d`, when it loads, and its first value. -/
  | reg {w : Nat} (z : Exp w) (d : Exp w) (en : Option (Exp 1)) (init : Option Nat)
  /-- A memory with one write port, and read ports that answer in the same cycle: the address, and
  the nets for the data. -/
  | ram {aw w : Nat} (blank : Bool) (en : Exp 1) (addr : Exp aw) (data : Exp w) (reads : List (Exp aw × Exp w))

@[inherit_doc] infix:40 " ::= " => Line.wire

namespace Line

/-- What a line says about the values of the nets, in every cycle. -/
def Holds (v : Nat → Nat → Bool) : Line → Prop
  | wire z e => ∀ t, z.eval (v t) = e.eval (v t)
  | reg z d en init => (∀ x ∈ init, ∀ n, z = .net n _ → z.eval (v 0) = BitVec.ofNat _ x) ∧
      ∀ t, z.eval (v (t + 1)) = if en.elim true (·.on (v t)) then d.eval (v t) else z.eval (v t)
  | ram (aw := aw) (w := w) blank en a d reads => ∃ f : Nat → BitVec aw → BitVec w, (blank → f 0 = fun _ => 0#w) ∧
      (∀ t, f (t + 1) = fun i => if en.on (v t) ∧ i = a.eval (v t) then d.eval (v t) else f t i) ∧
      ∀ r ∈ reads, ∀ t, r.2.eval (v t) = f t (r.1.eval (v t))

/-- The gates for several words. -/
def buildAll {α : Type} (f : α → Σ w, Exp w) : List α → Nat → List (List Bit) × Nat × List Cell
  | [], n => ([], n, [])
  | a :: l, n => let r := (f a).2.build none n; let s := buildAll f l r.2.1; (r.1 :: s.1, s.2.1, r.2.2 ++ s.2.2)

/-- Net 2 is the clock. -/
def build : Line → Nat → Nat × List Cell
  | wire (w := w) z e, n =>
    let y := z.build none n; let r := e.build (some y.1) y.2.1
    (r.2.1, y.2.2 ++ (r.2.2 ++ if r.1 = y.1 then [] else [⟨"wire", .unary .pos false w w r.1 y.1⟩]))
  | reg (w := w) z d none _, n =>
    let y := z.build none n; let r := d.build none y.2.1
    (r.2.1, y.2.2 ++ (r.2.2 ++ [⟨"reg", .dff w true [.net 2] r.1 y.1⟩]))
  | reg (w := w) z d (some en) _, n =>
    let y := z.build none n; let r := d.build none y.2.1; let s := en.build none r.2.1
    (s.2.1, y.2.2 ++ (r.2.2 ++ (s.2.2 ++ [⟨"reg", .dffe w true true [.net 2] r.1 s.1 y.1⟩])))
  | ram (aw := aw) (w := w) blank en a d reads, n =>
    let e := en.build none n; let x := a.build none e.2.1; let y := d.build none x.2.1
    let p := buildAll (fun r => ⟨aw, r.1⟩) reads y.2.1; let q := buildAll (fun r => ⟨w, r.2⟩) reads p.2.1
    (q.2.1, e.2.2 ++ (x.2.2 ++ (y.2.2 ++ (p.2.2 ++ (q.2.2 ++
      [⟨"ram", Lowering.ram aw w (.net 2) x.1 y.1 (e.1.headD .zero) (p.1.zip q.1) blank⟩])))))

/-- The first values, for the netlist. -/
def inits : Line → List (Nat × Bool)
  | reg (w := w) (.net n _) _ _ (some x) => (List.range w).map fun i => (n + i, x.testBit i)
  | _ => []

variable {env : NetEnv}

theorem buildAll_eval {α : Type} {f : α → Σ w, Exp w} {l : List α} {n} (h : ∀ c ∈ (buildAll f l n).2.2, cellValid env c) :
    (buildAll f l n).1.length = l.length ∧ ∀ i (hi : i < l.length), ∀ t,
      evalBitsW env t (f l[i]).1 ((buildAll f l n).1.getD i []) = (f l[i]).2.eval (env t) := by
  induction l generalizing n with
  | nil => simp [buildAll]
  | cons a l ih =>
    simp only [buildAll, List.forall_mem_append] at h
    have ha := ((f a).2.build_eval (by simp) h.1).2
    obtain ⟨hl, ih⟩ := ih h.2
    refine ⟨by simp [buildAll, hl], fun i hi t => ?_⟩
    cases i with
    | zero => simpa [buildAll] using ha t
    | succ i => simpa [buildAll] using ih i (by simpa using hi) t

/-- **The gates do what the line says.** -/
theorem build_holds {l : Line} {n} (h : ∀ c ∈ (l.build n).2, cellValid env c) (hi : ∀ p ∈ l.inits, env 0 p.1 = p.2) :
    l.Holds env := by
  cases l with
  | wire z e =>
    simp only [build, List.forall_mem_append] at h
    obtain ⟨hz, hz'⟩ := z.build_eval (by simp) h.1
    obtain ⟨-, he⟩ := e.build_eval (by simpa using hz) h.2.1
    intro t
    have h := h.2.2
    rw [← hz' t, ← he t]
    split at h
    · rename_i hy
      rw [hy]
    · simp only [List.forall_mem_singleton] at h
      exact (h t).trans (by simp only [evalUnaryOp, evalPos, rtlilExt_same])
  | reg z d en init =>
    have start : ∀ x ∈ init, ∀ n, z = .net n _ → z.eval (env 0) = BitVec.ofNat _ x := by
      rintro x rfl n rfl
      apply BitVec.eq_of_getLsbD_eq
      intro i h
      have := hi (n + i, x.testBit i) (by simp only [inits]; exact List.mem_map.mpr ⟨i, by simpa using h, rfl⟩)
      simp only [Exp.eval, Nets.eval, evalBitsW_getLsbD, bus_length]
      rw [BitVec.getLsbD_ofNat]
      simp [h, bus, show env 0 (n + i) = x.testBit i from this]
    refine ⟨start, fun t => ?_⟩
    cases en with
    | none =>
      simp only [build, List.forall_mem_append, List.forall_mem_singleton] at h
      rw [← (z.build_eval (by simp) h.1).2, ← (d.build_eval (by simp) h.2.1).2]
      exact h.2.2 t
    | some en =>
      simp only [build, List.forall_mem_append, List.forall_mem_singleton] at h
      have hz := (z.build_eval (by simp) h.1).2
      have he := (en.build_eval (by simp) h.2.2.1).2 t
      rw [← hz, ← hz, ← (d.build_eval (by simp) h.2.1).2]
      refine (h.2.2.2 t).trans ?_
      rw [load_eq, he]
      rcases bit_cases (en.eval (env t)) with e | e <;> simp [Exp.on, e]
  | ram blank en a d reads =>
    simp only [build, List.forall_mem_append, List.forall_mem_singleton] at h
    obtain ⟨he, ha, hd, hp, hq, h⟩ := h
    obtain ⟨le, he⟩ := en.build_eval (by simp) he
    have ha := (a.build_eval (by simp) ha).2
    have hd := (d.build_eval (by simp) hd).2
    obtain ⟨lp, hp⟩ := buildAll_eval hp
    obtain ⟨lq, hq⟩ := buildAll_eval hq
    obtain ⟨f, h₀, h₁, h₂⟩ := ram_runs h
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp le
    refine ⟨f, h₀, fun t => ?_, fun r hr t => ?_⟩
    · rw [h₁, ha, hd]
      have he := he t
      rw [hb] at he
      simp only [hb, List.headD_cons, he]
      rcases bit_cases (en.eval (env t)) with e | e <;> simp [Exp.on, e]
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      have := h₂ _ (List.getElem_mem (l := _) (n := i) (by simp [lp, lq, hi])) t
      simp only [List.getElem_zip] at this
      have hp := hp i hi t
      have hq := hq i hi t
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lp ▸ hi), List.getElem?_eq_getElem (lq ▸ hi),
        Option.getD_some] at hp hq
      rw [← hq, ← hp]
      exact this

/-! ### One clock cycle

A proof about one cycle needs only the nets `σ` in this cycle, and `σ'` in the next one. -/

/-- What a line says about a cycle.  Memories are not on nets: see `Runs`. -/
def At (σ σ' : Nat → Bool) : Line → Prop
  | wire z e => z.eval σ = e.eval σ
  | reg z d en _ => z.eval σ' = if en.elim true (·.on σ) then d.eval σ else z.eval σ
  | ram .. => True

theorem Holds.at {v : Nat → Nat → Bool} {l : Line} (h : l.Holds v) (t : Nat) : l.At (v t) (v (t + 1)) := by
  cases l with
  | wire => exact h t
  | reg => exact h.2 t
  | ram => trivial

/-- A register starts with this value. -/
theorem Holds.start {v : Nat → Nat → Bool} {n w x : Nat} {d : Exp w} {en} (h : (reg (.net n w) d en (some x)).Holds v) :
    (Exp.net n w).eval (v 0) = BitVec.ofNat w x := h.1 x rfl n rfl

section

variable {σ σ' : Nat → Bool} {w : Nat}

@[simp] theorem at_wire {z e : Exp w} : (z ::= e).At σ σ' ↔ z.eval σ = e.eval σ := Iff.rfl

@[simp high] theorem at_wire_bit {z e : Exp 1} : (z ::= e).At σ σ' ↔ z.on σ = e.on σ := Exp.bit_inj

@[simp] theorem at_reg {z d : Exp w} {init} : (reg z d none init).At σ σ' ↔ z.eval σ' = d.eval σ := by simp [At]

@[simp high] theorem at_reg_bit {z d : Exp 1} {init} : (reg z d none init).At σ σ' ↔ z.on σ' = d.on σ :=
  at_reg.trans Exp.bit_inj

@[simp] theorem at_load {z d : Exp w} {en init} :
    (reg z d (some en) init).At σ σ' ↔ z.eval σ' = if en.on σ then d.eval σ else z.eval σ := Iff.rfl

@[simp high] theorem at_load_bit {z d : Exp 1} {en init} :
    (reg z d (some en) init).At σ σ' ↔ z.on σ' = if en.on σ then d.on σ else z.on σ := by
  rw [at_load]
  split <;> exact Exp.bit_inj

end

end Line

/-- The gates of all lines, one line after the other. -/
def cellsOf : List Line → Nat → List Cell
  | [], _ => []
  | l :: ls, n => let r := l.build n; r.2 ++ cellsOf ls r.1

/-- A netlist with the ports `ports`.  Net 2 is the clock, and nothing else uses the nets from `n` on. -/
def netlist (name : String) (ports : List Port) (ls : List Line) (n : Nat) : YosysModule where
  name := name
  ports := ⟨"clk", .input, [.net 2]⟩ :: ports
  cells := cellsOf ls n
  inits := ls.flatMap Line.inits

/-- **A run of the netlist does what every line says.** -/
theorem lines_hold {name ports ls n env} (h : (netlist name ports ls n).valid env) : ∀ l ∈ ls, l.Holds env := by
  obtain ⟨hi, hc⟩ := h
  replace hi : ∀ l ∈ ls, ∀ p ∈ l.inits, env 0 p.1 = p.2 := fun l hl p hp => hi p (List.mem_flatMap.mpr ⟨l, hl, hp⟩)
  replace hc : ∀ c ∈ cellsOf ls n, cellValid env c := hc
  induction ls generalizing n with
  | nil => simp
  | cons l ls ih =>
    simp only [cellsOf, List.forall_mem_append] at hc
    exact List.forall_mem_cons.mpr ⟨Line.build_holds hc.1 (hi l (by simp)), ih (fun l hl => hi l (by simp [hl])) hc.2⟩

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.lines_hold
