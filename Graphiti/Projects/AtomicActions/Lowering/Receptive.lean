/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.JsonSemantics

/-!
# A netlist that runs whatever its inputs are

The meaning of a netlist is a set of equations.  Contradictory equations, such
as a wire equal to its own negation, have no solution, and then every statement
about "all valid executions" holds.  `Receptive` rules this out: every choice of
input signals has an execution.

`YosysModule.wellFormed` is a check that computes, and implies it
(`receptive_of_wellFormed`).  It asks for:

- distinct nets driven once each, by an input port, a register or a gate;
- gates listed in dependency order: a gate reads only what comes before it
  (inputs and registers count as before every gate);
- initial values on register outputs only.

Memory cells are not supported.
-/

namespace Graphiti.AtomicActions.Lowering

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

/-- Every choice of input signals has an execution. -/
def Receptive (m : YosysModule) : Prop :=
  ∀ drive : String → (w : Nat) → BVSignal w, ∃ env, m.valid env ∧
    ∀ p ∈ m.inputPorts, ∀ t,
      evalBitsW env t p.bits.length p.bits = drive p.name p.bits.length t

/-! ## Values of all nets at one cycle -/

abbrev Nets := Nat → Bool

abbrev Nets.bit (σ : Nets) (b : Bit) : Bool := evalBit (fun _ => σ) 0 b

abbrev Nets.eval (σ : Nets) (w : Nat) (bits : List Bit) : BitVec w :=
  evalBitsW (fun _ => σ) 0 w bits

abbrev Nets.write (σ : Nets) {w : Nat} (bits : List Bit) (v : BitVec w) : Nets :=
  NetEnv.writeBits (fun _ => σ) bits (fun _ => v) 0

theorem evalBitsW_eq_eval {env : NetEnv} {t w bits} :
    evalBitsW env t w bits = Nets.eval (env t) w bits := by
  have h : evalBitsNat env t bits = evalBitsNat (fun _ => env t) 0 bits := by
    induction bits with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [ih] <;> rfl
  simp [Nets.eval, evalBitsW, h]

theorem eval_congr {σ σ' : Nets} {w bits} (h : ∀ b ∈ bits, σ.bit b = σ'.bit b) :
    σ.eval w bits = σ'.eval w bits := by
  have h : evalBitsNat (fun _ => σ) 0 bits = evalBitsNat (fun _ => σ') 0 bits := by
    induction bits with
    | nil => rfl
    | cons b bs ih => simp only [evalBitsNat]; grind
  simp [Nets.eval, evalBitsW, h]

theorem bit_write {σ : Nets} {w bits b} {v : BitVec w} (h : bitsDisjoint bits [b] = true) :
    (σ.write bits v).bit b = σ.bit b := by
  cases b <;> simp only [bitsDisjoint, List.all_cons, List.all_nil, Bool.and_true,
    Option.isNone_iff_eq_none] at h <;> simp [Nets.bit, Nets.write, NetEnv.writeBits, h]

theorem bitsDisjoint_iff {o r : List Bit} :
    bitsDisjoint o r = true ↔ ∀ b ∈ r, bitsDisjoint o [b] = true := by
  simp [bitsDisjoint]

/-! ## What drives a group of nets -/

/-- The nets `out` get the value `val`, computed from the nets `reads`. -/
structure Driver where
  w : Nat
  out : List Bit
  reads : List Bit
  val : Nets → BitVec w

/-- `val` looks at `reads` only. -/
def Driver.Local (d : Driver) : Prop :=
  ∀ σ σ' : Nets, (∀ b ∈ d.reads, σ.bit b = σ'.bit b) → d.val σ = d.val σ'

/-- The output of a gate, from the values of the same cycle. -/
def gate? : CellSpec → Option Driver
  | .unary op aS wA wY a y => some ⟨wY, y, a, fun σ => evalUnaryOp op aS wY (σ.eval wA a)⟩
  | .binary op aS bS wA wB wY a b y =>
    some ⟨wY, y, a ++ b, fun σ => evalBinaryOp op aS bS wY (σ.eval wA a) (σ.eval wB b)⟩
  | .mux w a b s y =>
    some ⟨w, y, a ++ b ++ s, fun σ => evalMux (σ.eval w a) (σ.eval w b) (σ.eval 1 s)⟩
  | .pmux w sw a b s y =>
    some ⟨w, y, a ++ b ++ s, fun σ => evalPmux (σ.eval w a) (σ.eval (sw * w) b) (σ.eval sw s)⟩
  | .lut w mask a y => some ⟨1, y, a, fun σ => evalLut mask (σ.eval w a)⟩
  | _ => none

/-- The output of a register, from the values of the cycle before. -/
def reg? : CellSpec → Option Driver
  | .ff w d q => some ⟨w, q, d, fun σ => σ.eval w d⟩
  | .dff w _ _ d q => some ⟨w, q, d, fun σ => σ.eval w d⟩
  | .dffe w _ enPol _ d en q =>
    some ⟨w, q, [], fun σ => (dffeSpec w enPol).next (σ.eval w q) (σ.eval w d, σ.eval 1 en)⟩
  | .sdff w _ srstPol v _ d srst q =>
    some ⟨w, q, [], fun σ => (sdffSpec w (BitVec.ofNat w v) srstPol).next (σ.eval w q)
      (σ.eval w d, σ.eval 1 srst)⟩
  | .sdffe w _ srstPol enPol v _ d en srst q =>
    some ⟨w, q, [], fun σ => (sdffeSpec w (BitVec.ofNat w v) srstPol enPol).next (σ.eval w q)
      (σ.eval w d, σ.eval 1 en, σ.eval 1 srst)⟩
  | .sdffce w _ srstPol enPol v _ d en srst q =>
    some ⟨w, q, [], fun σ => (sdffceSpec w (BitVec.ofNat w v) srstPol enPol).next (σ.eval w q)
      (σ.eval w d, σ.eval 1 en, σ.eval 1 srst)⟩
  | _ => none

theorem gate_local {c d} (h : gate? c = some d) : d.Local := by
  intro σ σ' hσ
  have key : ∀ w bits, (∀ b ∈ bits, b ∈ d.reads) → σ.eval w bits = σ'.eval w bits :=
    fun w bits hb => eval_congr fun b h => hσ b (hb b h)
  cases c <;> simp only [gate?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp (disch := intros; simp_all) only [key]

theorem gate_valid {env : NetEnv} {c d} (h : gate? c.spec = some d)
    (hv : ∀ t, Nets.eval (env t) d.w d.out = d.val (env t)) : cellValid env c := by
  obtain ⟨n, c⟩ := c
  cases c <;> simp only [gate?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simpa only [cellValid, evalBitsW_eq_eval] using hv

theorem reg_valid {env : NetEnv} {c d} (h : reg? c.spec = some d)
    (hv : ∀ t, Nets.eval (env (t + 1)) d.w d.out = d.val (env t)) : cellValid env c := by
  obtain ⟨n, c⟩ := c
  cases c <;> simp only [reg?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simpa only [cellValid, evalBitsW_eq_eval] using hv

/-! ## Driving nets one group after the other -/

def drive (σ : Nets) (ds : List Driver) : Nets :=
  ds.foldl (fun σ d => σ.write d.out (d.val σ)) σ

/-- `d` may come before `e`: `e` overwrites nothing `d` drives or reads. -/
def Driver.before (d e : Driver) : Bool := bitsDisjoint e.out (d.out ++ d.reads)

def Driver.ok (d : Driver) : Bool := bitsDistinctNets d.w d.out && bitsDisjoint d.out d.reads

theorem bit_drive {ds : List Driver} {σ : Nets} {b}
    (h : ∀ d ∈ ds, bitsDisjoint d.out [b] = true) : (drive σ ds).bit b = σ.bit b := by
  induction ds generalizing σ with
  | nil => rfl
  | cons d ds ih =>
    simp only [drive, List.foldl_cons] at ih ⊢
    rw [ih (by grind), bit_write (by grind)]

theorem eval_drive {ds : List Driver} {σ : Nets} (hord : ds.Pairwise (·.before ·))
    (hok : ∀ d ∈ ds, d.ok) (hloc : ∀ d ∈ ds, d.Local) :
    ∀ d ∈ ds, (drive σ ds).eval d.w d.out = d.val (drive σ ds) := by
  induction ds generalizing σ with
  | nil => simp
  | cons d ds ih =>
    rw [List.pairwise_cons] at hord
    have hd := hok d (by simp)
    simp only [Driver.ok, Bool.and_eq_true] at hd
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · have hkeep : ∀ b ∈ e.out ++ e.reads,
          (drive σ (e :: ds)).bit b = (σ.write e.out (e.val σ)).bit b := fun b hb =>
        bit_drive (σ := σ.write e.out (e.val σ)) fun d' hd' =>
          bitsDisjoint_iff.mp (hord.1 d' hd') b hb
      rw [eval_congr fun b hb => hkeep b (by simp [hb]), Nets.eval, Nets.write,
        evalBitsW_eq_eval]
      refine (evalBitsW_writeBits_self (fun _ => σ) e.out (fun _ => e.val σ) 0 hd.1).trans ?_
      refine hloc e (by simp) _ _ fun b hb => ?_
      rw [hkeep b (by simp [hb]), bit_write (bitsDisjoint_iff.mp hd.2 b hb)]
    · exact ih hord.2 (by grind) (by grind) e he

/-! ## The check -/

def inputDriver (v : (w : Nat) → BitVec w) (p : Port) : Driver :=
  ⟨p.bits.length, p.bits, [], fun _ => v _⟩

def _root_.Graphiti.RTLIL.Json.YosysModule.gates (m : YosysModule) : List Driver :=
  m.cells.filterMap (gate? ·.spec)

def _root_.Graphiti.RTLIL.Json.YosysModule.regs (m : YosysModule) : List Driver :=
  m.cells.filterMap (reg? ·.spec)

/-- Pairwise, as a check that computes. -/
def pairwiseB {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (r a) && pairwiseB r l

theorem pairwiseB_iff {α : Type} {r : α → α → Bool} {l : List α} :
    pairwiseB r l = true ↔ l.Pairwise (r · ·) := by
  induction l <;> simp_all [pairwiseB]

def _root_.Graphiti.RTLIL.Json.YosysModule.wellFormed (m : YosysModule) : Bool :=
  let ins := m.inputPorts.map (inputDriver fun _ => 0)
  let now := ins ++ m.gates
  m.cells.all (fun c => (gate? c.spec).isSome || (reg? c.spec).isSome) &&
  now.all Driver.ok && pairwiseB Driver.before now &&
  m.regs.all (fun r => bitsDistinctNets r.w r.out && now.all fun d => bitsDisjoint d.out r.out) &&
  pairwiseB (fun r r' => bitsDisjoint r'.out r.out) m.regs &&
  m.inits.all (fun p => now.all fun d => bitsDisjoint d.out [.net p.1]) &&
  pairwiseB (fun p q => p.1 != q.1) m.inits

section

variable (m : YosysModule) (inp : String → (w : Nat) → BVSignal w)

def initNets : Nets := fun n => (m.inits.find? (·.1 == n)).elim false (·.2)

def nowAt (t : Nat) : List Driver :=
  m.inputPorts.map (fun p => inputDriver (fun w => inp p.name w t) p) ++ m.gates

/-- Registers with their next value fixed. -/
def load (σ : Nets) : List Driver := m.regs.map fun r => ⟨r.w, r.out, [], fun _ => r.val σ⟩

def exec : NetEnv
  | 0 => drive (initNets m) (nowAt m inp 0)
  | t + 1 => drive (drive (fun _ => false) (load m (exec t))) (nowAt m inp (t + 1))

end

theorem initNets_eq {m : YosysModule} (h : m.inits.Pairwise (fun p q => p.1 != q.1)) :
    ∀ p ∈ m.inits, initNets m p.1 = p.2 := by
  unfold initNets
  generalize m.inits = l at h
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · rw [List.find?_cons_of_neg (by simpa using h.1 p hp)]
      exact ih h.2 p hp

theorem receptive_of_wellFormed {m : YosysModule} (h : m.wellFormed = true) : Receptive m := by
  intro inp
  simp only [YosysModule.wellFormed, Bool.and_eq_true, List.all_eq_true, pairwiseB_iff,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hsup, hok⟩, hord⟩, hreg⟩, hregs⟩, hinit⟩, hinits⟩ := h
  have same : ∀ t, ∀ d ∈ nowAt m inp t, ∃ d' ∈ m.inputPorts.map (inputDriver fun _ => 0) ++ m.gates,
      d.out = d'.out := by
    intro t d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩
    · exact ⟨d, List.mem_append_right _ hd, rfl⟩
  have okAt : ∀ t, ∀ d ∈ nowAt m inp t, d.ok := by
    intro t d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      exact hok (inputDriver (fun _ => 0) p) (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
    · exact hok d (List.mem_append_right _ hd)
  have ordAt : ∀ t, (nowAt m inp t).Pairwise (·.before ·) := by
    intro t
    simp only [nowAt, List.pairwise_append, List.pairwise_map, List.mem_map] at hord ⊢
    refine ⟨hord.1, hord.2.1, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ d hd
    exact hord.2.2 _ ⟨p, hp, rfl⟩ d hd
  have locAt : ∀ t, ∀ d ∈ nowAt m inp t, d.Local := by
    intro t d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      exact fun _ _ _ => rfl
    · obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp hd
      exact gate_local hc
  have now : ∀ t, ∀ d ∈ nowAt m inp t,
      Nets.eval (exec m inp t) d.w d.out = d.val (exec m inp t) := by
    intro t
    cases t <;> exact eval_drive (ordAt _) (okAt _) (locAt _)
  refine ⟨exec m inp, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    rw [← initNets_eq hinits p hp]
    refine bit_drive (b := .net p.1) fun d hd => ?_
    obtain ⟨d', hd', e⟩ := same 0 d hd
    exact e ▸ hinit p hp d' hd'
  · intro c hc
    rcases hsup c hc with h | h
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
      exact gate_valid hd fun t => now t d
        (List.mem_append_right _ (List.mem_filterMap.mpr ⟨c, hc, hd⟩))
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
      have hr' : r ∈ m.regs := List.mem_filterMap.mpr ⟨c, hc, hr⟩
      refine reg_valid hr fun t => ?_
      have keep : Nets.eval (exec m inp (t + 1)) r.w r.out =
          (drive (fun _ => false) (load m (exec m inp t))).eval r.w r.out := by
        refine eval_congr fun b hb => bit_drive fun d hd => ?_
        obtain ⟨d', hd', e⟩ := same _ d hd
        exact e ▸ bitsDisjoint_iff.mp ((hreg r hr').2 d' hd') b hb
      rw [keep]
      refine eval_drive (ds := load m (exec m inp t)) ?_ ?_ ?_ _ (List.mem_map.mpr ⟨r, hr', rfl⟩)
      · simpa [load, List.pairwise_map, Driver.before] using hregs
      · simp only [load, List.mem_map]
        rintro _ ⟨r, hr, rfl⟩
        simp [Driver.ok, hreg r hr, bitsDisjoint]
      · simp only [load, List.mem_map]
        rintro _ ⟨r, hr, rfl⟩
        exact fun _ _ _ => rfl
  · intro p hp t
    rw [evalBitsW_eq_eval]
    exact now t _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.receptive_of_wellFormed
