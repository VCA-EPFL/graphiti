/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.JsonSemantics
import Batteries.Data.BitVec.Lemmas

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

Memories (`.mem`) may have any number of write ports, and read ports without a
clock, which show the memory in the same cycle.  Reads count as gates, writes as
registers.  Initial bits have to be listed by increasing address and position.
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

/-- The nets a driver uses, without the values. -/
structure Shape where
  w : Nat
  out : List Bit
  reads : List Bit

def Driver.shape (d : Driver) : Shape := ⟨d.w, d.out, d.reads⟩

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

/-- The contents of every memory cell. -/
abbrev Mems := CellSpec → (w : Nat) → MemArray w

/-- What a cell drives within a cycle: a gate, or the read ports of a memory. -/
def now (M : Mems) (c : CellSpec) : List Driver :=
  match c with
  | .mem w _ _ abits _ _ rps => rps.map fun rp =>
      ⟨w, rp.dataBits, rp.addrBits, fun σ => M c w (σ.eval abits rp.addrBits).toNat⟩
  | _ => (gate? c).toList

/-- The contents of the memories after a cycle. -/
def writes (σ : Nets) (M : Mems) : Mems := fun c w =>
  match c with
  | .mem width size offset abits _ wps _ =>
    if h : width = w then h ▸ applyMemWrites offset size width abits (fun _ => σ) 0 wps (M c width)
    else M c w
  | _ => M c w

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

theorem now_local {M c d} (h : d ∈ now M c) : d.Local := by
  unfold now at h
  split at h
  · obtain ⟨rp, -, rfl⟩ := List.mem_map.mp h
    intro σ σ' hσ
    simp only [eval_congr hσ]
  · exact gate_local (Option.mem_toList.mp h)

theorem now_shape {M M' c} : (now M c).map Driver.shape = (now M' c).map Driver.shape := by
  unfold now
  split <;> simp [Driver.shape]

theorem applyMemWrites_env {env : NetEnv} {t offset size w abits wps} {m : MemArray w} :
    applyMemWrites offset size w abits env t wps m =
      applyMemWrites offset size w abits (fun _ => env t) 0 wps m := by
  have idx : ∀ l m, applyMemWritesIdx offset size w abits env t wps l m =
      applyMemWritesIdx offset size w abits (fun _ => env t) 0 wps l m := by
    intro l
    induction l with
    | nil => intro m; rfl
    | cons j l ih =>
      intro m
      simp only [applyMemWritesIdx, effectiveWrMask, evalBitsW_eq_eval, ih]
  unfold applyMemWrites
  split <;> simp only [idx, evalBitsW_eq_eval]

/-! ## Initial contents of a memory -/

/-- Bits in range, listed by increasing address and position. -/
def initOk (w : Nat) (l : List (Nat × Nat × Bool)) : Bool :=
  l.all (·.2.1 < w) && decide ((l.map fun b => b.1 * w + b.2.1).IsChain (· < ·))

def memInit (offset w : Nat) (l : List (Nat × Nat × Bool)) : MemArray w := fun a =>
  BitVec.ofFnLE fun k : Fin w =>
    (l.find? fun b => offset + b.1 == a && b.2.1 == k.1).elim false (·.2.2)

theorem memInit_eq {offset w l} (h : initOk w l = true) :
    ∀ b ∈ l, (memInit offset w l (offset + b.1)).getLsbD b.2.1 = b.2.2 := by
  simp only [initOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.isChain_iff_pairwise] at h
  have inj := List.inj_on_of_nodup_map (h.2.imp Nat.ne_of_lt)
  intro b hb
  have hw := h.1 b hb
  cases hf : l.find? (fun b' => offset + b'.1 == offset + b.1 && b'.2.1 == b.2.1) with
  | none => simpa using List.find?_eq_none.mp hf b hb
  | some b' =>
    have he := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.add_left_cancel_iff] at he
    obtain rfl := inj (List.mem_of_find?_eq_some hf) hb (by simp [he])
    simp [memInit, hw, hf]

/-! ## Driving nets one group after the other -/

def drive (σ : Nets) (ds : List Driver) : Nets :=
  ds.foldl (fun σ d => σ.write d.out (d.val σ)) σ

/-- `d` may come before `e`: `e` overwrites nothing `d` drives or reads. -/
def Shape.before (d e : Shape) : Bool := bitsDisjoint e.out (d.out ++ d.reads)

def Shape.ok (d : Shape) : Bool := bitsDistinctNets d.w d.out && bitsDisjoint d.out d.reads

theorem bit_drive {ds : List Driver} {σ : Nets} {b}
    (h : ∀ d ∈ ds, bitsDisjoint d.out [b] = true) : (drive σ ds).bit b = σ.bit b := by
  induction ds generalizing σ with
  | nil => rfl
  | cons d ds ih =>
    simp only [drive, List.foldl_cons] at ih ⊢
    rw [ih (by grind), bit_write (by grind)]

theorem eval_drive {ds : List Driver} {σ : Nets} (hord : ds.Pairwise (·.shape.before ·.shape))
    (hok : ∀ d ∈ ds, d.shape.ok) (hloc : ∀ d ∈ ds, d.Local) :
    ∀ d ∈ ds, (drive σ ds).eval d.w d.out = d.val (drive σ ds) := by
  induction ds generalizing σ with
  | nil => simp
  | cons d ds ih =>
    rw [List.pairwise_cons] at hord
    have hd := hok d (by simp)
    simp only [Shape.ok, Driver.shape, Bool.and_eq_true] at hd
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

def _root_.Graphiti.RTLIL.Json.YosysModule.regs (m : YosysModule) : List Driver :=
  m.cells.filterMap (reg? ·.spec)

/-- Pairwise, as a check that computes. -/
def pairwiseB {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (r a) && pairwiseB r l

theorem pairwiseB_iff {α : Type} {r : α → α → Bool} {l : List α} :
    pairwiseB r l = true ↔ l.Pairwise (r · ·) := by
  induction l <;> simp_all [pairwiseB]

section

variable (m : YosysModule) (inp : String → (w : Nat) → BVSignal w)

/-- Everything driven within cycle `t`: inputs, then gates in the order of the netlist. -/
def nowAt (M : Mems) (t : Nat) : List Driver :=
  m.inputPorts.map (fun p => inputDriver (fun w => inp p.name w t) p) ++
    m.cells.flatMap fun c => now M c.spec

/-- The kinds of cells that are supported. -/
def supported : CellSpec → Bool
  | .mem w _ _ _ ib _ rps => initOk w ib && rps.all (!·.clkEnable)
  | c => (gate? c).isSome || (reg? c).isSome

def _root_.Graphiti.RTLIL.Json.YosysModule.wellFormed : Bool :=
  let now := (nowAt m (fun _ _ _ => 0) (fun _ _ _ => 0) 0).map Driver.shape
  m.cells.all (supported ·.spec) && now.all Shape.ok && pairwiseB Shape.before now &&
  m.regs.all (fun r => bitsDistinctNets r.w r.out && now.all fun d => bitsDisjoint d.out r.out) &&
  pairwiseB (fun r r' => bitsDisjoint r'.out r.out) m.regs &&
  m.inits.all (fun p => now.all fun d => bitsDisjoint d.out [.net p.1]) &&
  pairwiseB (fun p q => p.1 != q.1) m.inits

def initNets : Nets := fun n => (m.inits.find? (·.1 == n)).elim false (·.2)

def initMems : Mems := fun c w =>
  match c with
  | .mem _ _ offset _ ib _ _ => memInit offset w ib
  | _ => fun _ => 0

/-- Registers with their next value fixed. -/
def load (σ : Nets) : List Driver := m.regs.map fun r => ⟨r.w, r.out, [], fun _ => r.val σ⟩

def exec : Nat → Nets × Mems
  | 0 => (drive (initNets m) (nowAt m inp initMems 0), initMems)
  | t + 1 =>
    let (σ, M) := exec t
    let M' := writes σ M
    (drive (drive (fun _ => false) (load m σ)) (nowAt m inp M' (t + 1)), M')

theorem nowAt_shape {m : YosysModule} {inp inp' M M' t t'} :
    (nowAt m inp M t).map Driver.shape = (nowAt m inp' M' t').map Driver.shape := by
  simp only [nowAt, List.map_append, List.map_map, List.map_flatMap, now_shape (M := M) (M' := M')]
  rfl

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

theorem nowAt_shape_mem {m : YosysModule} {inp M t} : ∀ d ∈ nowAt m inp M t,
    d.shape ∈ (nowAt m (fun _ _ _ => 0) (fun _ _ _ => 0) 0).map Driver.shape := fun d hd =>
  nowAt_shape (m := m) ▸ List.mem_map_of_mem hd

/-- In the run `exec`, everything that is driven within a cycle has its value. -/
theorem exec_holds {m : YosysModule} (h : m.wellFormed = true) (inp : String → (w : Nat) → BVSignal w) (t : Nat) :
    ∀ d ∈ nowAt m inp (exec m inp t).2 t, Nets.eval (exec m inp t).1 d.w d.out = d.val (exec m inp t).1 := by
  simp only [YosysModule.wellFormed, Bool.and_eq_true, List.all_eq_true, pairwiseB_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hok⟩, hord⟩, -⟩, -⟩, -⟩, -⟩ := h
  have loc : ∀ {M t}, ∀ d ∈ nowAt m inp M t, d.Local := by
    intro M t d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      exact fun _ _ _ => rfl
    · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hd
      exact now_local hc
  have ord : ∀ {M t}, (nowAt m inp M t).Pairwise (·.shape.before ·.shape) := fun {M t} =>
    List.pairwise_map.mp (nowAt_shape (m := m) (inp := inp) (M := M) (t := t) ▸ hord)
  cases t <;> exact eval_drive ord (fun d hd => hok _ (nowAt_shape_mem d hd)) loc

/-- The registers start with the values that the netlist says. -/
theorem exec_start {m : YosysModule} (h : m.wellFormed = true) (inp : String → (w : Nat) → BVSignal w) :
    ∀ r ∈ m.regs, ∀ b ∈ r.out, (exec m inp 0).1.bit b = (initNets m).bit b := by
  simp only [YosysModule.wellFormed, Bool.and_eq_true, List.all_eq_true, pairwiseB_iff] at h
  obtain ⟨⟨⟨⟨-, hreg⟩, -⟩, -⟩, -⟩ := h
  exact fun r hr b hb => bit_drive fun d hd => bitsDisjoint_iff.mp ((hreg r hr).2 _ (nowAt_shape_mem d hd)) b hb

/-- The run `exec` is an execution, with the inputs `inp`. -/
theorem exec_valid {m : YosysModule} (h : m.wellFormed = true) (inp : String → (w : Nat) → BVSignal w) :
    m.valid (fun t => (exec m inp t).1) ∧ ∀ p ∈ m.inputPorts, ∀ t,
      evalBitsW (fun t => (exec m inp t).1) t p.bits.length p.bits = inp p.name p.bits.length t := by
  have holds := exec_holds h inp
  simp only [YosysModule.wellFormed, Bool.and_eq_true, List.all_eq_true, pairwiseB_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hsup, -⟩, -⟩, hreg⟩, hregs⟩, hinit⟩, hinits⟩ := h
  let σ : NetEnv := fun t => (exec m inp t).1
  let M : Nat → Mems := fun t => (exec m inp t).2
  have cell : ∀ c ∈ m.cells, ∀ t, ∀ d ∈ now (M t) c.spec,
      Nets.eval (σ t) d.w d.out = d.val (σ t) := fun c hc t d hd =>
    holds t d (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    rw [← initNets_eq hinits p hp]
    exact bit_drive (b := .net p.1) fun d hd => hinit p hp _ (nowAt_shape_mem d hd)
  · intro c hc
    have hs := hsup c hc
    by_cases hr : (reg? c.spec).isSome
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hr
      have hr' : r ∈ m.regs := List.mem_filterMap.mpr ⟨c, hc, hr⟩
      refine reg_valid hr fun t => ?_
      have keep : Nets.eval (σ (t + 1)) r.w r.out =
          (drive (fun _ => false) (load m (σ t))).eval r.w r.out :=
        eval_congr fun b hb => bit_drive fun d hd =>
          bitsDisjoint_iff.mp ((hreg r hr').2 _ (nowAt_shape_mem d hd)) b hb
      rw [keep]
      refine eval_drive (ds := load m (σ t)) ?_ ?_ ?_ _ (List.mem_map.mpr ⟨r, hr', rfl⟩)
      · simpa [load, List.pairwise_map, Driver.shape, Shape.before] using hregs
      · simp only [load, List.mem_map]
        rintro _ ⟨r, hr, rfl⟩
        simp [Driver.shape, Shape.ok, hreg r hr, bitsDisjoint]
      · simp only [load, List.mem_map]
        rintro _ ⟨r, hr, rfl⟩
        exact fun _ _ _ => rfl
    · have cell := cell c hc
      obtain ⟨n, c⟩ := c
      cases c with
      | mem w size offset abits ib wps rps =>
        simp only [supported, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hs
        refine ⟨fun t => M t (.mem w size offset abits ib wps rps) w, memInit_eq hs.1,
          fun t => ?_, fun rp hrp => ?_⟩
        · rw [applyMemWrites_env]
          simp [M, exec, writes, σ]
        · simp only [memReadPortValid, hs.2 rp hrp, Bool.false_eq_true, ite_false, evalBitsW_eq_eval]
          exact fun t => cell t _ (List.mem_map.mpr ⟨rp, hrp, rfl⟩)
      | _ =>
        simp only [supported, hr, Bool.or_false] at hs
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
        exact gate_valid hd fun t => cell t d (by simp [now, hd])
  · intro p hp t
    rw [evalBitsW_eq_eval]
    exact holds t _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))

theorem receptive_of_wellFormed {m : YosysModule} (h : m.wellFormed = true) : Receptive m := fun inp =>
  ⟨_, exec_valid h inp⟩

/-! ## A netlist and what surrounds it -/

/-- The netlist runs in every environment: `e` is what surrounds it, `out e` are the inputs that it gives in a cycle,
and `next` looks at all nets of that cycle. -/
def Reactive (m : YosysModule) : Prop :=
  ∀ {E : Type} (e₀ : E) (out : E → String → (w : Nat) → BitVec w) (next : E → Nets → E),
    ∃ (env : NetEnv) (e : Nat → E), m.valid env ∧ e 0 = e₀ ∧ (∀ t, e (t + 1) = next (e t) (env t)) ∧
      ∀ p ∈ m.inputPorts, ∀ t, evalBitsW env t p.bits.length p.bits = out (e t) p.name p.bits.length

theorem reactive_of_wellFormed {m : YosysModule} (h : m.wellFormed = true) : Reactive m := by
  intro E e₀ out next
  let f (e : E) (n : String) (w _ : Nat) := out e n w
  let run : Nat → E × Nets × Mems := fun t => t.rec (e₀, drive (initNets m) (nowAt m (f e₀) initMems 0), initMems)
    fun t s => (next s.1 s.2.1, drive (drive (fun _ => false) (load m s.2.1))
      (nowAt m (f (next s.1 s.2.1)) (writes s.2.1 s.2.2) (t + 1)), writes s.2.1 s.2.2)
  let inp n w t := out (run t).1 n w
  have same : ∀ t, exec m inp t = (run t).2 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [exec, ih]
      rfl
  obtain ⟨hv, hi⟩ := exec_valid h inp
  exact ⟨_, fun t => (run t).1, hv, rfl, fun t => by rw [same], hi⟩

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.receptive_of_wellFormed
#print axioms Graphiti.AtomicActions.Lowering.reactive_of_wellFormed
