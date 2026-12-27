/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Sweep
import Graphiti.Projects.AtomicActions.Ecp5.Cells

/-!
# Nodes

A node is one bit of a cycle: a wire of the proved netlist, a wire of the mapped one, or a bit that has no wire, such as a carry.
`mean` says which bit, and `code` how a gate computes it from other nodes.  The number of a node is its place in the list of all nodes.

Each cell gives a block of nodes.  It is told where the nodes of its inputs are, and the names of the nodes (`id`) are used to check this.
-/

namespace Graphiti.AtomicActions.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json

/-- All bits of a cycle that have a name: the wires of the two netlists, and what the proof needs to know about memories. -/
structure World where
  (gold mapped : Nat → Bool)
  mem : (cell what port row bit : Nat) → Bool

/-- The name of a bit of a memory. -/
def memId (i f p r b : Nat) : Nat := (3).add ((4).mul (b.add ((256).mul (r.add ((256).mul (p.add ((16).mul (f.add ((8).mul i)))))))))

/-- The bit with this name. -/
def World.named (W : World) (id : Nat) : Bool :=
  match id % 4 with
  | 1 => W.gold (id / 4)
  | 2 => W.mapped (id / 4)
  | 3 => W.mem (id / 4 / 256 / 256 / 16 / 8) (id / 4 / 256 / 256 / 16 % 8) (id / 4 / 256 / 256 % 16) (id / 4 / 256 % 256) (id / 4 % 256)
  | _ => id / 4 = 2

theorem named_memId {W : World} {i f p r b : Nat} (hf : f < 8) (hp : p < 16) (hr : r < 256) (hb : b < 256) :
    W.named (memId i f p r b) = W.mem i f p r b := by
  have e : memId i f p r b = 3 + 4 * (b + 256 * (r + 256 * (p + 16 * (f + 8 * i)))) := rfl
  rw [World.named, e, show (3 + 4 * (b + 256 * (r + 256 * (p + 16 * (f + 8 * i))))) % 4 = 3 by omega]
  have h₁ : (3 + 4 * (b + 256 * (r + 256 * (p + 16 * (f + 8 * i))))) / 4 = b + 256 * (r + 256 * (p + 16 * (f + 8 * i))) := by omega
  have h₂ : (b + 256 * (r + 256 * (p + 16 * (f + 8 * i)))) / 256 = r + 256 * (p + 16 * (f + 8 * i)) := by omega
  have h₃ : (r + 256 * (p + 16 * (f + 8 * i))) / 256 = p + 16 * (f + 8 * i) := by omega
  have h₄ : (p + 16 * (f + 8 * i)) / 16 = f + 8 * i := by omega
  simp only [h₁, h₂, h₃, h₄]
  congr <;> omega

inductive Side where
  | gold
  | mapped

def World.side (W : World) : Side → Nat → Bool
  | .gold => W.gold
  | .mapped => W.mapped

/-- The value of a wire in a cycle. -/
def bit (σ : Nat → Bool) : Bit → Bool
  | .zero => false
  | .one => true
  | .net n => σ n
  | .x => σ 0
  | .z => σ 1

theorem evalBit_eq_bit {env : NetEnv} {t : Nat} : ∀ {b : Bit}, evalBit env t b = bit (env t) b
  | .zero | .one | .net _ | .x | .z => rfl

/-- The name of a wire.  An unknown value has none. -/
def ident (s : Side) : Bit → Nat
  | .zero => 4
  | .one => 8
  | .net n => (n.mul 4).add (match s with | .gold => 1 | .mapped => 2)
  | _ => 0

theorem ident_net {s : Side} {n : Nat} : ident s (.net n) ≠ 0 := by cases s <;> simp [ident]

theorem named_ident {W : World} {s : Side} {b : Bit} (h : ident s b ≠ 0) : W.named (ident s b) = bit (W.side s) b := by
  cases b with
  | net n =>
    cases s <;> simp [ident, bit, World.named, World.side, show (n * 4 + 1) % 4 = 1 by omega, show (n * 4 + 1) / 4 = n by omega,
      show (n * 4 + 2) % 4 = 2 by omega, show (n * 4 + 2) / 4 = n by omega]
  | x | z => simp [ident] at h
  | zero | one => simp [ident, bit, World.named]

/-- `kind` is 0, or 2 or 3 for a register that starts with 0 or 1.  The next node is then what the register has in the next cycle. -/
structure Node where
  (id code kind : Nat)
  /-- The bit, for a node without a name. -/
  aux : World → Bool

/-- The bit of a node. -/
def Node.mean (nd : Node) (W : World) : Bool :=
  match nd.id with
  | 0 => nd.aux W
  | _ + 1 => W.named nd.id

theorem Node.mean_named {nd : Node} {W : World} (h : nd.id ≠ 0) : nd.mean W = W.named nd.id := by
  unfold Node.mean
  split <;> simp_all

/-- The number of a gate. -/
def code (f a b c d : Nat) : Nat :=
  f.add ((65536).mul (a.add ((1048576).mul (b.add ((1048576).mul (c.add ((1048576).mul (d.add 1048576))))))))

theorem gate_code {v : Val} {f a b c d : Nat} (hf : f < 65536) (ha : a < 1048576) (hb : b < 1048576) (hc : c < 1048576) (hd : d < 1048576) :
    gate v (code f a b c d) = lut f (v a) (v b) (v c) (v d) := by
  have e : code f a b c d = f + 65536 * (a + 1048576 * (b + 1048576 * (c + 1048576 * (d + 1048576)))) := rfl
  have i : ∀ x j, input x j = x / 2 ^ (16 + 20 * j) % 1048576 := fun x j => by rw [← Nat.shiftRight_eq_div_pow]; rfl
  have h : (code f a b c d) % 65536 = f ∧ input (code f a b c d) 0 = a ∧ input (code f a b c d) 1 = b ∧ input (code f a b c d) 2 = c ∧
      input (code f a b c d) 3 = d := by
    simp only [i, e, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow]
    omega
  simp only [gate, lut, h]

/-- The gate of a node is right. -/
def Node.Ok (v : Val) (W : World) (nd : Node) : Prop := nd.code ≠ 0 → nd.mean W = gate v nd.code

/-- The same for a node that is not a register. -/
structure Node.Good (v : Val) (W : World) (nd : Node) : Prop where
  ok : nd.Ok v W
  kind : nd.kind = 0

/-- The nodes `l` are at place `pos`. -/
structure Block (v : Val) (W : World) (pos : Nat) (l : List Node) : Prop where
  at_ : ∀ k (h : k < l.length), v (pos + k) = l[k].mean W
  small : pos + l.length ≤ 1048576

theorem Block.append {v : Val} {W : World} {pos : Nat} {l l' : List Node} (h : Block v W pos (l ++ l')) :
    Block v W pos l ∧ Block v W (pos + l.length) l' := by
  obtain ⟨h, small⟩ := h
  rw [List.length_append] at small
  refine ⟨⟨fun k hk => ?_, by omega⟩, ⟨fun k hk => ?_, by omega⟩⟩
  · rw [h k (by simp; omega), List.getElem_append_left hk]
  · rw [Nat.add_assoc, h (l.length + k) (by simp; omega), List.getElem_append_right (by omega)]
    simp

theorem Block.cons {v : Val} {W : World} {pos : Nat} {a : Node} {l : List Node} (h : Block v W pos (a :: l)) :
    v pos = a.mean W ∧ pos < 1048576 ∧ Block v W (pos + 1) l := by
  have small := h.small
  rw [List.length_cons] at small
  exact ⟨h.at_ 0 (by simp), by omega, (h.append (l := [a])).2⟩

/-- A wire and its node. -/
abbrev Pin := Bit × Nat

def Pin.Ok (v : Val) (σ : Nat → Bool) (p : Pin) : Prop := v p.2 = bit σ p.1 ∧ p.2 < 1048576

/-- A bit and its node. -/
structure Item where
  pos : Nat
  mean : World → Bool

def Item.Ok (v : Val) (W : World) (i : Item) : Prop := v i.pos = i.mean W ∧ i.pos < 1048576

/-! ## Gates -/

/-- The wire `y` is a gate. -/
def out (s : Side) (y : Bit) (c : Nat) : Node :=
  match y with
  | .net _ => ⟨ident s y, c, 0, fun _ => false⟩
  | _ => ⟨0, 0, 0, fun _ => false⟩

/-- A bit without a wire. -/
def inner (m : World → Bool) (c : Nat) : Node := ⟨0, c, 0, m⟩

theorem out_good {v : Val} {W : World} {s : Side} {y : Bit} {c : Nat} (h : bit (W.side s) y = gate v c) : (out s y c).Good v W := by
  unfold out
  split
  · have name := by simpa using ident_net (s := s) (n := ‹Nat›)
    exact ⟨fun _ => (Node.mean_named name).trans ((named_ident name).trans h), rfl⟩
  · exact ⟨by simp [Node.Ok], rfl⟩

theorem inner_good {v : Val} {W : World} {m : World → Bool} {c : Nat} (h : m W = gate v c) : (inner m c).Good v W :=
  ⟨fun _ => h, rfl⟩

abbrev AND := 0x8888
abbrev OR := 0xEEEE
abbrev XOR := 0x6666
abbrev XNOR := 0x9999
abbrev NOT := 0x5555
abbrev BUF := 0xAAAA
/-- `c` chooses `b` or `a`. -/
abbrev MUX := 0xCACA
/-- The sum and the carry of three bits. -/
abbrev SUM := 0x9696
abbrev MAJ := 0xE8E8

theorem luts : ∀ a b c d, lut AND a b c d = (a && b) ∧ lut OR a b c d = (a || b) ∧ lut XOR a b c d = (a ^^ b) ∧ lut XNOR a b c d = (a == b) ∧
    lut NOT a b c d = !a ∧ lut BUF a b c d = a ∧ lut MUX a b c d = (if c then b else a) ∧ lut SUM a b c d = (a ^^ b ^^ c) ∧
    lut MAJ a b c d = (if a ^^ b then c else a) := by decide

/-! ## Trees -/

/-- One level of a tree: gates for two neighbors each. -/
def level (f : Nat) (op : Bool → Bool → Bool) : (pos : Nat) → List Item → List Node × List Item
  | p, a :: b :: l =>
    let m := fun W => op (a.mean W) (b.mean W)
    (fun r => (inner m (code f a.pos b.pos 0 0) :: r.1, ⟨p, m⟩ :: r.2)) (level f op p.succ l)
  | _, l => ([], l)

/-- The gates of a balanced tree, and its root. -/
def tree (f : Nat) (op : Bool → Bool → Bool) : (fuel pos : Nat) → List Item → List Node × List Item
  | n + 1, p, l@(_ :: _ :: _) => (fun r => (fun r' => (r.1 ++ r'.1, r'.2)) (tree f op n (p.add r.1.length) r.2)) (level f op p l)
  | _, _, l => ([], l)

section

variable {v : Val} {W : World} {f : Nat} {op : Bool → Bool → Bool} (hf : f < 65536) (h0 : v 0 = false)
  (hop : ∀ a b, lut f a b false false = op a b) {e : Bool} (he : ∀ a, op a e = a) (assoc : ∀ a b c, op (op a b) c = op a (op b c))

include hf h0 hop assoc in
theorem level_good {pos : Nat} {l : List Item} (hl : ∀ i ∈ l, i.Ok v W) (h : Block v W pos (level f op pos l).1) :
    (∀ nd ∈ (level f op pos l).1, nd.Good v W) ∧ (∀ i ∈ (level f op pos l).2, i.Ok v W) ∧
      ((level f op pos l).2.map (·.mean W)).foldr op e = (l.map (·.mean W)).foldr op e ∧
      ((level f op pos l).2.length = (l.length + 1) / 2) := by
  fun_induction level f op pos l with
  | case1 p a b l m ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    obtain ⟨ha, hb, hl⟩ := hl
    obtain ⟨here, lt, rest⟩ := h.cons
    obtain ⟨g, ok, val, len⟩ := ih hl rest
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      refine ⟨inner_good ?_, g⟩
      rw [gate_code hf ha.2 hb.2 (by decide) (by decide), h0, hop, ha.1, hb.1]
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨here, lt⟩, ok⟩
    · simp [val, m, assoc]
    · simp [len]; omega
  | case2 p l hne =>
    refine ⟨by simp, hl, rfl, ?_⟩
    rcases l with _ | ⟨_, _ | _⟩ <;> simp_all

include hf h0 hop assoc in
theorem tree_good {n pos : Nat} {l : List Item} (hl : ∀ i ∈ l, i.Ok v W) (hn : l.length ≤ n + 1) (h : Block v W pos (tree f op n pos l).1) :
    (∀ nd ∈ (tree f op n pos l).1, nd.Good v W) ∧ (∀ i ∈ (tree f op n pos l).2, i.Ok v W) ∧
      ((tree f op n pos l).2.map (·.mean W)).foldr op e = (l.map (·.mean W)).foldr op e ∧ (tree f op n pos l).2.length ≤ 1 := by
  induction n generalizing pos l with
  | zero => exact ⟨by simp [tree], hl, rfl, by simpa [tree] using hn⟩
  | succ n ih =>
    match l, hl, hn, h with
    | [], hl, _, _ => exact ⟨by simp [tree], hl, rfl, by simp [tree]⟩
    | [a], hl, _, _ => exact ⟨by simp [tree], hl, rfl, by simp [tree]⟩
    | a :: b :: l, hl, hn, h =>
      simp only [tree] at h ⊢
      obtain ⟨h₁, h₂⟩ := h.append
      obtain ⟨g, ok, val, len⟩ := level_good hf h0 hop (e := e) assoc hl h₁
      obtain ⟨g', ok', val', len'⟩ := ih ok (by rw [len]; simp at hn ⊢; omega) h₂
      exact ⟨by simpa [or_imp, forall_and] using ⟨g, g'⟩, ok', val'.trans val, len'⟩

end

/-! ## Gates that are in neither netlist

A proof can use more nodes than the two netlists have.  Each is a gate over earlier nodes. -/

/-- A gate with the table `n`.  `val` has the values of the earlier nodes. -/
def extras (val : World → Nat → Bool) : List Ins → (pos : Nat) → List Node
  | [], _ => []
  | i :: l, pos => (fun m => inner m (bif (i.n.blt 65536).and ((i.a.blt pos).and ((i.b.blt pos).and ((i.c.blt pos).and (i.d.blt pos)))) then
      code i.n i.a i.b i.c i.d else 0) :: extras (fun W k => bif k.beq pos then m W else val W k) l pos.succ)
    fun W => lut i.n (val W i.a) (val W i.b) (val W i.c) (val W i.d)

theorem extras_good {v : Val} {W : World} {l : List Ins} {val : World → Nat → Bool} {pos : Nat} (block : Block v W pos (extras val l pos))
    (h : ∀ k < pos, v k = val W k) : ∀ nd ∈ extras val l pos, nd.Good v W := by
  induction l generalizing val pos with
  | nil => simp [extras]
  | cons i l ih =>
    simp only [extras, List.mem_cons, forall_eq_or_imp] at block ⊢
    obtain ⟨here, lt, rest⟩ := block.cons
    refine ⟨⟨fun ne => ?_, rfl⟩, ih rest fun k hk => ?_⟩
    · simp only [inner, cond_eq_ite] at ne ⊢
      split at ne
      · next ok =>
        simp only [Bool.and_eq_true, Nat.blt_eq] at ok
        rw [if_pos (by simpa using ok), gate_code (by omega) (by omega) (by omega) (by omega) (by omega)]
        simp [Node.mean, h _ ok.2.1, h _ ok.2.2.1, h _ ok.2.2.2.1, h _ ok.2.2.2.2]
      · simp at ne
    · by_cases e : k = pos
      · subst e
        simpa [Node.mean, inner] using here
      · have ne : k.beq pos = false := Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using e)
        rw [ne, cond_false, h k (by omega)]

end Graphiti.AtomicActions.Ecp5
