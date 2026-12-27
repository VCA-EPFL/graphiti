/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Words
import Graphiti.Projects.AtomicActions.Lowering.Receptive

/-!
# The nodes of an RTLIL netlist

`cellNodes` gives the block of nodes of a cell, and `cellNodes_good` says that they are right in every cycle.  A cell in a form that is
not supported gives no nodes: then the check of the mapped netlist fails, and nothing wrong is proved.

A memory gives a node for each bit of each group of 16 words, at the place that a read port looks at, and multiplexers that choose
the group, as the memories of the ECP5 have 16 words.  It also gives names to its addresses and data, for the check of these memories.
-/

namespace Graphiti.AtomicActions.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json Lowering

/-! ## Several blocks -/

/-- Blocks one after the other; each is told its place. -/
def blocks : (pos : Nat) → List (Nat → List Node) → List Node
  | _, [] => []
  | p, f :: l => (fun r => r ++ blocks (p.add r.length) l) (f p)

theorem blocks_all {v : Val} {W : World} {P : Node → Prop} {pos : Nat} {l : List (Nat → List Node)} (block : Block v W pos (blocks pos l))
    (h : ∀ f ∈ l, ∀ q, Block v W q (f q) → ∀ nd ∈ f q, P nd) : ∀ nd ∈ blocks pos l, P nd := by
  induction l generalizing pos with
  | nil => simp [blocks]
  | cons f l ih =>
    simp only [blocks, List.mem_append] at block ⊢
    obtain ⟨b₁, b₂⟩ := block.append
    rintro nd (h' | h')
    · exact h f (.head _) _ b₁ nd h'
    · exact ih b₂ (fun f hf => h f (.tail _ hf)) nd h'

/-! ## Memories -/

/-- What the names of a memory mean, when it has the contents `m`. -/
def memBit (σ : Nat → Bool) (m : Nat → Nat → Bool) : CellSpec → (what port row bit : Nat) → Bool
  | .mem _ _ _ _ _ [wp] rps, f, p, r, b =>
    let ra := (rps[p]?.elim [] MemRdPort.addrBits)
    match f with
    | 0 => m (16 * r + number σ ra % 16) b
    | 1 => bit σ (ra.getD b .zero)
    | 2 => bit σ (wp.addrBits.getD b .zero)
    | 3 => bit σ (wp.dataBits.getD b .zero)
    | _ => bit σ (wp.enBits.getD 0 .zero) && number σ wp.addrBits / 16 == r
  | _, _, _, _, _ => false

/-- A node with a name for a wire. -/
def copy (id p : Nat) : Node := ⟨id, code BUF p 0 0 0, 0, fun _ => false⟩

/-- One level of multiplexers with the select `c`. -/
def choose (s : Side) (c : Pin) : (pos : Nat) → List Item → List Node × List Item
  | p, a :: b :: l =>
    let m := fun W => if bit (W.side s) c.1 then b.mean W else a.mean W
    (fun r => (inner m (code MUX a.pos b.pos c.2 0) :: r.1, ⟨p, m⟩ :: r.2)) (choose s c p.succ l)
  | _, _ => ([], [])

/-- Choose one of the items `l` with the number `C`. -/
def select (s : Side) : (pos : Nat) → List Pin → List Item → List Node × List Item
  | p, c :: C, l => (fun r => (fun r' => (r.1 ++ r'.1, r'.2)) (select s (p.add r.1.length) C r.2)) (choose s c p l)
  | _, [], l => ([], l)

/-- The bit `b` of read port `p` of memory `i`, with `n` groups of 16 words. -/
def readBit (s : Side) (i p b n : Nat) (high : List Pin) (y : Bit) (pos : Nat) : List Node :=
  (fun r => ((List.range n).map fun k => (⟨memId i 0 p k b, 0, 0, fun _ => false⟩ : Node)) ++ r.1 ++
      [out s y (code BUF (root 0 r.2) 0 0 0)])
    (select s (pos.add n) high ((List.range n).map fun k => ⟨pos.add k, fun W => W.mem i 0 p k b⟩))

/-- Whether group `r` is written: `c` is the node of the write enable, `m` its value, `high` the number of the group. -/
def group (s : Side) (id : Nat) : (pos c : Nat) → (m : World → Bool) → List Pin → (r : Nat) → List Node
  | p, c, m, a :: l, r =>
    let m' := fun W => m W && (bit (W.side s) a.1 == (r % 2).beq 1)
    inner m' (code (bif (r % 2).beq 1 then AND else 0x2222) c a.2 0 0) :: group s id p.succ p m' l (r / 2)
  | _, c, _, [], _ => [copy id c]

theorem memId_ne {i f p r b : Nat} : memId i f p r b ≠ 0 := by
  have e : memId i f p r b = 3 + 4 * (b + 256 * (r + 256 * (p + 16 * (f + 8 * i)))) := rfl
  omega

section

variable {v : Val} {W : World} {s : Side} (h0 : v 0 = false)

include h0 in
theorem copy_good {id p : Nat} (hi : id ≠ 0) (h : v p = W.named id) (hp : p < 1048576) : (copy id p).Good v W := by
  refine ⟨fun _ => (Node.mean_named hi).trans ?_, rfl⟩
  simp [copy, gate_code (show BUF < 65536 by decide) hp (show 0 < 1048576 by decide) (show 0 < 1048576 by decide), h, luts]

include h0 in
theorem choose_good {c : Pin} (hc : c.Ok v (W.side s)) {pos : Nat} {l : List Item} (hl : ∀ i ∈ l, i.Ok v W)
    (block : Block v W pos (choose s c pos l).1) :
    (∀ nd ∈ (choose s c pos l).1, nd.Good v W) ∧ (∀ i ∈ (choose s c pos l).2, i.Ok v W) ∧ (choose s c pos l).2.length = l.length / 2 ∧
      ∀ k < l.length / 2, bitOf W (choose s c pos l).2 k = bitOf W l (2 * k + (bit (W.side s) c.1).toNat) := by
  fun_induction choose s c pos l with
  | case1 p a b l m ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl ⊢
    obtain ⟨ha, hb, hl⟩ := hl
    obtain ⟨here, lt, block⟩ := block.cons
    obtain ⟨g, ok, len, val⟩ := ih hl block
    refine ⟨⟨inner_good ?_, g⟩, ⟨⟨here, lt⟩, ok⟩, by simp [len]; omega, fun k hk => ?_⟩
    · rw [gate_code (by decide) ha.2 hb.2 hc.2 (by decide), ha.1, hb.1, hc.1]
      simp [luts, m]
    · rcases k with _ | k
      · cases e : bit (W.side s) c.1 <;> simp [bitOf, m, e]
      · have := val k (by simp at hk; omega)
        simp only [bitOf] at this ⊢
        rw [List.getElem?_cons_succ, this, show 2 * (k + 1) + (bit (W.side s) c.1).toNat = 2 * k + (bit (W.side s) c.1).toNat + 1 + 1 by omega,
          List.getElem?_cons_succ, List.getElem?_cons_succ]
  | case2 l p hne =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp
    · simp
    · exact absurd rfl (hne a b l)

include h0 in
theorem select_good {pos : Nat} {C : List Pin} (hC : ∀ c ∈ C, c.Ok v (W.side s)) {l : List Item} (hl : ∀ i ∈ l, i.Ok v W)
    (len : l.length = 2 ^ C.length) (block : Block v W pos (select s pos C l).1) :
    (∀ nd ∈ (select s pos C l).1, nd.Good v W) ∧ v (root 0 (select s pos C l).2) = bitOf W l (number (W.side s) (C.map Prod.fst)) ∧
      root 0 (select s pos C l).2 < 1048576 := by
  fun_induction select s pos C l with
  | case1 p c C l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hC
    obtain ⟨b₁, b₂⟩ := block.append
    have half : l.length / 2 = 2 ^ C.length := by rw [len, List.length_cons, Nat.pow_succ]; simp
    obtain ⟨g, ok, len', val⟩ := choose_good h0 hC.1 hl b₁
    obtain ⟨g', val', lt⟩ := ih hC.2 ok (len'.trans half) b₂
    refine ⟨by simpa [or_imp, forall_and] using ⟨g, g'⟩, ?_, lt⟩
    rw [val', val _ (by rw [half]; simpa using number_lt (σ := W.side s) (l := C.map Prod.fst)), List.map_cons, number, Nat.add_comm]
  | case2 p l =>
    match l, len with
    | [i], _ => exact ⟨by simp, by simpa [root, bitOf, number] using (hl i (by simp)).1, (hl i (by simp)).2⟩

include h0 in
theorem group_good {id pos c : Nat} (hi : id ≠ 0) {m : World → Bool} (hc : v c = m W) (lc : c < 1048576) {C : List Pin} (hC : ∀ c ∈ C, c.Ok v (W.side s))
    {r : Nat} (hr : r < 2 ^ C.length) (h : W.named id = (m W && number (W.side s) (C.map Prod.fst) == r))
    (block : Block v W pos (group s id pos c m C r)) : ∀ nd ∈ group s id pos c m C r, nd.Good v W := by
  fun_induction group s id pos c m C r with
  | case1 p c m a l r m' ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hC ⊢
    obtain ⟨here, lt, block⟩ := block.cons
    refine ⟨inner_good ?_, ih here lt hC.2 (by rw [List.length_cons, Nat.pow_succ] at hr; omega) ?_ block⟩
    · have : ∀ a b c d, lut 0x2222 a b c d = (a && !b) := by decide
      cases e : (r % 2).beq 1 <;> simp only [Bool.cond_true, Bool.cond_false] <;>
        rw [gate_code (by decide) lc hC.1.2 (by decide) (by decide), hc, hC.1.1] <;> simp [luts, this, m', e]
    · have := (bit (W.side s) a.1).toNat_le
      rw [h, List.map_cons, number]
      simp only [m', Bool.and_assoc]
      congr 1
      rw [Bool.eq_iff_iff]
      cases e : bit (W.side s) a.1 <;> cases e' : (r % 2).beq 1 <;> simp [Nat.beq_eq, Bool.eq_false_iff] at e' ⊢ <;> omega
  | case2 c m r p =>
    obtain rfl : r = 0 := by simpa using hr
    simp only [List.mem_singleton, forall_eq]
    exact copy_good h0 hi (by simpa [hc, number] using h.symm) lc

include h0 in
theorem readBit_good {i p b : Nat} (hp : p < 16) (hb : b < 256) {high : List Pin} (hn : 2 ^ high.length ≤ 256)
    (hC : ∀ c ∈ high, c.Ok v (W.side s)) {y : Bit}
    (h : bit (W.side s) y = W.mem i 0 p (number (W.side s) (high.map Prod.fst)) b) {pos : Nat}
    (block : Block v W pos (readBit s i p b (2 ^ high.length) high y pos)) : ∀ nd ∈ readBit s i p b (2 ^ high.length) high y pos, nd.Good v W := by
  have items : ∀ i' ∈ (List.range (2 ^ high.length)).map (fun k => (⟨pos.add k, fun W => W.mem i 0 p k b⟩ : Item)), i'.Ok v W := by
    simp only [List.mem_map, List.mem_range]
    rintro _ ⟨k, hk, rfl⟩
    have := block.at_ k (by simp [readBit]; omega)
    have small := block.small
    refine ⟨this.trans ?_, ?_⟩
    · simp only [readBit, List.append_assoc]
      rw [List.getElem_append_left (by simpa using hk), List.getElem_map, List.getElem_range, Node.mean_named memId_ne]
      exact named_memId (by decide) hp (by omega) hb
    · simp only [readBit, List.length_append, List.length_map, List.length_range] at small
      show pos + k < 1048576
      omega
  have b₁ := block.append.1.append.2
  rw [List.length_map, List.length_range] at b₁
  obtain ⟨g, val, lt⟩ := select_good h0 hC items (by simp) (pos := pos.add (2 ^ high.length)) b₁
  simp only [readBit, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
  rintro nd ((⟨k, hk, rfl⟩ | h') | rfl)
  · exact ⟨by simp [Node.Ok], rfl⟩
  · exact g nd h'
  · refine out_good ?_
    have lt' : number (W.side s) (high.map Prod.fst) < 2 ^ high.length := by simpa using number_lt (σ := W.side s) (l := high.map Prod.fst)
    rw [gate_code (by decide) lt (by decide) (by decide) (by decide)]
    simp only [luts]
    exact h.trans (by rw [val]; simp [bitOf, lt'])

end

/-! ## Registers -/

/-- What the nodes of registers say: their first value, and that their next value is the node after them. -/
def Regs (W : Nat → World) (l : List Node) : Prop := ∀ k nd, l[k]? = some nd → nd.kind ≠ 0 →
  nd.mean (W 0) = nd.kind.beq 3 ∧ ∃ nd', l[k + 1]? = some nd' ∧ ∀ t, nd.mean (W (t + 1)) = nd'.mean (W t)

theorem Regs.append {W : Nat → World} {l l' : List Node} (h : Regs W l) (h' : Regs W l') : Regs W (l ++ l') := by
  intro k nd hk hn
  by_cases hl : k < l.length
  · rw [List.getElem?_append_left hl] at hk
    obtain ⟨first, nd', h₁, h₂⟩ := h k nd hk hn
    exact ⟨first, nd', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h₁).1, h₁], h₂⟩
  · rw [List.getElem?_append_right (by omega)] at hk
    obtain ⟨first, nd', h₁, h₂⟩ := h' _ nd hk hn
    exact ⟨first, nd', by rw [List.getElem?_append_right (by omega), show k + 1 - l.length = k - l.length + 1 by omega, h₁], h₂⟩

/-- The nodes `l` are right in every cycle. -/
structure AllOk (v : Nat → Val) (W : Nat → World) (l : List Node) : Prop where
  ok : ∀ t, ∀ nd ∈ l, nd.Ok (v t) (W t)
  regs : Regs W l

theorem AllOk.append {v : Nat → Val} {W : Nat → World} {l l' : List Node} (h : AllOk v W l) (h' : AllOk v W l') : AllOk v W (l ++ l') :=
  ⟨fun t nd hn => (List.mem_append.mp hn).elim (h.ok t nd) (h'.ok t nd), h.regs.append h'.regs⟩

theorem AllOk.of_good {v : Nat → Val} {W : Nat → World} {l : List Node} (h : ∀ t, ∀ nd ∈ l, nd.Good (v t) (W t)) : AllOk v W l :=
  ⟨fun t nd hn => (h t nd hn).ok, fun _ nd hk hn => absurd (h 0 nd (List.mem_of_getElem? hk)).kind hn⟩

/-- A register `q` that starts with `one`, and whose next value is `m`, a gate. -/
def register (s : Side) (one : Bool) (q : Bit) (m : World → Bool) (c : Nat) : List Node :=
  match q with
  | .net n => [⟨ident s q, 0, bif one then 3 else 2, fun _ => false⟩, inner m c]
  | _ => []

theorem register_ok {v : Nat → Val} {W : Nat → World} {s : Side} {one : Bool} {q : Bit} {m : World → Bool} {c : Nat}
    (first : ∀ n, q = .net n → (W 0).side s n = one) (next : ∀ t, bit ((W (t + 1)).side s) q = m (W t))
    (hc : ∀ t, m (W t) = gate (v t) c) : AllOk v W (register s one q m c) := by
  cases q with
  | net n =>
    have name := ident_net (s := s) (n := n)
    refine ⟨fun t nd hn => ?_, fun k nd hk hn => ?_⟩
    · simp only [register, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · simp [Node.Ok]
      · exact (inner_good (hc t)).ok
    · rcases k with _ | _ | k
      · simp only [register, List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        refine ⟨?_, _, rfl, fun t => ?_⟩
        · rw [Node.mean_named name, named_ident name, bit, first n rfl]
          cases one <;> rfl
        · rw [Node.mean_named name, named_ident name, next]
          rfl
      · simp only [register, Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        simp [inner] at hn
      · simp [register] at hk
  | _ => exact .of_good (by simp [register])

theorem blocks_ok {v : Nat → Val} {W : Nat → World} {pos : Nat} {l : List (Nat → List Node)}
    (block : ∀ t, Block (v t) (W t) pos (blocks pos l))
    (h : ∀ f ∈ l, ∀ q, (∀ t, Block (v t) (W t) q (f q)) → AllOk v W (f q)) : AllOk v W (blocks pos l) := by
  induction l generalizing pos with
  | nil => exact .of_good (by simp [blocks])
  | cons f l ih =>
    exact (h f (.head _) _ fun t => (block t).append.1).append (ih (fun t => (block t).append.2) fun f hf => h f (.tail _ hf))

/-! ## All cells -/

/-- The first value of a wire.  Bit `n` of `A` is that of wire `n`. -/
def starts (A : Nat) : Bit → Bool
  | .net n => (slot 1 A n).beq 1
  | _ => false

/-- The nodes of a memory. -/
def memNodes (P : Bit → Nat) (i w abits : Nat) (wp : MemWrPort) (rps : List MemRdPort) (pos : Nat) : List Node :=
  let pins := List.map fun b => (b, P b)
  let en := wp.enBits.getD 0 .zero
  blocks pos <|
    (rps.zipIdx.flatMap fun (rp, p) =>
      ((List.range 4).map fun k (_ : Nat) => [copy (memId i 1 p 0 k) (P (rp.addrBits.getD k .zero))]) ++
        rp.dataBits.zipIdx.map fun (y, b) => readBit .gold i p b (2 ^ (abits - 4)) (pins (rp.addrBits.drop 4)) y) ++
    ((List.range 4).map fun k (_ : Nat) => [copy (memId i 2 0 0 k) (P (wp.addrBits.getD k .zero))]) ++
    ((List.range w).map fun b (_ : Nat) => [copy (memId i 3 0 0 b) (P (wp.dataBits.getD b .zero))]) ++
    (List.range (2 ^ (abits - 4))).map fun r pos => group .gold (memId i 4 0 r 0) pos (P en) (fun W => bit W.gold en) (pins (wp.addrBits.drop 4)) r

/-- A memory in the form that is supported. -/
def memOk (w abits : Nat) (wp : MemWrPort) (rps : List MemRdPort) : Bool :=
  rps.length.ble 16 && w.ble 256 && abits.ble 12 && wp.addrBits.length.beq abits &&
    rps.all fun rp => rp.addrBits.length.beq abits && rp.dataBits.length.beq w

/-- The nodes of cell `i`.  `P` says where the nodes of the wires are, `A` which wires are 1 at the start. -/
def cellNodes (P : Bit → Nat) (A i : Nat) (c : CellSpec) (pos : Nat) : List Node :=
  let pins := List.map fun b => (b, P b)
  let one := fun (w : Nat) (l : List Bit) => w.beq l.length
  match c with
  | .unary .not false wA wY a y => bif one wA a && one wA y && one wY y then bitwise .gold NOT 0 (pins a) (pins a) y else []
  | .unary .pos false wA wY a y => bif one wA a && one wA y && one wY y then bitwise .gold BUF 0 (pins a) (pins a) y else []
  | .unary .reduceAnd _ wA 1 a [y] => bif one wA a then reduce .gold AND and 1 pos (pinItems .gold (pins a)) y else []
  | .unary .reduceOr _ wA 1 a [y] => bif one wA a then reduce .gold OR or 0 pos (pinItems .gold (pins a)) y else []
  | .binary .and false false wA wB wY a b y =>
    bif one wA a && one wB b && one wY y && one wA y && one wB y then bitwise .gold AND 0 (pins a) (pins b) y else []
  | .binary .or false false wA wB wY a b y =>
    bif one wA a && one wB b && one wY y && one wA y && one wB y then bitwise .gold OR 0 (pins a) (pins b) y else []
  | .binary .xor false false wA wB wY a b y =>
    bif one wA a && one wB b && one wY y && one wA y && one wB y then bitwise .gold XOR 0 (pins a) (pins b) y else []
  | .binary .add false false wA wB wY a b y =>
    bif one wA a && one wB b && one wY y && one wA y && one wB y then adder .gold pos 0 (fun _ => false) (pins a) (pins b) y else []
  | .binary .eq false false wA wB 1 a b [y] => bif one wA a && one wB b && one wA b then equal .gold pos (pins a) (pins b) y else []
  | .binary .shl false false wA wB wY a b y => bif one wA a && one wB b && one wY y && one wA y then shift .gold true pos (pins a) (pins b) y else []
  | .binary .shr false false wA wB wY a b y => bif one wA a && one wB b && one wY y && one wA y then shift .gold false pos (pins a) (pins b) y else []
  | .mux w a b [s] y => bif one w a && one w b && one w y then bitwise .gold MUX (P s) (pins a) (pins b) y else []
  | .dff w _ _ d q => bif one w d && one w q then
      blocks pos ((q.zip d).map fun (q, d) _ => register .gold (starts A q) q (fun W => bit W.gold d) (code BUF (P d) 0 0 0)) else []
  | .dffe w _ true _ d [e] q => bif one w d && one w q then
      blocks pos ((q.zip d).map fun (q, d) _ =>
        register .gold (starts A q) q (fun W => if bit W.gold e then bit W.gold d else bit W.gold q) (code MUX (P q) (P d) (P e) 0)) else []
  | .mem w _ 0 abits _ [wp] rps => bif memOk w abits wp rps then memNodes P i w abits wp rps pos else []
  | _ => []

/-- All wires that a cell reads. -/
def cellPins : CellSpec → List Bit
  | .unary _ _ _ _ a _ => a
  | .binary _ _ _ _ _ _ a b _ => a ++ b
  | .mux _ a b s _ => a ++ b ++ s
  | .dff _ _ _ d _ => d
  | .dffe _ _ _ _ d e q => d ++ e ++ q
  | .mem _ _ _ _ _ wps rps => .zero :: (wps.flatMap fun wp => wp.addrBits ++ wp.dataBits ++ wp.enBits) ++ rps.flatMap (·.addrBits)
  | _ => []

/-- What a cycle says about a memory: its contents `m` are what its ports read, and what the names of its bits mean. -/
def MemHolds (σ : Nat → Bool) (W : World) (i : Nat) : CellSpec → Prop
  | c@(.mem w _ _ abits _ _ rps) => ∃ m : Nat → BitVec w,
      (∀ rp ∈ rps, evalBitsW (fun _ => σ) 0 w rp.dataBits = m (evalBitsW (fun _ => σ) 0 abits rp.addrBits).toNat) ∧
      ∀ f p r b, W.mem i f p r b = memBit σ (fun a b => (m a).getLsbD b) c f p r b
  | _ => True

section

variable {env : NetEnv} {v : Nat → Val} {W : Nat → World}

theorem number_drop {σ : Nat → Bool} {l : List Bit} {k : Nat} : number σ (l.drop k) = number σ l / 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [number_testBit, Nat.testBit_div_two_pow, number_testBit, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD, Nat.add_comm]

theorem word_bits {t w : Nat} {y : List Bit} (h : w = y.length) {x : BitVec w} (e : evalBitsW env t w y = x) :
    ∀ i (h : i < y.length), bit (env t) y[i] = x.getLsbD i := by
  subst h
  intro i hi
  rw [← e, word_getLsbD, List.getD_eq_getElem _ _ hi]

theorem AllOk.guard {g : Bool} {l : List Node} {pos : Nat} (block : ∀ t, Block (v t) (W t) pos (bif g then l else []))
    (h : g = true → (∀ t, Block (v t) (W t) pos l) → AllOk v W l) : AllOk v W (bif g then l else []) := by
  cases g
  · exact .of_good (by simp)
  · exact h rfl block

theorem pinsOk {P : Bit → Nat} {W : World} {u : Val} {l : List Bit} (h : ∀ b ∈ l, Pin.Ok u W.gold (b, P b)) :
    ∀ p ∈ l.map (fun b => (b, P b)), Pin.Ok u (W.side .gold) p := by
  simp only [List.mem_map]
  rintro _ ⟨b, hb, rfl⟩
  exact h b hb

theorem names {P : Bit → Nat} {l : List Bit} : (l.map fun b => (b, P b)).map Prod.fst = l := by simp [Function.comp_def]

theorem word_bit {t w i : Nat} {l : List Bit} (h : w = l.length) : (evalBitsW env t w l).getLsbD i = bit (env t) (l.getD i .zero) := by
  subst h
  exact word_getLsbD

theorem word_number {t w : Nat} {l : List Bit} (h : w = l.length) : (evalBitsW env t w l).toNat = number (env t) l := by
  subst h
  exact word_toNat

theorem word_one {t : Nat} {b : Bit} {x : BitVec 1} : evalBitsW env t 1 [b] = x ↔ bit (env t) b = x.getLsbD 0 := by
  have e : (evalBitsW env t 1 [b]).getLsbD 0 = bit (env t) b := word_bit rfl
  rw [← e]
  constructor
  · rintro rfl
    rfl
  · intro h
    ext i hi
    obtain rfl : i = 0 := by omega
    simpa using h

theorem bitwise_ok {P : Bit → Nat} {f c : Nat} {a b y : List Bit} (hW : ∀ t, (W t).side .gold = env t) (h0 : ∀ t, v t 0 = false)
    (hf : f < 65536) (hc : c < 1048576) (ha : ∀ b ∈ a, ∀ t, Pin.Ok (v t) (W t).gold (b, P b)) (hb : ∀ d ∈ b, ∀ t, Pin.Ok (v t) (W t).gold (d, P d))
    (h : ∀ t i, i < y.length → bit (env t) (y.getD i .zero) = lut f (bit (env t) (a.getD i .zero)) (bit (env t) (b.getD i .zero)) (v t c) false) :
    AllOk v W (bitwise .gold f c (a.map fun b => (b, P b)) (b.map fun b => (b, P b)) y) := by
  refine .of_good fun t => bitwise_good (h0 t) hf hc (pinsOk fun b hb => ha b hb t) (pinsOk fun d hd => hb d hd t) fun i h₁ h₂ h₃ => ?_
  have := h t i h₃
  rw [List.length_map] at h₁ h₂
  simpa [hW, h₁, h₂, h₃] using this

theorem fold_and {σ : Nat → Bool} {W : World} {A : List Pin} (h : W.side .gold = σ) :
    ((pinItems .gold A).map (·.mean W)).foldr and true = decide (number σ (A.map Prod.fst) = 2 ^ A.length - 1) := by
  induction A with
  | nil => simp [pinItems, number]
  | cons a A ih =>
    have := number_lt (σ := σ) (l := A.map Prod.fst)
    simp only [pinItems, List.map_cons, List.foldr_cons, h, number, List.length_cons, Nat.pow_succ] at ih this ⊢
    rw [ih]
    rw [List.length_map] at this
    cases bit σ a.1 <;> simp <;> omega

theorem fold_or {σ : Nat → Bool} {W : World} {A : List Pin} (h : W.side .gold = σ) :
    ((pinItems .gold A).map (·.mean W)).foldr or false = decide (number σ (A.map Prod.fst) ≠ 0) := by
  induction A with
  | nil => simp [pinItems, number]
  | cons a A ih =>
    simp only [pinItems, List.map_cons, List.foldr_cons, h, number] at ih ⊢
    rw [ih]
    cases bit σ a.1 <;> simp

theorem register_word {A pos : Nat} {d q : List Bit} {m : Bit → Bit → World → Bool} {c : Bit → Bit → Nat} (hW : ∀ t, (W t).side .gold = env t)
    (first : ∀ n, .net n ∈ q → env 0 n = (slot 1 A n).beq 1) (len : d.length = q.length) (hc : ∀ q' ∈ q, ∀ d' ∈ d, ∀ t, m q' d' (W t) = gate (v t) (c q' d'))
    (next : ∀ t i, i < q.length → bit (env (t + 1)) (q.getD i .zero) = m (q.getD i .zero) (d.getD i .zero) (W t))
    (block : ∀ t, Block (v t) (W t) pos (blocks pos ((q.zip d).map fun (q, d) (_ : Nat) => register .gold (starts A q) q (m q d) (c q d)))) :
    AllOk v W (blocks pos ((q.zip d).map fun (q, d) (_ : Nat) => register .gold (starts A q) q (m q d) (c q d))) := by
  refine blocks_ok block ?_
  simp only [List.mem_map]
  rintro _ ⟨⟨q', d'⟩, h, rfl⟩ _ _
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
  rw [List.length_zip] at hi
  rw [List.getElem_zip, Prod.mk.injEq] at e
  refine register_ok (fun n e => by rw [hW, first n (e ▸ (List.of_mem_zip h).1), e]; rfl) (fun t => ?_) (hc _ (List.of_mem_zip h).1 _ (List.of_mem_zip h).2)
  have := next t i (by omega)
  rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega), e.1, e.2, ← hW] at this

theorem memNodes_good {P : Bit → Nat} {i pos w size abits : Nat} {ib : List (Nat × Nat × Bool)} {wp : MemWrPort} {rps : List MemRdPort}
    {σ : Nat → Bool} {u : Val} {W : World} (hW : W.side .gold = σ) (h0 : u 0 = false)
    (pins : ∀ b ∈ cellPins (.mem w size 0 abits ib [wp] rps), Pin.Ok u W.gold (b, P b)) (ok : memOk w abits wp rps = true)
    (hm : MemHolds σ W i (.mem w size 0 abits ib [wp] rps)) (block : Block u W pos (memNodes P i w abits wp rps pos)) :
    ∀ nd ∈ memNodes P i w abits wp rps pos, nd.Good u W := by
  simp only [memOk, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨nr, nw⟩, na⟩, la⟩, lr⟩ := ok
  obtain ⟨m, reads, names⟩ := hm
  have gold : W.gold = σ := hW
  simp only [cellPins, List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_flatMap, forall_exists_index, and_imp] at pins
  obtain ⟨⟨zero, ⟨pwa, pwd⟩, pwe⟩, pra⟩ := pins
  have get : ∀ {l : List Bit}, (∀ b ∈ l, Pin.Ok u W.gold (b, P b)) → ∀ k, Pin.Ok u W.gold (l.getD k .zero, P (l.getD k .zero)) := fun {l} h k => by
    by_cases hk : k < l.length
    · rw [List.getD_eq_getElem _ _ hk]
      exact h _ (List.getElem_mem hk)
    · simpa [Nat.not_lt.mp hk] using zero
  have port : ∀ {rp p}, (rp, p) ∈ rps.zipIdx → rps[p]? = some rp ∧ p < 16 := fun h => by
    have := List.mem_zipIdx_iff_getElem?.mp h
    have := (List.getElem?_eq_some_iff.mp this).1
    exact ⟨by assumption, by omega⟩
  have high : ∀ {l : List Bit}, l.length = abits → ((l.drop 4).map fun b => (b, P b)).length = abits - 4 := fun h => by simp [h]
  have pow : 2 ^ (abits - 4) ≤ 256 := (Nat.pow_le_pow_right (by decide) (show abits - 4 ≤ 8 by omega) : _ ≤ 2 ^ 8)
  refine blocks_all block ?_
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  rintro f (((⟨⟨rp, p⟩, hp, ⟨k, hk, rfl⟩ | ⟨⟨y, b⟩, hy, rfl⟩⟩ | ⟨k, hk, rfl⟩) | ⟨b, hb, rfl⟩) | ⟨r, hr, rfl⟩) q bl
  · obtain ⟨hp, lp⟩ := port hp
    have := get (fun b hb => pra b rp (List.mem_of_getElem? hp) hb) k
    simp only [List.mem_singleton, forall_eq]
    refine copy_good h0 memId_ne (this.1.trans ?_) this.2
    rw [named_memId (by decide) lp (by decide) (by omega), names]
    simp [memBit, hp, gold]
  · obtain ⟨hp, lp⟩ := port hp
    have mem := List.mem_of_getElem? hp
    obtain ⟨la', lw⟩ := lr rp mem
    have hy : rp.dataBits[b]? = some y := by simpa using List.mem_zipIdx_iff_getElem?.mp hy
    have lb := (List.getElem?_eq_some_iff.mp hy).1
    have := word_bit (env := fun _ => σ) (t := 0) (i := b) lw.symm
    rw [reads rp mem, List.getD_eq_getElem?_getD, hy] at this
    dsimp only at bl ⊢
    rw [← high la'] at bl ⊢
    refine readBit_good h0 lp (by omega) (by rwa [high la']) (pinsOk fun b hb => pra b rp mem (List.mem_of_mem_drop hb)) ?_ bl
    rw [hW, _root_.Graphiti.AtomicActions.Ecp5.names, names, number_drop]
    simp only [memBit, hp, Option.elim_some]
    rw [show 16 * (number σ rp.addrBits / 2 ^ 4) + number σ rp.addrBits % 16 = number σ rp.addrBits by omega,
      ← word_number (env := fun _ => σ) (t := 0) la'.symm]
    exact this.symm
  · have := get pwa k
    simp only [List.mem_singleton, forall_eq]
    refine copy_good h0 memId_ne (this.1.trans ?_) this.2
    rw [named_memId (by decide) (by decide) (by decide) (by omega), names, gold]
    rfl
  · have := get pwd b
    simp only [List.mem_singleton, forall_eq]
    refine copy_good h0 memId_ne (this.1.trans ?_) this.2
    rw [named_memId (by decide) (by decide) (by decide) (by omega), names, gold]
    rfl
  · have := get pwe 0
    refine group_good h0 memId_ne this.1 this.2 (pinsOk fun b hb => pwa b (List.mem_of_mem_drop hb)) (by rwa [high la]) ?_ bl
    rw [hW, _root_.Graphiti.AtomicActions.Ecp5.names, named_memId (by decide) (by decide) (by omega) (by decide), names, gold, number_drop]
    rfl

/-- **The nodes of a cell are right.** -/
theorem cellNodes_ok {P : Bit → Nat} {A i pos : Nat} {name : String} {c : CellSpec} (hW : ∀ t, (W t).side .gold = env t) (h0 : ∀ t, v t 0 = false)
    (h1 : ∀ t, v t 1 = true) (pins : ∀ b ∈ cellPins c, ∀ t, Pin.Ok (v t) (W t).gold (b, P b)) (first : ∀ r ∈ reg? c, ∀ n, .net n ∈ r.out → env 0 n = (slot 1 A n).beq 1)
    (hc : cellValid env ⟨name, c⟩) (hm : ∀ t, MemHolds (env t) (W t) i c)
    (block : ∀ t, Block (v t) (W t) pos (cellNodes P A i c pos)) : AllOk v W (cellNodes P A i c pos) := by
  have z : ∀ t, (W t).gold = env t := hW
  generalize hl : cellNodes P A i c pos = l at block ⊢
  unfold cellNodes at hl
  dsimp only at hl
  split at hl <;> subst hl
  all_goals
    try
      refine AllOk.guard block fun len block' => ?_
      clear block
      simp only [cellPins, List.mem_append, or_imp, forall_and, List.mem_singleton, forall_eq] at pins
      simp only [Bool.and_eq_true, Nat.beq_eq] at len
      simp only [cellValid] at hc
  · next wA wY a y =>
    obtain ⟨⟨wa, wy⟩, rfl⟩ := len
    refine bitwise_ok hW h0 (by decide) (by decide) pins pins fun t i hi => ?_
    rw [← word_bit (l := y) rfl, hc t]
    simp [rtlilExt, luts, word_bit wa, hi]
  · next wA wY a y =>
    obtain ⟨⟨wa, wy⟩, rfl⟩ := len
    refine bitwise_ok hW h0 (by decide) (by decide) pins pins fun t i hi => ?_
    rw [← word_bit (l := y) rfl, hc t]
    simp [rtlilExt, luts, word_bit wa, hi]
  · next aS wA a y =>
    refine .of_good fun t => reduce_good (h0 t) (by decide) (by simp [luts]) (e := true) (by simp) (by simp [Bool.and_assoc]) (h1 t) (by decide)
      (pinItems_ok (pinsOk fun b hb => pins b hb t)) ?_ (block' t)
    rw [hW, word_one.mp (hc t), fold_and (hW t)]
    have e := word_number (env := env) (t := t) len
    have : ∀ x : BitVec wA, (x == BitVec.allOnes wA) = decide (x.toNat = 2 ^ wA - 1) := fun x => by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_allOnes]
    simp [this, e, ← len, Function.comp_def]
  · next aS wA a y =>
    refine .of_good fun t => reduce_good (h0 t) (by decide) (by simp [luts]) (e := false) (by simp) (by simp [Bool.or_assoc]) (h0 t) (by decide)
      (pinItems_ok (pinsOk fun b hb => pins b hb t)) ?_ (block' t)
    rw [hW, word_one.mp (hc t), fold_or (hW t)]
    have e := word_number (env := env) (t := t) len
    have : ∀ x : BitVec wA, (x == 0#wA) = decide (x.toNat = 0) := fun x => by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod]
    simp [this, e, bne, Function.comp_def]
  · next wA wB wY a b y =>
    obtain ⟨⟨⟨⟨wa, wb⟩, rfl⟩, _⟩, _⟩ := len
    refine bitwise_ok hW h0 (by decide) (by decide) pins.1 pins.2 fun t i hi => ?_
    rw [← word_bit (l := y) rfl, hc t]
    simp [rtlilExt, luts, word_bit wa, word_bit wb, hi]
  · next wA wB wY a b y =>
    obtain ⟨⟨⟨⟨wa, wb⟩, rfl⟩, _⟩, _⟩ := len
    refine bitwise_ok hW h0 (by decide) (by decide) pins.1 pins.2 fun t i hi => ?_
    rw [← word_bit (l := y) rfl, hc t]
    simp [rtlilExt, luts, word_bit wa, word_bit wb, hi]
  · next wA wB wY a b y =>
    obtain ⟨⟨⟨⟨wa, wb⟩, rfl⟩, _⟩, _⟩ := len
    refine bitwise_ok hW h0 (by decide) (by decide) pins.1 pins.2 fun t i hi => ?_
    rw [← word_bit (l := y) rfl, hc t]
    simp [rtlilExt, luts, word_bit wa, word_bit wb, hi]
  · next wA wB wY a b y =>
    obtain ⟨⟨⟨⟨wa, wb⟩, rfl⟩, la⟩, lb⟩ := len
    refine .of_good fun t => adder_good (h0 t) (h0 t) (by decide) (pinsOk fun b hb => pins.1 b hb t) (pinsOk fun b hb => pins.2 b hb t)
      (by simp; omega) (by simp; omega) ?_ (block' t)
    have := congrArg BitVec.toNat (hc t)
    rw [hW, names, names]
    subst wa wb
    have small := fun l : List Bit => number_lt (σ := env t) (l := l)
    have sb := small b
    rw [lb, ← la] at sb
    simp only [evalBinaryOp, evalAdd, rtlilExt, BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, word_number, Bool.false_eq_true,
      ite_false, ← la, ← lb, Nat.mod_eq_of_lt (small _)] at this
    exact ⟨(number (env t) a + number (env t) b) / 2 ^ a.length, by rw [this, Nat.mod_eq_of_lt sb, ← la, Bool.toNat_false, Nat.add_zero, Nat.mod_add_div]⟩
  · next wA wB a b y =>
    obtain ⟨⟨wa, wb⟩, l⟩ := len
    refine .of_good fun t => equal_good (h0 t) (h1 t) (pinsOk fun b hb => pins.1 b hb t) (pinsOk fun b hb => pins.2 b hb t)
      (by simp; omega) ?_ (block' t)
    have : ∀ {n m : Nat} (x : BitVec n) (y : BitVec m), (x.setWidth (max n m) == y.setWidth (max n m)) = decide (x.toNat = y.toNat) := fun x y => by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..))),
        Nat.mod_eq_of_lt (y.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..)))]
    rw [hW, word_one.mp (hc t), names, names]
    simp [rtlilExt, this, word_number wa, word_number wb]
  · next wA wB wY a b y =>
    obtain ⟨⟨⟨wa, wb⟩, rfl⟩, la⟩ := len
    refine .of_good fun t => shift_good (h0 t) (pinsOk fun b hb => pins.1 b hb t) (pinsOk fun b hb => pins.2 b hb t) (by simpa using wa.symm.trans la)
      (fun i hi => ?_) (block' t)
    rw [hW, word_bits rfl (hc t), names, names]
    simp [rtlilExt, shifted, word_number wb, word_bit wa, hi]
    congr 1
    simp only [← Nat.not_lt, decide_not]
  · next wA wB wY a b y =>
    obtain ⟨⟨⟨wa, wb⟩, rfl⟩, la⟩ := len
    refine .of_good fun t => shift_good (h0 t) (pinsOk fun b hb => pins.1 b hb t) (pinsOk fun b hb => pins.2 b hb t) (by simpa using wa.symm.trans la)
      (fun i hi => ?_) (block' t)
    rw [hW, word_bits rfl (hc t), names, names]
    simp [rtlilExt, shifted, word_number wb, word_bit wa, hi]
    rw [Nat.add_comm i]
    by_cases h : number (env t) b + i < a.length
    · simp [wa, h]
    · simp [Nat.not_lt.mp h, bit]
  · next w a b s y =>
    obtain ⟨⟨wa, wb⟩, wy⟩ := len
    refine bitwise_ok hW h0 (by decide) (pins.2 0).2 pins.1.1 pins.1.2 fun t i hi => ?_
    rw [← word_bit (l := y) wy, hc t, (pins.2 t).1]
    simp only [luts, hW, z, evalMux]
    have : (evalBitsW env t 1 [s] == 1#1) = bit (env t) s := by
      rw [Bool.eq_iff_iff, beq_iff_eq, word_one]
      simp
    rw [this]
    split <;> simp [word_bit wa, word_bit wb]
  · next w _ _ d q =>
    refine register_word (m := fun _ d W => bit W.gold d) (c := fun _ d => code BUF (P d) 0 0 0) hW (first _ rfl) (len.1.symm.trans len.2) (fun q' _ d' hd t => ?_) (fun t i hi => ?_) block'
    · rw [gate_code (by decide) (pins d' hd t).2 (by decide) (by decide) (by decide), (pins d' hd t).1]
      simp [luts]
    · rw [← word_bit (l := q) len.2, hc t, word_bit len.1, z]
  · next w _ _ d e q =>
    refine register_word (m := fun q d W => if bit W.gold e then bit W.gold d else bit W.gold q) (c := fun q d => code MUX (P q) (P d) (P e) 0) hW (first _ rfl) (len.1.symm.trans len.2) (fun q' hq d' hd t => ?_) (fun t i hi => ?_) block'
    · rw [gate_code (by decide) (pins.2 q' hq t).2 (pins.1.1 d' hd t).2 (pins.1.2 t).2 (by decide), (pins.2 q' hq t).1, (pins.1.1 d' hd t).1,
        (pins.1.2 t).1]
      simp [luts]
    · have : (evalBitsW env t 1 [e] == 1#1) = bit (env t) e := by
        rw [Bool.eq_iff_iff, beq_iff_eq, word_one]
        simp
      rw [← word_bit (l := q) len.2, hc t]
      simp only [dffeSpec, activeBit, this, z]
      cases bit (env t) e <;> simp [word_bit len.1, word_bit len.2]
  · refine AllOk.guard block fun ok block' => .of_good fun t => ?_
    exact memNodes_good (hW t) (h0 t) (fun b hb => pins b hb t) ok (hm t) (block' t)
  · exact .of_good (by simp)
end

end Graphiti.AtomicActions.Ecp5
