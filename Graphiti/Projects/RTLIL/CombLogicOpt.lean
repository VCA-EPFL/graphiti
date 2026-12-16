/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.JsonImport
import Graphiti.Projects.RTLIL.JsonExport
import Graphiti.Projects.RTLIL.JsonSemantics

/-!
# Verified Combinational Logic Synthesis Proof Kit (`CombLogicOpt`)

Generic, O(N log N) kernel-reducible infrastructure for proving purely combinational
RTLIL optimizations correct (`m₁.toStreamModule ≃_sync m₂.toStreamModule`) on
real-world logic synthesis benchmarks such as the EPFL Combinational Benchmark Suite
(hundreds to thousands of gate/word-level cells):

1. **`BitTrie α`** — Fixed-depth LSB-first binary radix trie giving O(log N) kernel
   lookup & update (eliminating O(N²) `List`/`Array` blowup on large netlists).
2. **`checkCombDag` / `evalCombDagTrie`** — O(N log N) verified combinational DAG
   checker and deterministic forward evaluator, proving BOTH *existence* (`m.valid`)
   and *uniqueness* of net values for any acyclic single-driver combinational
   `YosysModule`.
3. **`combDag_syncEquiv_samePorts`** — Reduces bidirectional `≃_sync` between ANY two
   combinational `YosysModule`s with identical ports to single-cycle functional equality.
4. **`combDag_syncEquiv_exhaustive`** — For small-input benchmarks (`N ≤ 12`, e.g.,
   EPFL `ctrl`, `dec`, `cavlc`, `int2float`), closes `≃_sync` directly via kernel
   truth-table agreement (`by decide`, strictly standard Lean axioms).
5. **`buildOutCellTrie` + `outCellTrie_valid`** — O(log N) lookup from any single-bit
   net ID to its driving `Cell` with soundness proof, enabling O(N log N) verified
   structural recognizers on large arithmetic/control netlists (`adder`, `priority`,
   `bar`, `max`).
-/

namespace Graphiti.RTLIL.CombLogicOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json

/-! ## 1. Fixed-Depth Binary Radix Trie (`BitTrie`) -/

inductive BitTrie (α : Type) where
  | empty
  | leaf (v : α)
  | node (l r : BitTrie α)
  deriving Repr, DecidableEq, BEq, Inhabited

def BitTrie.getD {α : Type} (default : α) : Nat → BitTrie α → Nat → α
  | _, .empty, _        => default
  | _, .leaf v, _       => v
  | 0, _, _             => default
  | d + 1, .node l r, k =>
    if k % 2 == 0 then l.getD default d (k / 2) else r.getD default d (k / 2)

def BitTrie.set {α : Type} (default : α) : Nat → BitTrie α → Nat → α → BitTrie α
  | 0, _, _, v => .leaf v
  | d + 1, .empty, k, v =>
    if k % 2 == 0 then .node (BitTrie.set default d .empty (k / 2) v) .empty
    else .node .empty (BitTrie.set default d .empty (k / 2) v)
  | d + 1, .leaf old, k, v =>
    if k % 2 == 0 then .node (BitTrie.set default d (.leaf old) (k / 2) v) (.leaf old)
    else .node (.leaf old) (BitTrie.set default d (.leaf old) (k / 2) v)
  | d + 1, .node l r, k, v =>
    if k % 2 == 0 then .node (l.set default d (k / 2) v) r
    else .node l (r.set default d (k / 2) v)

@[simp] theorem BitTrie.getD_empty {α : Type} (default : α) (d k : Nat) :
    (BitTrie.empty : BitTrie α).getD default d k = default := by
  cases d <;> rfl

@[simp] theorem BitTrie.getD_leaf {α : Type} (default : α) (d k : Nat) (v : α) :
    (BitTrie.leaf v).getD default d k = v := by
  cases d <;> rfl

theorem BitTrie.getD_set_self {α : Type} (default : α) (d : Nat) (t : BitTrie α) (k : Nat) (v : α) :
    (t.set default d k v).getD default d k = v := by
  induction d generalizing t k with
  | zero => simp [BitTrie.set, BitTrie.getD]
  | succ d ih =>
    cases t <;> simp only [BitTrie.set] <;> split <;> simp [BitTrie.getD, *, ih]

private theorem div2_ne_of_mod2_eq {k k' : Nat} (hne : k ≠ k') (hm : k % 2 = k' % 2) :
    k / 2 ≠ k' / 2 := by omega

theorem BitTrie.getD_set_ne {α : Type} (default : α) (d : Nat) (t : BitTrie α) (k k' : Nat) (v : α)
    (hk : k < 2 ^ d) (hk' : k' < 2 ^ d) (hne : k ≠ k') :
    (t.set default d k v).getD default d k' = t.getD default d k' := by
  induction d generalizing t k k' with
  | zero => simp at hk hk'; omega
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by grind
    have hk2 : k / 2 < 2 ^ d := by omega
    have hk'2 : k' / 2 < 2 ^ d := by omega
    cases t with
    | empty =>
      simp only [BitTrie.set]
      split
      · next h0 =>
        simp only [BitTrie.getD]
        split
        · next h0' =>
          have hdiv : k / 2 ≠ k' / 2 := by simp at h0 h0'; omega
          simpa using ih .empty (k / 2) (k' / 2) hk2 hk'2 hdiv
        · simp
      · next h0 =>
        simp only [BitTrie.getD]
        split
        · simp
        · next h0' =>
          have hdiv : k / 2 ≠ k' / 2 := by simp at h0 h0'; omega
          simpa using ih .empty (k / 2) (k' / 2) hk2 hk'2 hdiv
    | leaf old =>
      simp only [BitTrie.set]
      split
      · next h0 =>
        simp only [BitTrie.getD]
        split
        · next h0' =>
          have hdiv : k / 2 ≠ k' / 2 := by simp at h0 h0'; omega
          simpa using ih (.leaf old) (k / 2) (k' / 2) hk2 hk'2 hdiv
        · simp
      · next h0 =>
        simp only [BitTrie.getD]
        split
        · simp
        · next h0' =>
          have hdiv : k / 2 ≠ k' / 2 := by simp at h0 h0'; omega
          simpa using ih (.leaf old) (k / 2) (k' / 2) hk2 hk'2 hdiv
    | node l r =>
      simp only [BitTrie.set]
      split
      · next h0 =>
        simp only [BitTrie.getD]
        split
        · next h0' =>
          have hdiv : k / 2 ≠ k' / 2 := by simp at h0 h0'; omega
          apply ih l (k / 2) (k' / 2) hk2 hk'2 hdiv
        · rfl
      · next h0 =>
        simp only [BitTrie.getD]
        split
        · rfl
        · next h0' =>
          have hdiv : k / 2 ≠ k' / 2 := by simp at h0 h0'; omega
          apply ih r (k / 2) (k' / 2) hk2 hk'2 hdiv

theorem BitTrie.getD_set_mem {α : Type} (default : α) (d : Nat) (t : BitTrie α)
    (k k' : Nat) (v x : α)
    (h : (t.set default d k v).getD default d k' = x) :
    v = x ∨ t.getD default d k' = x := by
  induction d generalizing t k k' with
  | zero => simp [BitTrie.set, BitTrie.getD] at h; left; apply h
  | succ d ih =>
    cases t with
    | empty =>
      simp only [BitTrie.set] at h; split at h <;> simp only [BitTrie.getD] at h
      · split at h
        · rcases ih .empty (k / 2) (k' / 2) h with hv | ht
          · left; apply hv
          · right; simpa using ht
        · right; simpa using h
      · split at h
        · right; simpa using h
        · rcases ih .empty (k / 2) (k' / 2) h with hv | ht
          · left; apply hv
          · right; simpa using ht
    | leaf old =>
      simp only [BitTrie.set] at h; split at h <;> simp only [BitTrie.getD] at h
      · split at h
        · rcases ih (.leaf old) (k / 2) (k' / 2) h with hv | ht
          · left; apply hv
          · right; simpa using ht
        · right; simpa using h
      · split at h
        · right; simpa using h
        · rcases ih (.leaf old) (k / 2) (k' / 2) h with hv | ht
          · left; apply hv
          · right; simpa using ht
    | node l r =>
      simp only [BitTrie.set] at h; split at h <;> simp only [BitTrie.getD] at h
      · split at h
        · next h0 =>
          rcases ih l (k / 2) (k' / 2) h with hv | ht
          · left; apply hv
          · right; simp [BitTrie.getD, h0, ht]
        · next h0 => right; simp [BitTrie.getD, h0, h]
      · split at h
        · next h0 => right; simp [BitTrie.getD, h0, h]
        · next h0 =>
          rcases ih r (k / 2) (k' / 2) h with hv | ht
          · left; apply hv
          · right; simp [BitTrie.getD, h0, ht]

/-! ## 2. Single-Cycle Combinational Semantics -/

def evalBitAt (st : Nat → Bool) : Bit → Bool
  | .zero    => false
  | .one     => true
  | .x       => st 0
  | .z       => st 1
  | .net nid => st nid

def evalBitsNatAt (st : Nat → Bool) : List Bit → Nat
  | []      => 0
  | b :: bs => (if evalBitAt st b then 1 else 0) + 2 * evalBitsNatAt st bs

def evalBitsWAt (st : Nat → Bool) (w : Nat) (bs : List Bit) : BitVec w :=
  BitVec.ofNat w (evalBitsNatAt st bs)

@[simp] theorem evalBitAt_zero (st : Nat → Bool) : evalBitAt st .zero = false := rfl
@[simp] theorem evalBitAt_one  (st : Nat → Bool) : evalBitAt st .one  = true  := rfl
@[simp] theorem evalBitAt_net  (st : Nat → Bool) (nid : Nat) : evalBitAt st (.net nid) = st nid := rfl

theorem evalBit_eq_evalBitAt (env : NetEnv) (t : Nat) (b : Bit) :
    evalBit env t b = evalBitAt (env t) b := by
  cases b <;> rfl

theorem evalBitsNat_eq_evalBitsNatAt (env : NetEnv) (t : Nat) (bs : List Bit) :
    evalBitsNat env t bs = evalBitsNatAt (env t) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [evalBitsNat, evalBitsNatAt]
    rw [evalBit_eq_evalBitAt, ih]

theorem evalBitsW_eq_evalBitsWAt (env : NetEnv) (t : Nat) (w : Nat) (bs : List Bit) :
    evalBitsW env t w bs = evalBitsWAt (env t) w bs := by
  simp only [evalBitsW, evalBitsWAt]
  rw [evalBitsNat_eq_evalBitsNatAt]

theorem evalBitsWAt_getLsbD (st : Nat → Bool) (w : Nat) (bs : List Bit) (i : Nat) :
    (evalBitsWAt st w bs).getLsbD i =
      (decide (i < w) && if h : i < bs.length then evalBitAt st bs[i] else false) := by
  have h := evalBitsW_getLsbD (fun _ => st) 0 w bs i
  rw [evalBitsW_eq_evalBitsWAt] at h
  rw [h]
  congr 1
  split
  · apply evalBit_eq_evalBitAt (fun _ => st) 0 _
  · rfl

theorem evalBitsWAt_congr {st₁ st₂ : Nat → Bool} {w : Nat} {bs : List Bit}
    (h : ∀ b ∈ bs, evalBitAt st₁ b = evalBitAt st₂ b) :
    evalBitsWAt st₁ w bs = evalBitsWAt st₂ w bs := by
  have hnat : evalBitsNatAt st₁ bs = evalBitsNatAt st₂ bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [evalBitsNatAt, h b (List.mem_cons_self ..)]
      rw [ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))]
  simp only [evalBitsWAt, hnat]

@[simp] def isCombCellSpec : CellSpec → Bool
  | .unary ..  => true
  | .binary .. => true
  | .mux ..    => true
  | .pmux ..   => true
  | .lut ..    => true
  | _          => false

@[simp] def combCellInBits : CellSpec → List Bit
  | .unary _ _ _ _ a _        => a
  | .binary _ _ _ _ _ _ a b _ => a ++ b
  | .mux _ a b s _            => a ++ b ++ s
  | .pmux _ _ a b s _         => a ++ b ++ s
  | .lut _ _ a _              => a
  | _                         => []

@[simp] def combCellOutBits : CellSpec → List Bit
  | .unary _ _ _ _ _ y        => y
  | .binary _ _ _ _ _ _ _ _ y => y
  | .mux _ _ _ _ y            => y
  | .pmux _ _ _ _ _ y         => y
  | .lut _ _ _ y              => y
  | _                         => []

@[simp] def combCellOutWidth : CellSpec → Nat
  | .unary _ _ _ wY _ _        => wY
  | .binary _ _ _ _ _ wY _ _ _ => wY
  | .mux w _ _ _ _             => w
  | .pmux w _ _ _ _ _          => w
  | .lut ..                    => 1
  | .ff ..                     => 0
  | .dff ..                    => 0
  | .dffe ..                   => 0
  | .sdff ..                   => 0
  | .sdffe ..                  => 0
  | .sdffce ..                 => 0
  | .mem ..                    => 0
  | .unknown ..                => 0

def evalCombSpecAt (st : Nat → Bool) : (sp : CellSpec) → BitVec (combCellOutWidth sp)
  | .unary op aS wA wY a _ =>
    evalUnaryOp op aS wY (evalBitsWAt st wA a)
  | .binary op aS bS wA wB wY a b _ =>
    evalBinaryOp op aS bS wY (evalBitsWAt st wA a) (evalBitsWAt st wB b)
  | .mux w a b s _ =>
    evalMux (evalBitsWAt st w a) (evalBitsWAt st w b) (evalBitsWAt st 1 s)
  | .pmux w sw a b s _ =>
    evalPmux (evalBitsWAt st w a) (evalBitsWAt st (sw * w) b) (evalBitsWAt st sw s)
  | .lut w lutMask a _ =>
    evalLut lutMask (evalBitsWAt st w a)
  | .ff ..      => 0#0
  | .dff ..     => 0#0
  | .dffe ..    => 0#0
  | .sdff ..    => 0#0
  | .sdffe ..   => 0#0
  | .sdffce ..  => 0#0
  | .mem ..     => 0#0
  | .unknown .. => 0#0

theorem evalCombSpecAt_congr {st₁ st₂ : Nat → Bool} {sp : CellSpec}
    (h : ∀ b ∈ combCellInBits sp, evalBitAt st₁ b = evalBitAt st₂ b) :
    evalCombSpecAt st₁ sp = evalCombSpecAt st₂ sp := by
  cases sp with
  | unary op aS wA wY a y =>
    simp only [evalCombSpecAt]
    simp only [combCellInBits] at h
    rw [evalBitsWAt_congr h]
  | binary op aS bS wA wB wY a b y =>
    simp only [evalCombSpecAt]
    simp only [combCellInBits, List.mem_append] at h
    rw [evalBitsWAt_congr (fun x hx => h x (Or.inl hx)),
        evalBitsWAt_congr (fun x hx => h x (Or.inr hx))]
  | mux w a b s y =>
    simp only [evalCombSpecAt]
    simp only [combCellInBits, List.mem_append] at h
    rw [evalBitsWAt_congr (fun x hx => h x (Or.inl (Or.inl hx))),
        evalBitsWAt_congr (fun x hx => h x (Or.inl (Or.inr hx))),
        evalBitsWAt_congr (fun x hx => h x (Or.inr hx))]
  | pmux w sw a b s y =>
    simp only [evalCombSpecAt]
    simp only [combCellInBits, List.mem_append] at h
    rw [evalBitsWAt_congr (fun x hx => h x (Or.inl (Or.inl hx))),
        evalBitsWAt_congr (fun x hx => h x (Or.inl (Or.inr hx))),
        evalBitsWAt_congr (fun x hx => h x (Or.inr hx))]
  | lut w lutMask a y =>
    simp only [evalCombSpecAt]
    simp only [combCellInBits] at h
    rw [evalBitsWAt_congr h]
  | _ => rfl

theorem cellValid_comb_iff {env : NetEnv} {c : Cell} (hc : isCombCellSpec c.spec = true) :
    cellValid env c ↔
      ∀ t, evalBitsWAt (env t) (combCellOutWidth c.spec) (combCellOutBits c.spec) =
           evalCombSpecAt (env t) c.spec := by
  cases hs : c.spec with
  | unary op aS wA wY a y =>
    simp only [cellValid, hs, combCellOutWidth, combCellOutBits, evalCombSpecAt,
               evalBitsW_eq_evalBitsWAt]
  | binary op aS bS wA wB wY a b y =>
    simp only [cellValid, hs, combCellOutWidth, combCellOutBits, evalCombSpecAt,
               evalBitsW_eq_evalBitsWAt]
  | mux w a b s y =>
    simp only [cellValid, hs, combCellOutWidth, combCellOutBits, evalCombSpecAt,
               evalBitsW_eq_evalBitsWAt]
  | pmux w sw a b s y =>
    simp only [cellValid, hs, combCellOutWidth, combCellOutBits, evalCombSpecAt,
               evalBitsW_eq_evalBitsWAt]
  | lut w lutMask a y =>
    simp only [cellValid, hs, combCellOutWidth, combCellOutBits, evalCombSpecAt,
               evalBitsW_eq_evalBitsWAt]
  | _ => simp [hs] at hc

/-! ## 3. O(N log N) Verified Combinational DAG Checker & Evaluator -/

def writeBitsTrieAux (depth : Nat) {w : Nat} (v : BitVec w) (i : Nat) :
    List Bit → BitTrie Bool → BitTrie Bool
  | [], tr => tr
  | .net nid :: bs, tr =>
    writeBitsTrieAux depth v (i + 1) bs (tr.set false depth nid (v.getLsbD i))
  | _ :: bs, tr => writeBitsTrieAux depth v (i + 1) bs tr

def writeBitsTrie (depth : Nat) {w : Nat} (tr : BitTrie Bool) (bs : List Bit) (v : BitVec w) :
    BitTrie Bool :=
  writeBitsTrieAux depth v 0 bs tr

def markUniqueNetBits (depth : Nat) : List Bit → BitTrie Bool → Option (BitTrie Bool)
  | [], seen => some seen
  | .net nid :: bs, seen =>
    if nid < 2 ^ depth && !seen.getD false depth nid then
      markUniqueNetBits depth bs (seen.set false depth nid true)
    else none
  | _ :: _, _ => none

def markPortNetBits (depth : Nat) : List Bit → BitTrie Bool → Option (BitTrie Bool)
  | [], seen => some seen
  | .net nid :: bs, seen =>
    if nid < 2 ^ depth then markPortNetBits depth bs (seen.set false depth nid true)
    else none
  | .zero :: bs, seen => markPortNetBits depth bs seen
  | .one :: bs, seen  => markPortNetBits depth bs seen
  | _ :: _, _ => none

def markInputPorts (depth : Nat) : List Port → BitTrie Bool → Option (BitTrie Bool)
  | [], seen => some seen
  | p :: ps, seen =>
    match markPortNetBits depth p.bits seen with
    | some seen' => markInputPorts depth ps seen'
    | none       => none

def bitsAllDefined (depth : Nat) (seen : BitTrie Bool) : List Bit → Bool
  | []             => true
  | .zero :: bs    => bitsAllDefined depth seen bs
  | .one :: bs     => bitsAllDefined depth seen bs
  | .net nid :: bs => decide (nid < 2 ^ depth) && seen.getD false depth nid && bitsAllDefined depth seen bs
  | _ :: _         => false

def checkCellListDag (depth : Nat) : List Cell → BitTrie Bool → Option (BitTrie Bool)
  | [], seen => some seen
  | c :: cs, seen =>
    if isCombCellSpec c.spec &&
       (combCellOutBits c.spec).length == combCellOutWidth c.spec &&
       bitsAllDefined depth seen (combCellInBits c.spec) then
      match markUniqueNetBits depth (combCellOutBits c.spec) seen with
      | some seen' => checkCellListDag depth cs seen'
      | none       => none
    else none

def markIdxList (depth : Nat) : List Nat → BitTrie Bool → BitTrie Bool
  | [], tr => tr
  | i :: is, tr =>
    let tr' := if i < 2 ^ depth then tr.set false depth i true else tr
    markIdxList depth is tr'

def checkAllIndicesCovered (depth : Nat) (n : Nat) (topo : List Nat) : Bool :=
  decide (n ≤ 2 ^ depth) &&
  topo.all (fun i => decide (i < n)) &&
  let seen := markIdxList depth topo .empty
  (List.range n).all (fun i => seen.getD false depth i)

def buildIdxCellTrieAux (depth : Nat) : Nat → List Cell → BitTrie (Option Cell) → BitTrie (Option Cell)
  | _, [], tr => tr
  | idx, c :: cs, tr =>
    let tr' := if idx < 2 ^ depth then tr.set none depth idx (some c) else tr
    buildIdxCellTrieAux depth (idx + 1) cs tr'

def buildIdxCellTrie (depth : Nat) (cs : List Cell) : BitTrie (Option Cell) :=
  buildIdxCellTrieAux depth 0 cs .empty

def topoCells (depth : Nat) (m : YosysModule) (topo : List Nat) : List Cell :=
  let tr := buildIdxCellTrie depth m.cells
  topo.filterMap (tr.getD none depth ·)

/-- O(N log N) verified check that `m` (in topological order `topo`) is a well-formed,
    acyclic, single-driver purely combinational DAG whose output ports are all defined. -/
def checkCombDag (depth : Nat) (m : YosysModule) (topo : List Nat) : Bool :=
  m.inits.isEmpty &&
  checkAllIndicesCovered depth m.cells.length topo &&
  match markInputPorts depth m.inputPorts .empty with
  | none => false
  | some seen0 =>
    match checkCellListDag depth (topoCells depth m topo) seen0 with
    | none => false
    | some seenF => m.outputPorts.all (fun p => bitsAllDefined depth seenF p.bits)

/-- Pure Kahn's topological sort over a `YosysModule`'s cells (used at elaboration time). -/
def computeTopoOrder (m : YosysModule) : List Nat :=
  let n := m.cells.length
  let depth := 15
  let drvTrie : BitTrie (Option Nat) :=
    (List.range n).foldl (fun tr idx =>
      match m.cells[idx]? with
      | none => tr
      | some c =>
        (combCellOutBits c.spec).foldl (fun tr' b =>
          match b with
          | .net nid => if nid < 2 ^ depth then tr'.set none depth nid (some idx) else tr'
          | _ => tr') tr) .empty
  let initIn : Array Nat := Array.replicate n 0
  let initAdj : Array (List Nat) := Array.replicate n []
  let (indeg, adj) := (List.range n).foldl (fun (acc : Array Nat × Array (List Nat)) idx =>
    match m.cells[idx]? with
    | none => acc
    | some c =>
      let deps : List Nat := (combCellInBits c.spec).filterMap fun b =>
        match b with
        | .net nid => drvTrie.getD none depth nid
        | _ => none
      let uniqDeps := deps.eraseDups.filter (· != idx)
      uniqDeps.foldl (fun (ind, ad) u =>
        (ind.set! idx (ind[idx]! + 1), ad.set! u (idx :: ad[u]!))) acc) (initIn, initAdj)
  let q0 := (List.range n).filter fun i => indeg[i]! == 0
  let rec go (fuel : Nat) (q : List Nat) (ind : Array Nat) (acc : List Nat) : List Nat :=
    match fuel, q with
    | 0, _ | _, [] => acc.reverse
    | fuel' + 1, u :: qs =>
      let (ind', qs') := (adj[u]!).foldl (fun (iArr, qList) v =>
        let nv := iArr[v]! - 1
        (iArr.set! v nv, if nv == 0 then v :: qList else qList)) (ind, qs)
      go fuel' qs' ind' (u :: acc)
  go (n + 1) q0 indeg []

/-- Deterministic O(N log N) forward evaluation of a combinational cell list over `BitTrie Bool`. -/
def evalCellListTrie (depth : Nat) : List Cell → BitTrie Bool → BitTrie Bool
  | [], tr => tr
  | c :: cs, tr =>
    let val := evalCombSpecAt (tr.getD false depth) c.spec
    evalCellListTrie depth cs (writeBitsTrie depth tr (combCellOutBits c.spec) val)

def loadPortBitsTrie (depth : Nat) (st : Nat → Bool) : List Bit → BitTrie Bool → BitTrie Bool
  | [], tr => tr
  | .net nid :: bs, tr =>
    loadPortBitsTrie depth st bs (tr.set false depth nid (st nid))
  | _ :: bs, tr => loadPortBitsTrie depth st bs tr

def loadInputPortsTrie (depth : Nat) (st : Nat → Bool) : List Port → BitTrie Bool → BitTrie Bool
  | [], tr => tr
  | p :: ps, tr => loadInputPortsTrie depth st ps (loadPortBitsTrie depth st p.bits tr)

def evalCombDagTrie (depth : Nat) (m : YosysModule) (topo : List Nat) (stIn : Nat → Bool) :
    BitTrie Bool :=
  let tr0 := loadInputPortsTrie depth stIn m.inputPorts .empty
  evalCellListTrie depth (topoCells depth m topo) tr0

/-! ### Correctness Proofs of `checkCombDag` and `evalCombDagTrie` -/

private theorem buildIdxCellTrieAux_get {depth : Nat} (cs : List Cell) :
    ∀ (base : Nat) (tr : BitTrie (Option Cell)) (i : Nat) (hi : i < cs.length),
      base + cs.length ≤ 2 ^ depth →
      (buildIdxCellTrieAux depth base cs tr).getD none depth (base + i) = some cs[i] := by
  induction cs with
  | nil => intro _ _ _ hi _; cases hi
  | cons c cs ih =>
    intro base tr i hi hbound
    simp only [List.length_cons] at hi hbound
    cases i with
    | zero =>
      simp only [buildIdxCellTrieAux, Nat.add_zero, List.getElem_cons_zero]
      have hlt : base < 2 ^ depth := by omega
      simp only [hlt, ↓reduceIte]
      have hpres : ∀ (l : List Cell) (b : Nat) (t : BitTrie (Option Cell)),
          base < b → b + l.length ≤ 2 ^ depth →
          (buildIdxCellTrieAux depth b l t).getD none depth base = t.getD none depth base := by
        intro l; induction l with
        | nil => intro _ _ _ _; rfl
        | cons x xs ihl =>
          intro b t hltb hbd
          simp only [List.length_cons] at hbd
          simp only [buildIdxCellTrieAux, show b < 2 ^ depth by omega, ↓reduceIte]
          rw [ihl (b + 1) _ (by omega) (by omega),
              BitTrie.getD_set_ne none depth t b base (some x) (by omega) hlt (by omega)]
      rw [hpres cs (base + 1) _ (by omega) (by omega), BitTrie.getD_set_self]
    | succ i' =>
      simp only [buildIdxCellTrieAux, List.getElem_cons_succ, show base < 2 ^ depth by omega, ↓reduceIte]
      rw [show base + (i' + 1) = (base + 1) + i' by omega]
      apply ih (base + 1) _ i' (by omega) (by omega)

private theorem buildIdxCellTrieAux_mem {depth : Nat} {cs : List Cell} {base : Nat}
    {tr : BitTrie (Option Cell)} {k : Nat} {c : Cell}
    (h : (buildIdxCellTrieAux depth base cs tr).getD none depth k = some c) :
    c ∈ cs ∨ tr.getD none depth k = some c := by
  induction cs generalizing base tr with
  | nil => right; apply h
  | cons x xs ih =>
    simp only [buildIdxCellTrieAux] at h
    rcases ih h with hxs | htr
    · left; simp [hxs]
    · split at htr
      · rcases BitTrie.getD_set_mem none depth tr base k (some x) (some c) htr with hx | ht
        · simp only [Option.some.injEq] at hx; left; simp [hx]
        · right; apply ht
      · right; apply htr

private theorem buildIdxCellTrie_mem {depth : Nat} {cs : List Cell} {k : Nat} {c : Cell}
    (h : (buildIdxCellTrie depth cs).getD none depth k = some c) :
    c ∈ cs := by
  rcases buildIdxCellTrieAux_mem h with hm | hemp
  · apply hm
  · simp at hemp

private theorem markIdxList_mem {depth : Nat} {is : List Nat} {tr : BitTrie Bool} {k : Nat}
    (hk : k < 2 ^ depth)
    (hget : (markIdxList depth is tr).getD false depth k = true) :
    k ∈ is ∨ tr.getD false depth k = true := by
  induction is generalizing tr with
  | nil => right; apply hget
  | cons i is ih =>
    simp only [markIdxList] at hget
    rcases ih hget with hmem | htr
    · left; simp [hmem]
    · split at htr
      · next hilt =>
        by_cases heq : i = k
        · left; simp [heq]
        · right; rw [BitTrie.getD_set_ne false depth tr i k true hilt hk heq] at htr; apply htr
      · right; apply htr

private theorem checkAllIndicesCovered_mem {depth : Nat} {m : YosysModule} {topo : List Nat}
    (h : checkAllIndicesCovered depth m.cells.length topo = true) :
    ∀ c ∈ m.cells, c ∈ topoCells depth m topo := by
  simp only [checkAllIndicesCovered, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hbound, _⟩, hall⟩ := h
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hseen := hall i (List.mem_range.mpr hi)
  have hmem : i ∈ topo := by
    rcases markIdxList_mem (by omega) hseen with hmem | hemp
    · apply hmem
    · simp at hemp
  simp only [topoCells, List.mem_filterMap]
  refine ⟨i, hmem, ?_⟩
  simpa [buildIdxCellTrie] using buildIdxCellTrieAux_get m.cells 0 .empty i hi (by omega)

private theorem bitsAllDefined_agree {depth : Nat} {seen : BitTrie Bool} {bs : List Bit}
    {st₁ st₂ : Nat → Bool}
    (hdef : bitsAllDefined depth seen bs = true)
    (hagr : ∀ nid, nid < 2 ^ depth → seen.getD false depth nid = true → st₁ nid = st₂ nid) :
    ∀ b ∈ bs, evalBitAt st₁ b = evalBitAt st₂ b := by
  induction bs with
  | nil => intro b hb; cases hb
  | cons b bs ih =>
    cases b with
    | zero =>
      intro x hx; simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · rfl
      · apply ih hdef x hx'
    | one =>
      intro x hx; simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · rfl
      · apply ih hdef x hx'
    | net nid =>
      simp only [bitsAllDefined, Bool.and_eq_true, decide_eq_true_eq] at hdef
      intro x hx; simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · apply hagr nid hdef.1.1 hdef.1.2
      · apply ih hdef.2 x hx'
    | x | z => simp [bitsAllDefined] at hdef

private theorem markUniqueNetBits_props {depth : Nat} {bs : List Bit} {s s' : BitTrie Bool}
    (h : markUniqueNetBits depth bs s = some s') :
    (∀ nid, nid < 2 ^ depth → s.getD false depth nid = true → s'.getD false depth nid = true) ∧
    (∀ nid, nid < 2 ^ depth → s'.getD false depth nid = true →
      s.getD false depth nid = true ∨ Bit.net nid ∈ bs) := by
  induction bs generalizing s with
  | nil =>
    simp only [markUniqueNetBits, Option.some.injEq] at h
    subst h; grind
  | cons b bs ih =>
    cases b with
    | net nid0 =>
      simp only [markUniqueNetBits] at h
      split at h
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        have ⟨hmono, hback⟩ := ih h
        constructor
        · intro nid hlt hs
          apply hmono nid hlt
          by_cases heq : nid0 = nid
          · subst heq; rw [BitTrie.getD_set_self]
          · rw [BitTrie.getD_set_ne false depth s nid0 nid true hcond.1 hlt heq]; apply hs
        · intro nid hlt hs'
          rcases hback nid hlt hs' with hmid | hmem
          · by_cases heq : nid0 = nid
            · right; simp [heq]
            · left; rw [BitTrie.getD_set_ne false depth s nid0 nid true hcond.1 hlt heq] at hmid; apply hmid
          · right; simp [hmem]
      · cases h
    | _ => simp [markUniqueNetBits] at h

private theorem writeBitsTrieAux_props {depth : Nat} {w : Nat} (v : BitVec w) (k : Nat)
    {bs : List Bit} {s s' tr : BitTrie Bool}
    (hmark : markUniqueNetBits depth bs s = some s') :
    (∀ nid, nid < 2 ^ depth → s.getD false depth nid = true →
      (writeBitsTrieAux depth v k bs tr).getD false depth nid = tr.getD false depth nid) ∧
    (∀ j (hj : j < bs.length),
      evalBitAt ((writeBitsTrieAux depth v k bs tr).getD false depth) bs[j] = v.getLsbD (k + j)) := by
  induction bs generalizing s tr k with
  | nil =>
    simp only [markUniqueNetBits, Option.some.injEq] at hmark
    subst hmark
    refine ⟨by intro _ _ _; rfl, by intro j hj; simp at hj⟩
  | cons b bs ih =>
    cases b with
    | net nid0 =>
      simp only [markUniqueNetBits] at hmark
      split at hmark
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        have ⟨hpres, hbits⟩ := ih (k + 1) (tr := tr.set false depth nid0 (v.getLsbD k)) hmark
        constructor
        · intro nid hlt hs
          have hs1 : (s.set false depth nid0 true).getD false depth nid = true := by
            by_cases heq : nid0 = nid
            · subst heq; simp [hcond.2] at hs
            · rw [BitTrie.getD_set_ne false depth s nid0 nid true hcond.1 hlt heq]; apply hs
          have hne : nid0 ≠ nid := by intro heq; subst heq; simp [hcond.2] at hs
          rw [writeBitsTrieAux, hpres nid hlt hs1,
              BitTrie.getD_set_ne false depth tr nid0 nid (v.getLsbD k) hcond.1 hlt hne]
        · intro j hj
          cases j with
          | zero =>
            simp only [writeBitsTrieAux, List.getElem_cons_zero, evalBitAt_net, Nat.add_zero]
            have hself : (s.set false depth nid0 true).getD false depth nid0 = true :=
              BitTrie.getD_set_self false depth s nid0 true
            rw [hpres nid0 hcond.1 hself, BitTrie.getD_set_self]
          | succ j' =>
            simp only [writeBitsTrieAux, List.getElem_cons_succ]
            have hj' : j' < bs.length := by simp at hj; omega
            rw [hbits j' hj', show k + 1 + j' = k + (j' + 1) by omega]
      · cases hmark
    | _ => simp [markUniqueNetBits] at hmark

private theorem writeBitsTrie_eval_eq {depth : Nat} {w : Nat} (v : BitVec w)
    {bs : List Bit} {s s' tr : BitTrie Bool}
    (hlen : bs.length = w)
    (hmark : markUniqueNetBits depth bs s = some s') :
    evalBitsWAt ((writeBitsTrie depth tr bs v).getD false depth) w bs = v := by
  have ⟨_, hbits⟩ := writeBitsTrieAux_props v 0 (tr := tr) hmark
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi, evalBitsWAt_getLsbD]
  have hi' : i < bs.length := by omega
  simp only [hi, decide_true, Bool.true_and, dif_pos hi']
  simpa [writeBitsTrie] using hbits i hi'

private theorem writeBitsTrie_unique_step {depth : Nat} {w : Nat} (v : BitVec w)
    {bs : List Bit} {s s' tr : BitTrie Bool} {st : Nat → Bool}
    (hlen : bs.length = w)
    (hmark : markUniqueNetBits depth bs s = some s')
    (hagr : ∀ nid, nid < 2 ^ depth → s.getD false depth nid = true → tr.getD false depth nid = st nid)
    (hout : evalBitsWAt st w bs = v) :
    ∀ nid, nid < 2 ^ depth → s'.getD false depth nid = true →
      (writeBitsTrie depth tr bs v).getD false depth nid = st nid := by
  have ⟨hpres, hbits⟩ := writeBitsTrieAux_props v 0 (tr := tr) hmark
  have ⟨_, hback⟩ := markUniqueNetBits_props hmark
  intro nid hlt hs'
  rcases hback nid hlt hs' with hs | hmem
  · rw [writeBitsTrie, hpres nid hlt hs, hagr nid hlt hs]
  · obtain ⟨j, hj, hbj⟩ := List.getElem_of_mem hmem
    have h1 := hbits j hj
    rw [hbj] at h1
    simp only [evalBitAt_net, Nat.zero_add] at h1
    have h2 := congrArg (fun bv => bv.getLsbD j) hout
    rw [evalBitsWAt_getLsbD] at h2
    have hjw : j < w := by omega
    simp only [hjw, decide_true, Bool.true_and, dif_pos hj, hbj, evalBitAt_net] at h2
    rw [writeBitsTrie, h1, ← h2]

private theorem evalCellListTrie_preserves {depth : Nat} {cs : List Cell} {s s' tr : BitTrie Bool}
    (h : checkCellListDag depth cs s = some s') :
    ∀ nid, nid < 2 ^ depth → s.getD false depth nid = true →
      (evalCellListTrie depth cs tr).getD false depth nid = tr.getD false depth nid := by
  induction cs generalizing s tr with
  | nil =>
    simp only [checkCellListDag, Option.some.injEq] at h
    subst h; intro _ _ _; rfl
  | cons c cs ih =>
    simp only [checkCellListDag] at h
    split at h
    · cases hm : markUniqueNetBits depth (combCellOutBits c.spec) s with
      | none => rw [hm] at h; cases h
      | some s1 =>
        rw [hm] at h
        intro nid hlt hs
        have hs1 := (markUniqueNetBits_props hm).1 nid hlt hs
        have hstep := (writeBitsTrieAux_props (evalCombSpecAt (tr.getD false depth) c.spec) 0 (tr := tr) hm).1
        simp only [evalCellListTrie]
        rw [ih h nid hlt hs1, writeBitsTrie, hstep nid hlt hs]
    · cases h

private theorem markUniqueNetBits_defined {depth : Nat} :
    ∀ (bs : List Bit) (sA sB : BitTrie Bool),
      markUniqueNetBits depth bs sA = some sB → bitsAllDefined depth sB bs = true
  | [], _, _, _ => rfl
  | .net nid0 :: bs, sA, sB, hmk => by
    simp only [markUniqueNetBits] at hmk
    split at hmk
    · next hc0 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc0
      simp only [bitsAllDefined, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hc0.1, (markUniqueNetBits_props hmk).1 nid0 hc0.1
                (BitTrie.getD_set_self false depth sA nid0 true)⟩,
              markUniqueNetBits_defined bs _ sB hmk⟩
    · cases hmk
  | .zero :: _, _, _, hmk | .one :: _, _, _, hmk | .x :: _, _, _, hmk | .z :: _, _, _, hmk => by
    simp [markUniqueNetBits] at hmk

private theorem evalCellListTrie_valid {depth : Nat} {cs : List Cell} {s s' tr : BitTrie Bool}
    (h : checkCellListDag depth cs s = some s') :
    ∀ c ∈ cs,
      isCombCellSpec c.spec = true ∧
      evalBitsWAt ((evalCellListTrie depth cs tr).getD false depth)
        (combCellOutWidth c.spec) (combCellOutBits c.spec) =
      evalCombSpecAt ((evalCellListTrie depth cs tr).getD false depth) c.spec := by
  induction cs generalizing s tr with
  | nil => intro c hc; cases hc
  | cons c cs ih =>
    simp only [checkCellListDag] at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      cases hm : markUniqueNetBits depth (combCellOutBits c.spec) s with
      | none => rw [hm] at h; cases h
      | some s1 =>
        rw [hm] at h
        let val := evalCombSpecAt (tr.getD false depth) c.spec
        let tr1 := writeBitsTrie depth tr (combCellOutBits c.spec) val
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with hEq | htail
        · rw [hEq]
          refine ⟨hcond.1.1, ?_⟩
          simp only [evalCellListTrie]
          have hpresTail := evalCellListTrie_preserves h (tr := tr1)
          have hpresCell := (writeBitsTrieAux_props val 0 (tr := tr) hm).1
          have hOutDef := markUniqueNetBits_defined (combCellOutBits c.spec) s s1 hm
          have hOutEq : evalBitsWAt ((evalCellListTrie depth cs tr1).getD false depth)
              (combCellOutWidth c.spec) (combCellOutBits c.spec) = val := by
            rw [evalBitsWAt_congr (bitsAllDefined_agree hOutDef hpresTail)]
            apply writeBitsTrie_eval_eq val hcond.1.2 hm
          have hInEq : evalCombSpecAt ((evalCellListTrie depth cs tr1).getD false depth) c.spec = val := by
            apply evalCombSpecAt_congr
            apply bitsAllDefined_agree hcond.2
            intro nid hlt hs
            have hs1 := (markUniqueNetBits_props hm).1 nid hlt hs
            rw [hpresTail nid hlt hs1]
            dsimp only [tr1, writeBitsTrie]
            rw [hpresCell nid hlt hs]
          rw [hOutEq, hInEq]
        · apply ih h c' htail
    · cases h

private theorem evalCellListTrie_unique {depth : Nat} {cs : List Cell} {s s' tr : BitTrie Bool}
    {st : Nat → Bool}
    (h : checkCellListDag depth cs s = some s')
    (hagr : ∀ nid, nid < 2 ^ depth → s.getD false depth nid = true → tr.getD false depth nid = st nid)
    (hcells : ∀ c ∈ cs,
      evalBitsWAt st (combCellOutWidth c.spec) (combCellOutBits c.spec) = evalCombSpecAt st c.spec) :
    ∀ nid, nid < 2 ^ depth → s'.getD false depth nid = true →
      (evalCellListTrie depth cs tr).getD false depth nid = st nid := by
  induction cs generalizing s tr with
  | nil =>
    simp only [checkCellListDag, Option.some.injEq] at h
    subst h; apply hagr
  | cons c cs ih =>
    simp only [checkCellListDag] at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      cases hm : markUniqueNetBits depth (combCellOutBits c.spec) s with
      | none => rw [hm] at h; cases h
      | some s1 =>
        rw [hm] at h
        have hcEq : evalBitsWAt st (combCellOutWidth c.spec) (combCellOutBits c.spec) =
            evalCombSpecAt (tr.getD false depth) c.spec := by
          rw [hcells c (List.mem_cons_self ..)]
          symm
          apply evalCombSpecAt_congr
          apply bitsAllDefined_agree hcond.2 hagr
        have hagr1 := writeBitsTrie_unique_step (evalCombSpecAt (tr.getD false depth) c.spec)
          hcond.1.2 hm hagr hcEq
        simp only [evalCellListTrie]
        apply ih h hagr1 (fun c' hc' => hcells c' (List.mem_cons_of_mem _ hc'))
    · cases h

private theorem loadPortBitsTrie_props {depth : Nat} {st : Nat → Bool} {bs : List Bit}
    {s s' tr : BitTrie Bool}
    (hm : markPortNetBits depth bs s = some s')
    (hagr : ∀ nid, nid < 2 ^ depth → s.getD false depth nid = true → tr.getD false depth nid = st nid) :
    (∀ nid, nid < 2 ^ depth → s'.getD false depth nid = true →
      (loadPortBitsTrie depth st bs tr).getD false depth nid = st nid) ∧
    (∀ nid, nid < 2 ^ depth → s.getD false depth nid = true → s'.getD false depth nid = true) ∧
    bitsAllDefined depth s' bs = true := by
  induction bs generalizing s tr with
  | nil =>
    simp only [markPortNetBits, Option.some.injEq] at hm
    subst hm; refine ⟨hagr, fun _ _ h => h, rfl⟩
  | cons b bs ih =>
    cases b with
    | net nid0 =>
      simp only [markPortNetBits] at hm
      split at hm
      · next hlt0 =>
        have hagr1 : ∀ nid, nid < 2 ^ depth → (s.set false depth nid0 true).getD false depth nid = true →
            (tr.set false depth nid0 (st nid0)).getD false depth nid = st nid := by
          intro nid hlt hs1
          by_cases heq : nid0 = nid
          · subst heq; rw [BitTrie.getD_set_self]
          · rw [BitTrie.getD_set_ne false depth s nid0 nid true hlt0 hlt heq] at hs1
            rw [BitTrie.getD_set_ne false depth tr nid0 nid (st nid0) hlt0 hlt heq]
            apply hagr nid hlt hs1
        have ⟨h1, h2, h3⟩ := ih hm hagr1
        refine ⟨h1, ?_, ?_⟩
        · intro nid hlt hs
          apply h2 nid hlt
          by_cases heq : nid0 = nid
          · subst heq; rw [BitTrie.getD_set_self]
          · rw [BitTrie.getD_set_ne false depth s nid0 nid true hlt0 hlt heq]; apply hs
        · simp only [bitsAllDefined, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨hlt0, h2 nid0 hlt0 (BitTrie.getD_set_self false depth s nid0 true)⟩, h3⟩
      · cases hm
    | zero =>
      have ⟨h1, h2, h3⟩ := ih hm hagr
      refine ⟨h1, h2, h3⟩
    | one =>
      have ⟨h1, h2, h3⟩ := ih hm hagr
      refine ⟨h1, h2, h3⟩
    | x | z => simp [markPortNetBits] at hm

private theorem bitsAllDefined_mono {depth : Nat} {s1 s2 : BitTrie Bool}
    (hmono : ∀ nid, nid < 2 ^ depth → s1.getD false depth nid = true → s2.getD false depth nid = true) :
    ∀ bs, bitsAllDefined depth s1 bs = true → bitsAllDefined depth s2 bs = true
  | [], _ => rfl
  | .zero :: bs, h => bitsAllDefined_mono hmono bs h
  | .one :: bs, h  => bitsAllDefined_mono hmono bs h
  | .net nid :: bs, h => by
    simp only [bitsAllDefined, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨⟨h.1.1, hmono nid h.1.1 h.1.2⟩, bitsAllDefined_mono hmono bs h.2⟩
  | .x :: _, h | .z :: _, h => by simp [bitsAllDefined] at h

private theorem loadInputPortsTrie_props {depth : Nat} {st : Nat → Bool} {ps : List Port}
    {s s' tr : BitTrie Bool}
    (hm : markInputPorts depth ps s = some s')
    (hagr : ∀ nid, nid < 2 ^ depth → s.getD false depth nid = true → tr.getD false depth nid = st nid) :
    (∀ nid, nid < 2 ^ depth → s'.getD false depth nid = true →
      (loadInputPortsTrie depth st ps tr).getD false depth nid = st nid) ∧
    (∀ nid, nid < 2 ^ depth → s.getD false depth nid = true → s'.getD false depth nid = true) ∧
    (∀ p ∈ ps, bitsAllDefined depth s' p.bits = true) := by
  induction ps generalizing s tr with
  | nil =>
    simp only [markInputPorts, Option.some.injEq] at hm
    subst hm; refine ⟨hagr, fun _ _ h => h, fun _ hp => by cases hp⟩
  | cons p ps ih =>
    simp only [markInputPorts] at hm
    cases hp : markPortNetBits depth p.bits s with
    | none => rw [hp] at hm; cases hm
    | some s1 =>
      rw [hp] at hm
      have ⟨hagr1, hmono1, hdef1⟩ := loadPortBitsTrie_props hp hagr
      have ⟨hagr2, hmono2, hdef2⟩ := ih hm hagr1
      refine ⟨hagr2, fun nid hlt hs => hmono2 nid hlt (hmono1 nid hlt hs), ?_⟩
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with hEq | hqt
      · rw [hEq]; apply bitsAllDefined_mono hmono2 p.bits hdef1
      · apply hdef2 q hqt

/-- **Existence Theorem:** For ANY combinational DAG `m` passing `checkCombDag` and ANY
    input net environment `eIn : NetEnv`, evaluating `evalCombDagTrie` at each cycle `t`
    yields a valid `NetEnv` for `m` agreeing with `eIn` on every input port. -/
theorem checkCombDag_eval_valid {depth : Nat} {m : YosysModule} {topo : List Nat}
    (hDag : checkCombDag depth m topo = true) (eIn : NetEnv) :
    let env : NetEnv := fun t nid => (evalCombDagTrie depth m topo (eIn t)).getD false depth nid
    m.valid env ∧
    ∀ p ∈ m.inputPorts, ∀ t, evalBitsW env t p.bits.length p.bits = evalBitsW eIn t p.bits.length p.bits := by
  simp only [checkCombDag, Bool.and_eq_true, List.isEmpty_iff] at hDag
  obtain ⟨⟨hInits, hCov⟩, hRest⟩ := hDag
  cases hIn : markInputPorts depth m.inputPorts .empty with
  | none => rw [hIn] at hRest; cases hRest
  | some seen0 =>
    rw [hIn] at hRest; dsimp only at hRest
    cases hCs : checkCellListDag depth (topoCells depth m topo) seen0 with
    | none => rw [hCs] at hRest; cases hRest
    | some seenF =>
      rw [hCs] at hRest; dsimp only at hRest
      intro env
      constructor
      · refine ⟨by intro p hp; simp [hInits] at hp, ?_⟩
        intro c hc
        have hmem := checkAllIndicesCovered_mem hCov c hc
        have hcomb : isCombCellSpec c.spec = true :=
          (evalCellListTrie_valid hCs (tr := loadInputPortsTrie depth (eIn 0) m.inputPorts .empty) c hmem).1
        rw [cellValid_comb_iff hcomb]
        intro t
        apply (evalCellListTrie_valid hCs (tr := loadInputPortsTrie depth (eIn t) m.inputPorts .empty) c hmem).2
      · intro p hp t
        have ⟨hagr0, _, hdefs0⟩ := loadInputPortsTrie_props hIn (st := eIn t) (tr := .empty)
          (by intro _ _ h; simp at h)
        have hpres := evalCellListTrie_preserves hCs (tr := loadInputPortsTrie depth (eIn t) m.inputPorts .empty)
        rw [evalBitsW_eq_evalBitsWAt, evalBitsW_eq_evalBitsWAt]
        apply evalBitsWAt_congr
        apply bitsAllDefined_agree (hdefs0 p hp)
        intro nid hlt hs0
        simp only [env, evalCombDagTrie]
        rw [hpres nid hlt hs0, hagr0 nid hlt hs0]

/-- **Uniqueness Theorem:** For ANY valid `NetEnv` of a combinational DAG `m` passing
    `checkCombDag`, every output port at every cycle `t` equals `evalCombDagTrie` driven
    by `env t`. -/
theorem checkCombDag_eval_unique {depth : Nat} {m : YosysModule} {topo : List Nat}
    (hDag : checkCombDag depth m topo = true) {env : NetEnv} (hv : m.valid env) :
    ∀ p ∈ m.outputPorts, ∀ t,
      evalBitsW env t p.bits.length p.bits =
      evalBitsWAt ((evalCombDagTrie depth m topo (env t)).getD false depth) p.bits.length p.bits := by
  simp only [checkCombDag, Bool.and_eq_true, List.isEmpty_iff] at hDag
  obtain ⟨⟨_, _⟩, hRest⟩ := hDag
  cases hIn : markInputPorts depth m.inputPorts .empty with
  | none => rw [hIn] at hRest; cases hRest
  | some seen0 =>
    rw [hIn] at hRest; dsimp only at hRest
    cases hCs : checkCellListDag depth (topoCells depth m topo) seen0 with
    | none => rw [hCs] at hRest; cases hRest
    | some seenF =>
      rw [hCs] at hRest; dsimp only at hRest
      simp only [List.all_eq_true] at hRest
      intro p hp t
      have ⟨hagr0, _, _⟩ := loadInputPortsTrie_props hIn (st := env t) (tr := .empty)
        (by intro _ _ h; simp at h)
      have hcells : ∀ c ∈ topoCells depth m topo,
          evalBitsWAt (env t) (combCellOutWidth c.spec) (combCellOutBits c.spec) =
          evalCombSpecAt (env t) c.spec := by
        intro c hc
        have hcomb : isCombCellSpec c.spec = true :=
          (evalCellListTrie_valid hCs (tr := .empty) c hc).1
        simp only [topoCells, List.mem_filterMap] at hc
        obtain ⟨idx, _, hget⟩ := hc
        have hcmem : c ∈ m.cells := buildIdxCellTrie_mem hget
        have hcv := hv.2 c hcmem
        rw [cellValid_comb_iff hcomb] at hcv
        apply hcv t
      have huniq := evalCellListTrie_unique hCs hagr0 hcells
      rw [evalBitsW_eq_evalBitsWAt]
      apply evalBitsWAt_congr
      apply bitsAllDefined_agree (hRest p hp)
      intro nid hlt hsf
      symm
      apply huniq nid hlt hsf

/-! ## 4. Master Combinational `≃_sync` Theorems -/

/-- **Master Theorem 1 (Same Port Bit IDs — standard for RTLIL rewrites):**
    When `m₁` and `m₂` have identical `ports`, both pass `checkCombDag`, and their
    `evalCombDagTrie` outputs agree for every single-cycle net valuation `st : Nat → Bool`,
    then `m₁.toStreamModule ≃_sync m₂.toStreamModule`. -/
theorem combDag_syncEquiv_samePorts {d₁ d₂ : Nat} {m₁ m₂ : YosysModule}
    {topo₁ topo₂ : List Nat}
    (hPorts : m₁.ports = m₂.ports)
    (hDag₁ : checkCombDag d₁ m₁ topo₁ = true)
    (hDag₂ : checkCombDag d₂ m₂ topo₂ = true)
    (hOutEq : ∀ (st : Nat → Bool) (p : Port), p ∈ m₁.outputPorts →
      evalBitsWAt ((evalCombDagTrie d₁ m₁ topo₁ st).getD false d₁) p.bits.length p.bits =
      evalBitsWAt ((evalCombDagTrie d₂ m₂ topo₂ st).getD false d₂) p.bits.length p.bits) :
    m₁.toStreamModule ≃_sync m₂.toStreamModule := by
  have hInP : m₁.inputPorts = m₂.inputPorts := by simp [YosysModule.inputPorts, hPorts]
  have hOutP : m₁.outputPorts = m₂.outputPorts := by simp [YosysModule.outputPorts, hPorts]
  have hSame : m₁.sameInterface m₂ = true := by
    unfold YosysModule.sameInterface; simp [hPorts]
  have hSameSym : m₂.sameInterface m₁ = true := by
    unfold YosysModule.sameInterface; simp [hPorts]
  constructor
  · apply toStreamModule_syncRefines (hIface := hSame)
    intro env₁ hv₁
    have ⟨hv₂, hIn₂⟩ := checkCombDag_eval_valid hDag₂ env₁
    have hUniq₁ := checkCombDag_eval_unique hDag₁ hv₁
    refine ⟨_, hv₂, ?_, ?_⟩
    · rw [← hInP]
      apply List.forall₂_same.mpr
      intro p hp t
      symm
      apply hIn₂ p (by rw [← hInP]; apply hp) t
    · rw [← hOutP]
      apply List.forall₂_same.mpr
      intro p hp t
      rw [hUniq₁ p hp t, hOutEq (env₁ t) p hp]
      symm; apply evalBitsW_eq_evalBitsWAt
  · apply toStreamModule_syncRefines (hIface := hSameSym)
    intro env₂ hv₂
    have ⟨hv₁, hIn₁⟩ := checkCombDag_eval_valid hDag₁ env₂
    have hUniq₂ := checkCombDag_eval_unique hDag₂ hv₂
    refine ⟨_, hv₁, ?_, ?_⟩
    · rw [hInP]
      apply List.forall₂_same.mpr
      intro p hp t
      symm
      apply hIn₁ p (by rw [hInP]; apply hp) t
    · rw [hOutP]
      apply List.forall₂_same.mpr
      intro p hp t
      have hp₁ : p ∈ m₁.outputPorts := by rw [hOutP]; apply hp
      rw [hUniq₂ p hp t, ← hOutEq (env₂ t) p hp₁]
      symm; apply evalBitsW_eq_evalBitsWAt

/-- **Master Theorem 1B (Spec-Mediated Equivalence for Large Combinational Circuits):**
    If two combinational DAGs `m₁`, `m₂` share identical ports, both pass `checkCombDag`,
    and every valid execution of `m₁` and `m₂` satisfies the same input-determined
    mathematical specification `spec`, then `m₁.toStreamModule ≃_sync m₂.toStreamModule`. -/
theorem combDag_syncEquiv_of_valid_spec {d₁ d₂ : Nat} {m₁ m₂ : YosysModule}
    {topo₁ topo₂ : List Nat}
    (spec : (p : Port) → (Nat → Bool) → BitVec p.bits.length)
    (hPorts : m₁.ports = m₂.ports)
    (hDag₁ : checkCombDag d₁ m₁ topo₁ = true)
    (hDag₂ : checkCombDag d₂ m₂ topo₂ = true)
    (hSpecDep : ∀ p ∈ m₁.outputPorts, ∀ st₁ st₂ : Nat → Bool,
      (∀ q ∈ m₁.inputPorts, evalBitsWAt st₁ q.bits.length q.bits = evalBitsWAt st₂ q.bits.length q.bits) →
      spec p st₁ = spec p st₂)
    (hSpec₁ : ∀ env, m₁.valid env → ∀ p ∈ m₁.outputPorts, ∀ t,
      evalBitsW env t p.bits.length p.bits = spec p (env t))
    (hSpec₂ : ∀ env, m₂.valid env → ∀ p ∈ m₁.outputPorts, ∀ t,
      evalBitsW env t p.bits.length p.bits = spec p (env t)) :
    m₁.toStreamModule ≃_sync m₂.toStreamModule := by
  have hInP : m₁.inputPorts = m₂.inputPorts := by simp [YosysModule.inputPorts, hPorts]
  apply combDag_syncEquiv_samePorts hPorts hDag₁ hDag₂
  intro st p hp
  have ⟨hv₁, hIn₁⟩ := checkCombDag_eval_valid hDag₁ (fun _ => st)
  have ⟨hv₂, hIn₂⟩ := checkCombDag_eval_valid hDag₂ (fun _ => st)
  have h1 := hSpec₁ _ hv₁ p hp 0
  have h2 := hSpec₂ _ hv₂ p hp 0
  rw [evalBitsW_eq_evalBitsWAt] at h1 h2
  rw [h1, h2]
  have hEq1 : spec p (fun nid => (evalCombDagTrie d₁ m₁ topo₁ st).getD false d₁ nid) = spec p st := by
    apply hSpecDep p hp
    intro q hq
    have hq1 := hIn₁ q hq 0
    simpa [evalBitsW_eq_evalBitsWAt] using hq1
  have hEq2 : spec p (fun nid => (evalCombDagTrie d₂ m₂ topo₂ st).getD false d₂ nid) = spec p st := by
    apply hSpecDep p hp
    intro q hq
    have hq2 := hIn₂ q (by rw [← hInP]; apply hq) 0
    simpa [evalBitsW_eq_evalBitsWAt] using hq2
  rw [hEq1, hEq2]

/-- Single-bit output equality helper handling dependent `p.bits.length` cleanly. -/
theorem evalBitsW_port_singleton_eq {env : NetEnv} {t : Nat} {p : Port} {b : Bit} {v : Bool}
    (hBits : p.bits = [b]) (hBit : evalBitAt (env t) b = v) :
    evalBitsW env t p.bits.length p.bits = BitVec.ofNat p.bits.length (if v then 1 else 0) := by
  cases p with
  | mk pname pdir pbits =>
    simp only at hBits ⊢
    subst hBits
    rw [evalBitsW_eq_evalBitsWAt]
    cases v <;> simp [evalBitsWAt, evalBitsNatAt, hBit]

/-- Extract `st₁ nid = st₂ nid` whenever `[.net nid]` is the bit-list of some input port of `m`. -/
theorem inputNet_eq_of_anyPort {ps : List Port} {st₁ st₂ : Nat → Bool}
    (hIn : ∀ q ∈ ps, evalBitsWAt st₁ q.bits.length q.bits = evalBitsWAt st₂ q.bits.length q.bits)
    {nid : Nat} (hHas : ps.any (fun q => decide (q.bits = [.net nid])) = true) :
    st₁ nid = st₂ nid := by
  simp only [List.any_eq_true, decide_eq_true_eq] at hHas
  obtain ⟨q, hqMem, hqBits⟩ := hHas
  have heq := hIn q hqMem
  cases q with
  | mk qn qd qb =>
    simp only at hqBits heq
    subst hqBits
    have hg := congrArg (fun v => v.getLsbD 0) heq
    rw [evalBitsWAt_getLsbD, evalBitsWAt_getLsbD] at hg
    simpa using hg

/-- Health check: no `.unknown` cells in `m`. -/
def moduleHasNoUnknownCells (m : YosysModule) : Bool :=
  m.cells.all fun c => match c.spec with | .unknown _ => false | _ => true

/-- Health check: no `.x` or `.z` bits in any port or combinational cell of `m`. -/
def moduleHasNoXZ (m : YosysModule) : Bool :=
  let noXZBits (bs : List Bit) : Bool := bs.all fun b => match b with | .x | .z => false | _ => true
  m.ports.all (fun p => noXZBits p.bits) &&
  m.cells.all fun c => noXZBits (combCellInBits c.spec) && noXZBits (combCellOutBits c.spec)

/-- Elaboration-time evaluator for closed `List Nat` expressions (e.g., `computeTopoOrder m`),
    materializing them into plain kernel-reducible literals with zero kernel overhead. -/
scoped syntax (name := natListEvalTerm) "nat_list_eval% " term : term

open Lean Elab Term Meta in
@[term_elab natListEvalTerm]
def elabNatListEval : TermElab
  | `(nat_list_eval% $t:term), _ => do
    let ty := mkApp (mkConst ``List [levelZero]) (mkConst ``Nat)
    let e ← elabTerm t (some ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let xs ← unsafe evalExpr (List Nat) ty e
    return toExpr xs
  | _, _ => throwUnsupportedSyntax

/-- Canonical cell-name sorting helper (matches Yosys JSON alphabetical export order). -/
def sortCellsByName (cs : List Cell) : List Cell :=
  (cs.toArray.qsort fun c₁ c₂ => c₁.name < c₂.name).toList

/-- Build a 1-bit `$not` cell. -/
def mkNot1 (name : String) (a y : Bit) : Cell :=
  { name := name, spec := .unary .not false 1 1 [a] [y] }

/-- Build a 1-bit `$and` cell. -/
def mkAnd1 (name : String) (a b y : Bit) : Cell :=
  { name := name, spec := .binary .and false false 1 1 1 [a] [b] [y] }

/-- Build a 1-bit `$or` cell. -/
def mkOr1 (name : String) (a b y : Bit) : Cell :=
  { name := name, spec := .binary .or false false 1 1 1 [a] [b] [y] }

/-- Build a 1-bit `$xor` cell. -/
def mkXor1 (name : String) (a b y : Bit) : Cell :=
  { name := name, spec := .binary .xor false false 1 1 1 [a] [b] [y] }

/-- Build a `w`-bit `$mux` cell. -/
def mkMux (name : String) (w : Nat) (a b s y : List Bit) : Cell :=
  { name := name, spec := .mux w a b s y }

/-! ## 5. Exhaustive Kernel Truth-Table Equivalence (`N ≤ 12` Inputs) -/

def loadBitVecInputs (depth : Nat) : List Port → Nat → BitTrie Bool → BitTrie Bool
  | [], _, tr => tr
  | p :: ps, mask, tr =>
    let tr' := match p.bits with
      | [.net nid] => tr.set false depth nid (mask % 2 == 1)
      | _          => tr
    loadBitVecInputs depth ps (mask / 2) tr'

def singleNetDistinctAux (depth : Nat) : List Port → BitTrie Bool → Bool
  | [], _ => true
  | p :: ps, seen =>
    match p.bits with
    | [.net nid] =>
      decide (nid < 2 ^ depth) && !seen.getD false depth nid &&
      singleNetDistinctAux depth ps (seen.set false depth nid true)
    | _ => false

def checkOutputsEqAt (d₁ d₂ : Nat) (m₁ m₂ : YosysModule) (topo₁ topo₂ : List Nat) (mask : Nat) : Bool :=
  let tr₁ := evalCellListTrie d₁ (topoCells d₁ m₁ topo₁) (loadBitVecInputs d₁ m₁.inputPorts mask .empty)
  let tr₂ := evalCellListTrie d₂ (topoCells d₂ m₂ topo₂) (loadBitVecInputs d₂ m₁.inputPorts mask .empty)
  m₁.outputPorts.all fun p =>
    evalBitsWAt (tr₁.getD false d₁) p.bits.length p.bits ==
    evalBitsWAt (tr₂.getD false d₂) p.bits.length p.bits

def checkExhaustiveEq (d₁ d₂ : Nat) (m₁ m₂ : YosysModule) (topo₁ topo₂ : List Nat) : Bool :=
  singleNetDistinctAux d₁ m₁.inputPorts .empty &&
  singleNetDistinctAux d₂ m₁.inputPorts .empty &&
  (List.range (2 ^ m₁.inputPorts.length)).all (checkOutputsEqAt d₁ d₂ m₁ m₂ topo₁ topo₂)

private def packInputMask (st : Nat → Bool) : List Port → Nat
  | [] => 0
  | p :: ps =>
    let b := match p.bits with
      | [.net nid] => if st nid then 1 else 0
      | _          => 0
    b + 2 * packInputMask st ps

private theorem packInputMask_lt (st : Nat → Bool) (ps : List Port) :
    packInputMask st ps < 2 ^ ps.length := by
  induction ps with
  | nil => simp [packInputMask]
  | cons p ps ih =>
    simp only [packInputMask, List.length_cons]
    have hpow : 2 ^ (ps.length + 1) = 2 * 2 ^ ps.length := by grind
    have hb : (match p.bits with | [.net nid] => if st nid then 1 else 0 | _ => 0) ≤ 1 := by
      cases p.bits with
      | nil => simp
      | cons b bs => cases bs <;> [cases b <;> grind; simp]
    omega

private theorem loadBitVecInputs_eq_loadInputPortsTrie (depth : Nat) (st : Nat → Bool)
    (ps : List Port) (tr seen : BitTrie Bool) (hSingle : singleNetDistinctAux depth ps seen = true) :
    loadBitVecInputs depth ps (packInputMask st ps) tr =
    loadInputPortsTrie depth st ps tr := by
  induction ps generalizing tr seen with
  | nil => rfl
  | cons p ps ih =>
    simp only [singleNetDistinctAux] at hSingle
    cases hp : p.bits with
    | nil => simp [hp] at hSingle
    | cons b bs =>
      cases bs with
      | nil =>
        cases b with
        | net nid =>
          simp only [hp, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hSingle
          simp only [loadBitVecInputs, loadInputPortsTrie, loadPortBitsTrie, packInputMask, hp]
          have hmod : (((if st nid then 1 else 0) + 2 * packInputMask st ps) % 2 == 1) = st nid := by
            cases st nid <;> simp <;> omega
          have hdiv : ((if st nid then 1 else 0) + 2 * packInputMask st ps) / 2 = packInputMask st ps := by
            cases st nid <;> simp <;> omega
          rw [hmod, hdiv]
          apply ih _ _ hSingle.2
        | zero | one | x | z => simp [hp] at hSingle
      | cons _ _ => simp [hp] at hSingle

/-- **Master Theorem 2 (Exhaustive Truth-Table Equivalence for Small-Input EPFL Benchmarks):**
    For any combinational circuit with `N` distinct single-bit input ports (`N ≤ 12`, e.g.,
    `ctrl` `N=7`, `dec` `N=8`, `cavlc` `N=10`, `int2float` `N=11`), checking all `2^N`
    vectors in the Lean kernel (`by decide`) proves full unconditional `≃_sync`. -/
theorem combDag_syncEquiv_exhaustive {d₁ d₂ : Nat} {m₁ m₂ : YosysModule}
    {topo₁ topo₂ : List Nat}
    (hPorts : m₁.ports = m₂.ports)
    (hDag₁ : checkCombDag d₁ m₁ topo₁ = true)
    (hDag₂ : checkCombDag d₂ m₂ topo₂ = true)
    (hExh : checkExhaustiveEq d₁ d₂ m₁ m₂ topo₁ topo₂ = true) :
    m₁.toStreamModule ≃_sync m₂.toStreamModule := by
  simp only [checkExhaustiveEq, Bool.and_eq_true, List.all_eq_true] at hExh
  obtain ⟨⟨hDist₁, hDist₂⟩, hAll⟩ := hExh
  have hInP : m₁.inputPorts = m₂.inputPorts := by simp [YosysModule.inputPorts, hPorts]
  apply combDag_syncEquiv_samePorts hPorts hDag₁ hDag₂
  intro st p hp
  have hMask := hAll (packInputMask st m₁.inputPorts) (List.mem_range.mpr (packInputMask_lt st m₁.inputPorts))
  simp only [checkOutputsEqAt, List.all_eq_true, beq_iff_eq] at hMask
  have hpEq := hMask p hp
  have hL₁ := loadBitVecInputs_eq_loadInputPortsTrie d₁ st m₁.inputPorts .empty .empty hDist₁
  have hL₂ := loadBitVecInputs_eq_loadInputPortsTrie d₂ st m₁.inputPorts .empty .empty hDist₂
  simp only [evalCombDagTrie, ← hInP]
  rw [← hL₁, ← hL₂]
  apply hpEq

/-! ## 6. O(log N) Cell-by-Output-Net Index (`OutCellTrie`) for Structural Recognizers -/

private def insertOutCell (depth : Nat) (tr : BitTrie (Option Cell)) (c : Cell) : BitTrie (Option Cell) :=
  match combCellOutBits c.spec with
  | [.net nid] => if nid < 2 ^ depth then tr.set none depth nid (some c) else tr
  | _          => tr

/-- Build an O(log N) lookup trie mapping each single-bit combinational cell's output
    `.net nid` to its `Cell`. -/
def buildOutCellTrie (depth : Nat) (cs : List Cell) : BitTrie (Option Cell) :=
  cs.foldl (insertOutCell depth) .empty

private theorem insertOutCell_mem {depth : Nat} {tr : BitTrie (Option Cell)} {x c : Cell} {nid : Nat}
    (h : (insertOutCell depth tr x).getD none depth nid = some c) :
    x = c ∨ tr.getD none depth nid = some c := by
  unfold insertOutCell at h
  split at h
  · split at h
    · rcases BitTrie.getD_set_mem none depth tr _ nid (some x) (some c) h with hs | ht
      · simp only [Option.some.injEq] at hs; left; apply hs
      · right; apply ht
    · right; apply h
  · right; apply h

/-- Soundness: every `some c` stored in `buildOutCellTrie depth m.cells` belongs to `m.cells`! -/
theorem buildOutCellTrie_mem {depth : Nat} {cs : List Cell} {nid : Nat} {c : Cell}
    (h : (buildOutCellTrie depth cs).getD none depth nid = some c) :
    c ∈ cs := by
  have haux : ∀ (l : List Cell) (tr : BitTrie (Option Cell)),
      (l.foldl (insertOutCell depth) tr).getD none depth nid = some c →
      c ∈ l ∨ tr.getD none depth nid = some c := by
    intro l
    induction l with
    | nil => intro tr hg; right; apply hg
    | cons x xs ih =>
      intro tr hg
      simp only [List.foldl_cons] at hg
      rcases ih _ hg with hxs | htr
      · left; simp [hxs]
      · rcases insertOutCell_mem htr with hx | ht
        · left; simp [hx]
        · right; apply ht
  rcases haux cs .empty h with hmem | hemp
  · apply hmem
  · simp at hemp

theorem outCellTrie_valid {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) {nid : Nat} {c : Cell}
    (h : (buildOutCellTrie depth m.cells).getD none depth nid = some c) :
    cellValid env c :=
  hv.2 c (buildOutCellTrie_mem h)

/-! ### Fast Single-Bit Gate Semantics Extractors (1-bit `$not`, `$and`, `$or`, `$xor`, `$mux`) -/

theorem valid_bit_not {env : NetEnv} {c : Cell} {a y : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .unary .not false 1 1 [a] [y]) (t : Nat) :
    evalBitAt (env t) y = !evalBitAt (env t) a := by
  simp only [cellValid, hsp] at hcv
  have h1 := congrArg (fun v => v.getLsbD 0) (hcv t)
  simp only [evalUnaryOp, evalNot, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq,
             Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_not, evalBitsW_eq_evalBitsWAt,
             evalBitsWAt_getLsbD, List.length_singleton, Nat.zero_lt_one, decide_true,
             Bool.true_and, ↓reduceDIte, List.getElem_cons_zero] at h1
  apply h1

theorem valid_bit_and {env : NetEnv} {c : Cell} {a b y : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .binary .and false false 1 1 1 [a] [b] [y]) (t : Nat) :
    evalBitAt (env t) y = (evalBitAt (env t) a && evalBitAt (env t) b) := by
  simp only [cellValid, hsp] at hcv
  have h1 := congrArg (fun v => v.getLsbD 0) (hcv t)
  simp only [evalBinaryOp, evalAnd, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq,
             Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and, evalBitsW_eq_evalBitsWAt,
             evalBitsWAt_getLsbD, List.length_singleton, Nat.zero_lt_one, decide_true,
             Bool.true_and, ↓reduceDIte, List.getElem_cons_zero] at h1
  apply h1

theorem valid_bit_or {env : NetEnv} {c : Cell} {a b y : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .binary .or false false 1 1 1 [a] [b] [y]) (t : Nat) :
    evalBitAt (env t) y = (evalBitAt (env t) a || evalBitAt (env t) b) := by
  simp only [cellValid, hsp] at hcv
  have h1 := congrArg (fun v => v.getLsbD 0) (hcv t)
  simp only [evalBinaryOp, evalOr, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq,
             Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_or, evalBitsW_eq_evalBitsWAt,
             evalBitsWAt_getLsbD, List.length_singleton, Nat.zero_lt_one, decide_true,
             Bool.true_and, ↓reduceDIte, List.getElem_cons_zero] at h1
  apply h1

theorem valid_bit_xor {env : NetEnv} {c : Cell} {a b y : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .binary .xor false false 1 1 1 [a] [b] [y]) (t : Nat) :
    evalBitAt (env t) y = (evalBitAt (env t) a ^^ evalBitAt (env t) b) := by
  simp only [cellValid, hsp] at hcv
  have h1 := congrArg (fun v => v.getLsbD 0) (hcv t)
  simp only [evalBinaryOp, evalXor, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq,
             Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_xor, evalBitsW_eq_evalBitsWAt,
             evalBitsWAt_getLsbD, List.length_singleton, Nat.zero_lt_one, decide_true,
             Bool.true_and, ↓reduceDIte, List.getElem_cons_zero] at h1
  apply h1

theorem valid_bit_mux {env : NetEnv} {c : Cell} {a b s y : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .mux 1 [a] [b] [s] [y]) (t : Nat) :
    evalBitAt (env t) y = if evalBitAt (env t) s then evalBitAt (env t) b else evalBitAt (env t) a := by
  simp only [cellValid, hsp] at hcv
  have h1 := congrArg (fun v => v.getLsbD 0) (hcv t)
  simp only [evalMux, evalBitsW_eq_evalBitsWAt, evalBitsWAt_getLsbD, List.length_singleton,
             Nat.zero_lt_one, decide_true, Bool.true_and, ↓reduceDIte, List.getElem_cons_zero] at h1
  have hs : (evalBitsWAt (env t) 1 [s] == 1#1) = evalBitAt (env t) s := by
    cases hb : evalBitAt (env t) s <;> simp [evalBitsWAt, evalBitsNatAt, hb]
  rw [hs] at h1
  cases hbs : evalBitAt (env t) s
  · simp only [hbs, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    rw [evalBitsWAt_getLsbD] at h1
    simpa using h1
  · simp only [hbs, ↓reduceIte] at h1 ⊢
    rw [evalBitsWAt_getLsbD] at h1
    simpa using h1

/-- Gate pattern checkers over `OutCellTrie` for O(N log N) verified structural recognizers. -/
def isNotOf (depth : Nat) (tr : BitTrie (Option Cell)) (y a : Bit) : Bool :=
  match y with
  | .net nid =>
    match tr.getD none depth nid with
    | some c => decide (c.spec = .unary .not false 1 1 [a] [.net nid])
    | none   => false
  | _ => false

def isAndOf (depth : Nat) (tr : BitTrie (Option Cell)) (y a b : Bit) : Bool :=
  match y with
  | .net nid =>
    match tr.getD none depth nid with
    | some c => decide (c.spec = .binary .and false false 1 1 1 [a] [b] [.net nid])
    | none   => false
  | _ => false

def isOrOf (depth : Nat) (tr : BitTrie (Option Cell)) (y a b : Bit) : Bool :=
  match y with
  | .net nid =>
    match tr.getD none depth nid with
    | some c => decide (c.spec = .binary .or false false 1 1 1 [a] [b] [.net nid])
    | none   => false
  | _ => false

theorem isNotOf_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) {y a : Bit}
    (h : isNotOf depth (buildOutCellTrie depth m.cells) y a = true) (t : Nat) :
    evalBitAt (env t) y = !evalBitAt (env t) a := by
  cases y with
  | net nid =>
    simp only [isNotOf] at h
    cases hg : (buildOutCellTrie depth m.cells).getD none depth nid with
    | none => simp [hg] at h
    | some c =>
      rw [hg] at h; dsimp only at h
      apply valid_bit_not (outCellTrie_valid hv hg) (decide_eq_true_eq.mp h) t
  | _ => simp [isNotOf] at h

theorem isAndOf_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) {y a b : Bit}
    (h : isAndOf depth (buildOutCellTrie depth m.cells) y a b = true) (t : Nat) :
    evalBitAt (env t) y = (evalBitAt (env t) a && evalBitAt (env t) b) := by
  cases y with
  | net nid =>
    simp only [isAndOf] at h
    cases hg : (buildOutCellTrie depth m.cells).getD none depth nid with
    | none => simp [hg] at h
    | some c =>
      rw [hg] at h; dsimp only at h
      apply valid_bit_and (outCellTrie_valid hv hg) (decide_eq_true_eq.mp h) t
  | _ => simp [isAndOf] at h

theorem isOrOf_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) {y a b : Bit}
    (h : isOrOf depth (buildOutCellTrie depth m.cells) y a b = true) (t : Nat) :
    evalBitAt (env t) y = (evalBitAt (env t) a || evalBitAt (env t) b) := by
  cases y with
  | net nid =>
    simp only [isOrOf] at h
    cases hg : (buildOutCellTrie depth m.cells).getD none depth nid with
    | none => simp [hg] at h
    | some c =>
      rw [hg] at h; dsimp only at h
      apply valid_bit_or (outCellTrie_valid hv hg) (decide_eq_true_eq.mp h) t
  | _ => simp [isOrOf] at h

/-! ## 7. Kernel-Verified Local Cone Evaluator (`evalConeAt`) for Large Netlists -/

/-- Fuel-bounded evaluator of a local combinational sub-DAG (`$not`, `$and`, `$or`, `$xor`, `$mux`)
    driving bit `b`, stopping whenever a boundary bit is pinned in `pin : Bit → Option Bool`. -/
def evalConeAt (depth : Nat) (tr : BitTrie (Option Cell)) (pin : Bit → Option Bool) :
    Nat → Bit → Option Bool
  | _, .zero => some false
  | _, .one  => some true
  | fuel, b  =>
    match pin b with
    | some v => some v
    | none   =>
      match fuel, b with
      | 0, _ => none
      | fuel' + 1, .net nid =>
        match tr.getD none depth nid with
        | none   => none
        | some c =>
          match c.spec with
          | .unary .not false 1 1 [a] [.net nid'] =>
            if nid' == nid then (evalConeAt depth tr pin fuel' a).map (!·) else none
          | .binary .and false false 1 1 1 [a] [b] [.net nid'] =>
            if nid' == nid then
              match evalConeAt depth tr pin fuel' a, evalConeAt depth tr pin fuel' b with
              | some va, some vb => some (va && vb)
              | _, _ => none
            else none
          | .binary .or false false 1 1 1 [a] [b] [.net nid'] =>
            if nid' == nid then
              match evalConeAt depth tr pin fuel' a, evalConeAt depth tr pin fuel' b with
              | some va, some vb => some (va || vb)
              | _, _ => none
            else none
          | .binary .xor false false 1 1 1 [a] [b] [.net nid'] =>
            if nid' == nid then
              match evalConeAt depth tr pin fuel' a, evalConeAt depth tr pin fuel' b with
              | some va, some vb => some (va ^^ vb)
              | _, _ => none
            else none
          | .mux 1 [a] [b] [s] [.net nid'] =>
            if nid' == nid then
              match evalConeAt depth tr pin fuel' a, evalConeAt depth tr pin fuel' b,
                    evalConeAt depth tr pin fuel' s with
              | some va, some vb, some vs => some (if vs then vb else va)
              | _, _, _ => none
            else none
          | _ => none
      | _, _ => none

/-- **Local Cone Soundness (`evalConeAt_sound`):**
    If `evalConeAt` reduces net `b` to `some v` using boundary pins matching `env t`,
    then `evalBitAt (env t) b = v` holds unconditionally for ANY valid execution `env`! -/
theorem evalConeAt_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {pin : Bit → Option Bool}
    (hPin : ∀ b v, pin b = some v → evalBitAt (env t) b = v) :
    ∀ (fuel : Nat) (b : Bit) (v : Bool),
      evalConeAt depth (buildOutCellTrie depth m.cells) pin fuel b = some v →
      evalBitAt (env t) b = v := by
  intro fuel
  induction fuel with
  | zero =>
    intro b v h
    cases b with
    | zero => simp [evalConeAt] at h; simp [h]
    | one  => simp [evalConeAt] at h; simp [h]
    | net nid | x | z =>
      simp only [evalConeAt] at h
      cases hp : pin _ with
      | some w => rw [hp] at h; simp at h; subst h; apply hPin _ _ hp
      | none   => rw [hp] at h; cases h
  | succ fuel' ih =>
    intro b v h
    cases b with
    | zero => simp [evalConeAt] at h; simp [h]
    | one  => simp [evalConeAt] at h; simp [h]
    | x | z =>
      simp only [evalConeAt] at h
      cases hp : pin _ with
      | some w => rw [hp] at h; simp at h; subst h; apply hPin _ _ hp
      | none   => rw [hp] at h; cases h
    | net nid =>
      simp only [evalConeAt] at h
      cases hp : pin (.net nid) with
      | some w => rw [hp] at h; simp at h; subst h; apply hPin _ _ hp
      | none   =>
        rw [hp] at h; dsimp only at h
        cases hg : (buildOutCellTrie depth m.cells).getD none depth nid with
        | none => rw [hg] at h; cases h
        | some c =>
          rw [hg] at h; dsimp only at h
          have hcv := outCellTrie_valid hv hg
          cases hsp : c.spec with
          | unary op aS wA wY a y =>
            rw [hsp] at h
            cases op <;> try (simp at h; done)
            cases aS <;> try (simp at h; done)
            cases wA with
            | zero => simp at h
            | succ wA' =>
              cases wA' with
              | succ _ => simp at h
              | zero =>
                cases wY with
                | zero => simp at h
                | succ wY' =>
                  cases wY' with
                  | succ _ => simp at h
                  | zero =>
                    cases a with
                    | nil => simp at h
                    | cons a0 as =>
                      cases as with
                      | cons _ _ => simp at h
                      | nil =>
                        cases y with
                        | nil => simp at h
                        | cons y0 ys =>
                          cases ys with
                          | cons _ _ => simp at h
                          | nil =>
                            cases y0 with
                            | net nid' =>
                              simp only at h
                              split at h
                              · next hEq =>
                                simp only [beq_iff_eq] at hEq; subst hEq
                                cases ha : evalConeAt depth (buildOutCellTrie depth m.cells) pin fuel' a0 with
                                | none => simp [ha] at h
                                | some va =>
                                  simp only [ha, Option.map_some, Option.some.injEq] at h
                                  rw [valid_bit_not hcv hsp t, ih a0 va ha, h]
                              · cases h
                            | _ => simp at h
          | binary op aS bS wA wB wY a b0 y =>
            rw [hsp] at h
            cases aS <;> try (simp at h; done)
            cases bS <;> try (simp at h; done)
            cases wA with | zero => simp at h | succ wA' =>
            cases wA' with | succ _ => simp at h | zero =>
            cases wB with | zero => simp at h | succ wB' =>
            cases wB' with | succ _ => simp at h | zero =>
            cases wY with | zero => simp at h | succ wY' =>
            cases wY' with | succ _ => simp at h | zero =>
            cases a with | nil => simp at h | cons a0 as =>
            cases as with | cons _ _ => simp at h | nil =>
            cases b0 with | nil => simp at h | cons b1 bs =>
            cases bs with | cons _ _ => simp at h | nil =>
            cases y with | nil => simp at h | cons y0 ys =>
            cases ys with | cons _ _ => simp at h | nil =>
            cases y0 with
            | net nid' =>
              cases op <;> simp only at h
              all_goals
                first
                | cases h
                | (split at h
                   · next hEq =>
                     simp only [beq_iff_eq] at hEq; subst hEq
                     cases ha : evalConeAt depth (buildOutCellTrie depth m.cells) pin fuel' a0 with
                     | none => simp [ha] at h
                     | some va =>
                       cases hb : evalConeAt depth (buildOutCellTrie depth m.cells) pin fuel' b1 with
                       | none => simp [ha, hb] at h
                       | some vb =>
                         simp only [ha, hb, Option.some.injEq] at h
                         first
                         | rw [valid_bit_and hcv hsp t, ih a0 va ha, ih b1 vb hb, h]
                         | rw [valid_bit_or  hcv hsp t, ih a0 va ha, ih b1 vb hb, h]
                         | rw [valid_bit_xor hcv hsp t, ih a0 va ha, ih b1 vb hb, h]
                   · cases h)
            | _ => cases op <;> simp at h
          | mux w a b0 s y =>
            rw [hsp] at h
            cases w with | zero => simp at h | succ w' =>
            cases w' with | succ _ => simp at h | zero =>
            cases a with | nil => simp at h | cons a0 as =>
            cases as with | cons _ _ => simp at h | nil =>
            cases b0 with | nil => simp at h | cons b1 bs =>
            cases bs with | cons _ _ => simp at h | nil =>
            cases s with | nil => simp at h | cons s0 ss =>
            cases ss with | cons _ _ => simp at h | nil =>
            cases y with | nil => simp at h | cons y0 ys =>
            cases ys with | cons _ _ => simp at h | nil =>
            cases y0 with
            | net nid' =>
              simp only at h
              split at h
              · next hEq =>
                simp only [beq_iff_eq] at hEq; subst hEq
                cases ha : evalConeAt depth (buildOutCellTrie depth m.cells) pin fuel' a0 with
                | none => simp [ha] at h
                | some va =>
                  cases hb : evalConeAt depth (buildOutCellTrie depth m.cells) pin fuel' b1 with
                  | none => simp [ha, hb] at h
                  | some vb =>
                    cases hs : evalConeAt depth (buildOutCellTrie depth m.cells) pin fuel' s0 with
                    | none => simp [ha, hb, hs] at h
                    | some vs =>
                      simp only [ha, hb, hs, Option.some.injEq] at h
                      rw [valid_bit_mux hcv hsp t, ih a0 va ha, ih b1 vb hb, ih s0 vs hs, h]
              · cases h
            | _ => simp at h
          | _ => rw [hsp] at h; cases h

/-- Verify a 2-input local cone `y = fn(x₀, x₁)` across all 4 Boolean assignments. -/
def checkCone2 (depth : Nat) (tr : BitTrie (Option Cell)) (fuel : Nat)
    (x₀ x₁ y : Bit) (fn : Bool → Bool → Bool) : Bool :=
  [false, true].all fun v₀ =>
  [false, true].all fun v₁ =>
    let pin : Bit → Option Bool := fun b =>
      if b = x₀ then some v₀ else if b = x₁ then some v₁ else none
    evalConeAt depth tr pin fuel y == some (fn v₀ v₁)

/-- Verify a 3-input local cone `y = fn(x₀, x₁, x₂)` across all 8 Boolean assignments. -/
def checkCone3 (depth : Nat) (tr : BitTrie (Option Cell)) (fuel : Nat)
    (x₀ x₁ x₂ y : Bit) (fn : Bool → Bool → Bool → Bool) : Bool :=
  [false, true].all fun v₀ =>
  [false, true].all fun v₁ =>
  [false, true].all fun v₂ =>
    let pin : Bit → Option Bool := fun b =>
      if b = x₀ then some v₀ else if b = x₁ then some v₁ else if b = x₂ then some v₂ else none
    evalConeAt depth tr pin fuel y == some (fn v₀ v₁ v₂)

/-- Verify a 4-input local cone `y = fn(x₀, x₁, x₂, x₃)` across all 16 Boolean assignments. -/
def checkCone4 (depth : Nat) (tr : BitTrie (Option Cell)) (fuel : Nat)
    (x₀ x₁ x₂ x₃ y : Bit) (fn : Bool → Bool → Bool → Bool → Bool) : Bool :=
  [false, true].all fun v₀ =>
  [false, true].all fun v₁ =>
  [false, true].all fun v₂ =>
  [false, true].all fun v₃ =>
    let pin : Bit → Option Bool := fun b =>
      if b = x₀ then some v₀ else if b = x₁ then some v₁
      else if b = x₂ then some v₂ else if b = x₃ then some v₃ else none
    evalConeAt depth tr pin fuel y == some (fn v₀ v₁ v₂ v₃)

theorem checkCone2_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {fuel : Nat} {x₀ x₁ y : Bit} {fn : Bool → Bool → Bool}
    (h : checkCone2 depth (buildOutCellTrie depth m.cells) fuel x₀ x₁ y fn = true) :
    evalBitAt (env t) y = fn (evalBitAt (env t) x₀) (evalBitAt (env t) x₁) := by
  simp only [checkCone2, List.all_eq_true, beq_iff_eq] at h
  have hEv := h (evalBitAt (env t) x₀) (by cases evalBitAt (env t) x₀ <;> simp)
                (evalBitAt (env t) x₁) (by cases evalBitAt (env t) x₁ <;> simp)
  apply evalConeAt_sound hv t (pin := fun b =>
    if b = x₀ then some (evalBitAt (env t) x₀)
    else if b = x₁ then some (evalBitAt (env t) x₁) else none) _ fuel y _ hEv
  intro b v hp
  split at hp
  · next hEq => simp at hp; rw [hEq, hp]
  · split at hp
    · next hEq => simp at hp; rw [hEq, hp]
    · cases hp

theorem checkCone3_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {fuel : Nat} {x₀ x₁ x₂ y : Bit} {fn : Bool → Bool → Bool → Bool}
    (h : checkCone3 depth (buildOutCellTrie depth m.cells) fuel x₀ x₁ x₂ y fn = true) :
    evalBitAt (env t) y = fn (evalBitAt (env t) x₀) (evalBitAt (env t) x₁) (evalBitAt (env t) x₂) := by
  simp only [checkCone3, List.all_eq_true, beq_iff_eq] at h
  have hEv := h (evalBitAt (env t) x₀) (by cases evalBitAt (env t) x₀ <;> simp)
                (evalBitAt (env t) x₁) (by cases evalBitAt (env t) x₁ <;> simp)
                (evalBitAt (env t) x₂) (by cases evalBitAt (env t) x₂ <;> simp)
  apply evalConeAt_sound hv t (pin := fun b =>
    if b = x₀ then some (evalBitAt (env t) x₀)
    else if b = x₁ then some (evalBitAt (env t) x₁)
    else if b = x₂ then some (evalBitAt (env t) x₂) else none) _ fuel y _ hEv
  intro b v hp
  split at hp
  · next hEq => simp at hp; rw [hEq, hp]
  · split at hp
    · next hEq => simp at hp; rw [hEq, hp]
    · split at hp
      · next hEq => simp at hp; rw [hEq, hp]
      · cases hp

theorem checkCone4_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {fuel : Nat} {x₀ x₁ x₂ x₃ y : Bit}
    {fn : Bool → Bool → Bool → Bool → Bool}
    (h : checkCone4 depth (buildOutCellTrie depth m.cells) fuel x₀ x₁ x₂ x₃ y fn = true) :
    evalBitAt (env t) y =
      fn (evalBitAt (env t) x₀) (evalBitAt (env t) x₁) (evalBitAt (env t) x₂) (evalBitAt (env t) x₃) := by
  simp only [checkCone4, List.all_eq_true, beq_iff_eq] at h
  have hEv := h (evalBitAt (env t) x₀) (by cases evalBitAt (env t) x₀ <;> simp)
                (evalBitAt (env t) x₁) (by cases evalBitAt (env t) x₁ <;> simp)
                (evalBitAt (env t) x₂) (by cases evalBitAt (env t) x₂ <;> simp)
                (evalBitAt (env t) x₃) (by cases evalBitAt (env t) x₃ <;> simp)
  apply evalConeAt_sound hv t (pin := fun b =>
    if b = x₀ then some (evalBitAt (env t) x₀)
    else if b = x₁ then some (evalBitAt (env t) x₁)
    else if b = x₂ then some (evalBitAt (env t) x₂)
    else if b = x₃ then some (evalBitAt (env t) x₃) else none) _ fuel y _ hEv
  intro b v hp
  split at hp
  · next hEq => simp at hp; rw [hEq, hp]
  · split at hp
    · next hEq => simp at hp; rw [hEq, hp]
    · split at hp
      · next hEq => simp at hp; rw [hEq, hp]
      · split at hp
        · next hEq => simp at hp; rw [hEq, hp]
        · cases hp

#print axioms combDag_syncEquiv_samePorts
#print axioms combDag_syncEquiv_exhaustive
#print axioms outCellTrie_valid
#print axioms evalConeAt_sound
#print axioms checkCone2_sound
#print axioms checkCone3_sound
#print axioms checkCone4_sound

end Graphiti.RTLIL.CombLogicOpt
