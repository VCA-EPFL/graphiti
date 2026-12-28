/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Mathlib.Logic.Function.Basic
public import Graphiti.Projects.CFG.Semantics.Value

/-!
# Memory

A byte-addressed memory made of separate blocks, following `common/Memory.v` and `common/Memdata.v` of CompCert.  It is
little-endian and has no permissions: an address is valid if it lies in the bounds of its block, and freeing a block
empties its bounds.
-/

@[expose] public section

namespace Graphiti.CFG

namespace MemoryChunk

def size : MemoryChunk → Nat
  | .Mbool | .Mint8signed | .Mint8unsigned => 1
  | .Mint16signed | .Mint16unsigned => 2
  | .Mint32 | .Mfloat32 | .Many32 => 4
  | .Mint64 | .Mfloat64 | .Many64 => 8

def align : MemoryChunk → Nat
  | .Many64 => 4
  | c => c.size

end MemoryChunk

/-- One byte of memory.  `fragment v n` is byte `n` of a value `v` that has no representation as bytes. -/
inductive MemVal where
| undef
| byte (b : BitVec 8)
| fragment (v : Val) (n : Nat)
deriving Repr, DecidableEq, Inhabited

namespace MemVal

/-- The `n` lowest bytes of `b`. -/
def ofBits {w} (n : Nat) (b : BitVec w) : List MemVal :=
  (List.range n).map fun i => .byte ((b >>> (8 * i)).truncate 8)

def fragments (n : Nat) (v : Val) : List MemVal := (List.range n).map (.fragment v)

/-- `encode_val` -/
def encode (chunk : MemoryChunk) (v : Val) : List MemVal :=
  match v, chunk with
  | v, .Many32 | v, .Many64 | v@(.ptr ..), .Mint64 => fragments chunk.size v
  | .int n, .Mbool | .int n, .Mint8signed | .int n, .Mint8unsigned | .int n, .Mint16signed | .int n, .Mint16unsigned
  | .int n, .Mint32 => ofBits chunk.size n
  | .long n, .Mint64 => ofBits chunk.size n
  | .single b, .Mfloat32 => ofBits chunk.size b.toBitVec
  | .float b, .Mfloat64 => ofBits chunk.size b.toBitVec
  | _, _ => .replicate chunk.size .undef

/-- The little-endian number that is stored in some bytes. -/
def toNat? : List MemVal → Option Nat
  | [] => some 0
  | .byte b :: l => (toNat? l).map (b.toNat + 256 * ·)
  | _ => none

def ofFragments? : List MemVal → Option Val
  | l@(.fragment v _ :: _) => if l = fragments l.length v then some v else none
  | _ => none

/-- `decode_val` -/
def decode (chunk : MemoryChunk) (l : List MemVal) : Val :=
  match toNat? l with
  | some n =>
    match chunk with
    | .Mbool | .Mint8unsigned => .int ((BitVec.ofNat 8 n).zeroExtend 32)
    | .Mint8signed => .int ((BitVec.ofNat 8 n).signExtend 32)
    | .Mint16unsigned => .int ((BitVec.ofNat 16 n).zeroExtend 32)
    | .Mint16signed => .int ((BitVec.ofNat 16 n).signExtend 32)
    | .Mint32 => .int (.ofNat 32 n)
    | .Mint64 => .long (.ofNat 64 n)
    | .Mfloat32 => .single (.ofNat n)
    | .Mfloat64 => .float (.ofNat n)
    | .Many32 | .Many64 => .undef
  | none =>
    match chunk with
    | .Mint64 | .Many32 | .Many64 => (ofFragments? l).getD .undef
    | _ => .undef

@[simp, grind =] theorem length_encode (chunk : MemoryChunk) (v : Val) : (encode chunk v).length = chunk.size := by
  unfold encode; split <;> simp [fragments, ofBits]

end MemVal

structure Mem where
  nextBlock : Block := 0
  /-- The bounds `[lo, hi)` of a block. -/
  bounds : Block → Int × Int := fun _ => (0, 0)
  contents : Block → Int → MemVal := fun _ _ => .undef
deriving Inhabited

namespace Mem

def valid (m : Mem) (b : Block) (ofs : Int) : Bool := (m.bounds b).1 ≤ ofs ∧ ofs < (m.bounds b).2

/-- `Mem.valid_access` -/
def validAccess (m : Mem) (chunk : MemoryChunk) (b : Block) (ofs : Int) : Prop :=
  (m.bounds b).1 ≤ ofs ∧ ofs + chunk.size ≤ (m.bounds b).2 ∧ (chunk.align : Int) ∣ ofs

instance {m chunk b ofs} : Decidable (validAccess m chunk b ofs) := by unfold validAccess; infer_instance

def load (m : Mem) (chunk : MemoryChunk) (b : Block) (ofs : Int) : Option Val :=
  if m.validAccess chunk b ofs then
    some (MemVal.decode chunk ((List.range chunk.size).map fun i : Nat => m.contents b (ofs + i)))
  else none

def store (m : Mem) (chunk : MemoryChunk) (b : Block) (ofs : Int) (v : Val) : Option Mem :=
  if m.validAccess chunk b ofs then
    some { m with contents := fun b' ofs' =>
      if b' = b ∧ ofs ≤ ofs' ∧ ofs' < ofs + chunk.size then
        (MemVal.encode chunk v)[(ofs' - ofs).toNat]?.getD .undef
      else m.contents b' ofs' }
  else none

def loadv (m : Mem) (chunk : MemoryChunk) : Val → Option Val
  | .ptr b ofs => m.load chunk b ofs.toNat
  | _ => none

def storev (m : Mem) (chunk : MemoryChunk) (a v : Val) : Option Mem :=
  match a with
  | .ptr b ofs => m.store chunk b ofs.toNat v
  | _ => none

def alloc (m : Mem) (lo hi : Int) : Mem × Block :=
  ({ nextBlock := m.nextBlock + 1
     bounds := _root_.Function.update m.bounds m.nextBlock (lo, hi)
     contents := _root_.Function.update m.contents m.nextBlock fun _ => .undef }, m.nextBlock)

/-- Free all of a block. -/
def free (m : Mem) (b : Block) : Mem := { m with bounds := _root_.Function.update m.bounds b (0, 0) }

/-- `Mem.load_store_same`, up to the encoding of values. -/
theorem load_store_same {m m' : Mem} {chunk b ofs v} (h : m.store chunk b ofs v = some m') :
    m'.load chunk b ofs = some (MemVal.decode chunk (MemVal.encode chunk v)) := by
  simp only [store, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨hv, rfl⟩ := h
  simp only [load, validAccess] at hv ⊢
  rw [if_pos hv]
  congr 2
  apply List.ext_getElem <;> grind

/-- `Mem.load_store_other` -/
theorem load_store_other {m m' : Mem} {chunk b ofs v chunk' b' ofs'} (h : m.store chunk b ofs v = some m')
    (hd : b' ≠ b ∨ ofs' + chunk'.size ≤ ofs ∨ ofs + chunk.size ≤ ofs') :
    m'.load chunk' b' ofs' = m.load chunk' b' ofs' := by
  simp only [store, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨hv, rfl⟩ := h
  simp only [load, validAccess]
  congr 3
  simp only [List.map_inj_left, List.mem_range]
  grind

end Mem

end Graphiti.CFG
