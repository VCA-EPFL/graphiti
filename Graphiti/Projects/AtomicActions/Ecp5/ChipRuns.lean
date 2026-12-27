/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Blocks
import Graphiti.Projects.AtomicActions.Ecp5.Runs

/-!
# A chip has executions

Without this, a theorem about all executions of a chip could hold because there are none.  A block memory shows a word one cycle after it is asked, so its
outputs can be seen as inputs of the logic, which its state gives (`Chip.opened`).  The rest is the theorem for netlists.
-/

namespace Graphiti.AtomicActions.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json Lowering

def BlockRam.out : BlockRam → List Bit
  | rom _ _ _ _ out | ram _ _ _ _ _ _ _ out => out

/-- What a memory contains, and the word that it shows. -/
abbrev BlockRam.State := (Nat → Nat → Bool) × (Nat → Bool)

def BlockRam.start : BlockRam → State
  | rom init .. | ram init .. => (init, fun _ => false)

def BlockRam.next (s : State) (σ : Nets) : BlockRam → State
  | rom _ _ ce addr _ => (s.1, if σ.bit ce then s.1 (evalBitsNat (fun _ => σ) 0 addr) else s.2)
  | ram _ _ ce we lanes addr di _ => (fun a k => if σ.bit ce ∧ σ.bit we ∧ σ.bit (lanes.getD (k / 9) .zero) ∧ evalBitsNat (fun _ => σ) 0 addr = a
      then σ.bit (di.getD k .zero) else s.1 a k, if σ.bit ce then s.1 (evalBitsNat (fun _ => σ) 0 addr) else s.2)

theorem number_now {env : NetEnv} {t : Nat} {l : List Bit} : evalBitsNat (fun _ => env t) 0 l = evalBitsNat env t l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [evalBitsNat, ih]; cases b <;> rfl

theorem bit_now {env : NetEnv} {t : Nat} {b : Bit} : Nets.bit (env t) b = evalBit env t b := by cases b <;> rfl

theorem BlockRam.holds {b : BlockRam} {env : NetEnv} {s : Nat → State} (h₀ : s 0 = b.start) (step : ∀ t, s (t + 1) = b.next (s t) (env t))
    (shows : ∀ t, ∀ k < b.out.length, evalBit env t (b.out.getD k .zero) = (s t).2 k) : b.Holds env := by
  cases b with
  | rom init clk ce addr out =>
    have same : ∀ t, (s t).1 = init := fun t => by induction t <;> simp_all [start, next]
    intro t k hk
    have h := shows (t + 1) k hk
    rw [step] at h
    simp only [BlockRam.out] at h shows hk
    simp only [h, next, bit_now, number_now, same, shows t k hk]
    split <;> rfl
  | ram init clk ce we lanes addr di out =>
    refine ⟨fun t => (s t).1, by simp [h₀, start], fun t => ⟨fun a k _ => by simp only [step, next, bit_now, number_now], fun k hk => ?_⟩⟩
    have h := shows (t + 1) k hk
    rw [step] at h
    simp only [BlockRam.out] at h shows hk
    simp only [h, next, bit_now, number_now, shows t k hk]
    split <;> rfl

/-- `Netlist.runs` compares each two registers.  This goes once through them. -/
def Netlist.quick (m : Netlist) : Bool :=
  let now := (nowAt m.rtlil (fun _ _ _ => 0) (fun _ _ _ => 0) 0).map Driver.shape
  m.cells.all Cell.whole && m.rtlil.cells.all (supported ·.spec) &&
  (pass 0 (m.rtlil.regs.map fun r => ⟨r.w, r.out, []⟩)).elim false (fun regs => (pass (mark regs (m.rtlil.inits.map (.net ·.1))) now).isSome) &&
  (claim 0 (m.rtlil.inits.map (.net ·.1))).isSome

theorem Netlist.runs_of_quick {m : Netlist} (h : m.quick = true) : m.runs = true := by
  simp only [quick, runs, YosysModule.onePass, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨whole, known⟩, once⟩, distinct⟩ := h
  obtain ⟨last, h⟩ := Option.isSome_iff_exists.mp distinct
  have := (claim_spec h).2.2.2
  refine ⟨whole, ⟨known, once⟩, pairwiseB_iff.mpr ?_⟩
  rw [List.Nodup, List.pairwise_map] at this
  exact this.imp (by simp)

/-- The wires that a part reads in the cycle in which it drives the second ones.  A register drives nothing in that sense. -/
def Cell.now : Cell → List Bit × List Bit
  | .lut4 _ a b c d z => ([a, b, c, d], [z])
  | .pfumx a b c z | .l6mux21 a b c z => ([a, b, c], [z])
  | .ccu2c _ _ cin a b c d a' b' c' d' s s' cout => ([cin, a, b, c, d, a', b', c', d'], [s, s', cout])
  | .ff .. => ([], [])
  | .dpr16x4 _ _ _ _ _ rad out => (rad, out)

def Cell.uses (m : Nat) (c : Cell) : Bool := c.now.1.any fun b => (netOf b).elim false m.testBit

/-- The wires `m`, and all that depend on them, for a list in dependency order. -/
def affected (m : Nat) : List Cell → Nat
  | [] => m
  | c :: l => now! (if c.uses m then mark m c.now.2 else m) (affected · l)

/-- `new` in the middle of a list in dependency order: after all that does not depend on the wires `m`. -/
def putIn (m : Nat) (new l : List Cell) : List Cell :=
  now! (affected m l) fun m => l.filter (!·.uses m) ++ (new ++ l.filter (·.uses m))

theorem mem_putIn {m : Nat} {new l : List Cell} {c : Cell} : c ∈ putIn m new l ↔ c ∈ l ++ new := by
  simp only [putIn, now!_eq, List.mem_append, List.mem_filter]
  cases c.uses (affected m l) <;> grind

namespace Chip

/-- Names for the outputs of the memories. -/
def slots (l : List BlockRam) : List String := (List.range l.length).map fun i => "block " ++ toString i

/-- The logic, with the outputs of the memories as inputs. -/
def opened (c : Chip) : Netlist := { c.logic with ports := c.logic.ports ++ List.zipWith (fun n b => ⟨n, .input, b.out⟩) (slots c.blocks) c.blocks }

/-- The same chip, if the list has the same parts. -/
def inOrder (c : Chip) (cells : List Cell) : Chip := { c with logic := { c.logic with cells } }

/-- No loop in the logic, and no wire that is driven twice. -/
def runs (c : Chip) : Bool := c.opened.quick && decide (slots c.blocks).Nodup && c.logic.ports.all (·.name ∉ (slots c.blocks))

/-- **There are executions**, for all that is around the chip: `e` is its state, `out e` are the inputs that it gives in a cycle. -/
theorem reactive {c : Chip} {cells : List Cell} (all : ∀ x ∈ c.logic.cells, x ∈ cells) (h : (c.inOrder cells).runs = true) {E : Type} (e₀ : E) (out : E → String → (w : Nat) → BitVec w) (next : E → Nets → E) :
    ∃ (env : NetEnv) (e : Nat → E), c.valid env ∧ e 0 = e₀ ∧ (∀ t, e (t + 1) = next (e t) (env t)) ∧
      ∀ p ∈ c.logic.ports, p.direction = .input → ∀ t, evalBitsW env t p.bits.length p.bits = out (e t) p.name p.bits.length := by
  simp only [runs, inOrder, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨run, nodup⟩, other⟩ := h
  replace nodup := of_decide_eq_true nodup
  obtain ⟨react, valid⟩ := Netlist.reactive (Netlist.runs_of_quick run)
  have len : (slots c.blocks).length = c.blocks.length := by simp [slots]
  obtain ⟨env, e, hv, h₀, step, inp⟩ := react (E := E × (Nat → BlockRam.State)) (e₀, fun i => (c.blocks.getD i default).start)
    (fun e n w => if n ∈ (slots c.blocks) then BitVec.ofFnLE fun k : Fin w => (e.2 ((slots c.blocks).idxOf n)).2 k else out e.1 n w)
    fun e σ => (next e.1 σ, fun i => (c.blocks.getD i default).next (e.2 i) σ)
  refine ⟨env, fun t => (e t).1, ⟨fun x hx => valid env hv x (all x hx), fun b hb => ?_⟩, by simp [h₀], fun t => by simp [step], fun p hp hd t => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have get : c.blocks.getD i default = c.blocks[i] := by simp [hi]
    refine BlockRam.holds (s := fun t => (e t).2 i) (by simp [h₀, hi]) (fun t => by simp [step, hi]) fun t k hk => ?_
    have := inp ⟨(slots c.blocks)[i], .input, c.blocks[i].out⟩ (List.mem_filter.mpr ⟨List.mem_append_right _
      (List.mem_iff_getElem.mpr ⟨i, by simp [len, hi], by simp⟩), rfl⟩) t
    have := congrArg (BitVec.getLsbD · k) this
    simpa only [word_getLsbD, ← evalBit_eq_bit, List.getElem_mem, if_true, nodup.idxOf_getElem, BitVec.getLsbD_ofFnLE, hk, dite_true] using this
  · have := inp p (List.mem_filter.mpr ⟨List.mem_append_left _ hp, by simp [hd]⟩) t
    rwa [if_neg (of_decide_eq_true (other p hp))] at this

end Chip

end Graphiti.AtomicActions.Ecp5

#print axioms Graphiti.AtomicActions.Ecp5.Chip.reactive
