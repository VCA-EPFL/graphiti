/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Todos
import Graphiti.Projects.AtomicActions.Lowering.Line
import Graphiti.Projects.AtomicActions.Lowering.Slots

/-!
# A circuit for a port to a memory

Three queues: `out`, one request that is not sent yet; `due`, a note for each of the three
answers to come; `kept`, two answers.  A request goes out in the cycle in which it comes, and
only waits in `out` if the memory does not take it.  "There is room for a request" is a register:
the rules that send one know it at the start of the cycle.

Where the answers go differs, so the circuit has parameters.  `note` says what to note about a
request, in `t` bits.  An answer is kept with the first `m` bits of its note, and it is dropped
if `drops` is set and a bit of the note is 1.
- For instructions, the note is the address with the two `tags` of the program counter, kept with
  the word: `t = m = 34`.
- For data, the note is the two bits "this is a store" and "this is for a device", whose answer is
  dropped: `t = 2`, `m = 0`.
-/

namespace Graphiti.AtomicActions.Rv32.Loader

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering

structure Wires (q m : Nat) where
  (sendValid : BitVec 1) (sendReady : BitVec 1) (sendData : BitVec q)
  (reqValid : BitVec 1) (reqReady : BitVec 1) (reqData : BitVec q)
  (respValid : BitVec 1) (respReady : BitVec 1) (respData : Word)
  (recvValid : BitVec 1) (recvReady : BitVec 1) (recvData : BitVec (32 + m))

variable {Q A : Type} {keep : Q → Option Word} {n : String} {view : Word × Word → A} {q t m : Nat}
  {note : BitVec q → BitVec t} {dq : BitVec q → Q} {da : BitVec (32 + m) → A}

def pins (n : String) (dq : BitVec q → Q) (da : BitVec (32 + m) → A) : Pinout (Wires q m) where
  ports := [("clk", .input, 1), ("send_valid", .input, 1), ("send_ready", .output, 1),
    ("send_data", .input, q), ("req_valid", .output, 1), ("req_ready", .input, 1),
    ("req_data", .output, q), ("resp_valid", .input, 1), ("resp_ready", .output, 1),
    ("resp_data", .input, 32), ("recv_valid", .output, 1), ("recv_ready", .input, 1),
    ("recv_data", .output, 32 + m)]
  clock := "clk"
  read r := ⟨r "send_valid" 1, r "send_ready" 1, r "send_data" q, r "req_valid" 1, r "req_ready" 1,
    r "req_data" q, r "resp_valid" 1, r "resp_ready" 1, r "resp_data" 32, r "recv_valid" 1,
    r "recv_ready" 1, r "recv_data" (32 + m)⟩
  ins := [⟨port n "send", Q, Wires.sendValid, Wires.sendReady, fun v => dq v.sendData⟩,
    ⟨port n "resp", Word, Wires.respValid, Wires.respReady, Wires.respData⟩]
  outs := [⟨port n "req", Q, Wires.reqValid, Wires.reqReady, fun v => dq v.reqData⟩,
    ⟨port n "recv", A, Wires.recvValid, Wires.recvReady, fun v => da v.recvData⟩]

theorem pins_fit : (pins n dq da).Fits (loader keep view n) :=
  ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

abbrev order (n : String) : List (PortRef String) :=
  [.out (port n "recv"), .inp (port n "resp"), .inp (port n "send"), .out (port n "req")]

structure Regs (q t m : Nat) where
  out : List (BitVec q) := []
  due : List (BitVec t) := []
  kept : List (BitVec (32 + m)) := []

/-- What the bits of `due` and `kept` stand for. -/
structure Reads (keep : Q → Option Word) (dq : BitVec q → Q) (da : BitVec (32 + m) → A)
    (view : Word × Word → A) (note : BitVec q → BitVec t) (drops : Bool)
    (D : Option Word → BitVec t → Prop) (K : Word × Word → BitVec (32 + m) → Prop) : Prop where
  asks : ∀ x, D (keep (dq x)) (note x)
  keeps : ∀ {d b}, D d b → d.isSome = !(drops && b != 0#t)
  word : ∀ {a b} w, D (some a) b → K (a, w) (w ++ b.extractLsb' 0 m)
  shows : ∀ {x b}, K x b → da b = view x

/-- The requests to send, with the new one. -/
def Regs.sent (r : Regs q t m) (v : Wires q m) : List (BitVec q) :=
  r.out ++ if v.sendValid = 1#1 ∧ v.sendReady = 1#1 then [v.sendData] else []

def machine (m : Nat) (note : BitVec q → BitVec t) (drops : Bool) : Machine (Wires q m) (Regs q t m) where
  start r := r = {}
  wires r v := v.reqValid = .ofBool (decide (0 < (r.sent v).length)) ∧
    (∀ x, (r.sent v)[0]? = some x → v.reqData = x) ∧
    v.recvValid = .ofBool (decide (0 < r.kept.length)) ∧
    (∀ x, r.kept[0]? = some x → v.recvData = x) ∧
    (v.respReady = 1#1 → 0 < r.due.length)
  next r v := {
    out := if v.reqReady = 1#1 then (r.sent v).tail else r.sent v
    due := (if v.respValid = 1#1 ∧ v.respReady = 1#1 then r.due.tail else r.due) ++
      if v.sendValid = 1#1 ∧ v.sendReady = 1#1 then [note v.sendData] else []
    kept := (if v.recvReady = 1#1 then r.kept.tail else r.kept) ++
      if v.respValid = 1#1 ∧ v.respReady = 1#1 then
        (r.due.head?.filter fun b => !(drops && b != 0#t)).toList.map
          fun b => v.respData ++ b.extractLsb' 0 m
      else [] }

structure Rel (dq : BitVec q → Q) (D : Option Word → BitVec t → Prop)
    (K : Word × Word → BitVec (32 + m) → Prop) (r : Regs q t m) (s : LoadBuffer Q) : Prop where
  out : s.out = r.out.map dq
  due : List.Forall₂ D s.due r.due
  kept : List.Forall₂ K s.kept r.kept

section

variable {drops : Bool} {D : Option Word → BitVec t → Prop}
  {K : Word × Word → BitVec (32 + m) → Prop} {r : Regs q t m} {v : Wires q m} {s : LoadBuffer Q}

/-- The calls of each method, one after the other. -/
theorem does_req (hr : Rel dq D K r s) (h₁ : v.reqValid = .ofBool (decide (0 < r.out.length)))
    (h₂ : ∀ x, r.out[0]? = some x → v.reqData = x) : ∃ s', (loader keep view n).evFires
      (Offer.shown ⟨v.reqValid, v.reqReady, .out (port n "req") ⟨_, dq v.reqData⟩⟩) s s' ∧
      Rel dq D K { r with out := if v.reqReady = 1#1 then r.out.tail else r.out } s' := by
  obtain ⟨out, due, kept⟩ := r
  obtain ⟨sout, sdue, skept⟩ := s
  obtain ⟨rfl, hd, hk⟩ := hr
  cases out <;> by_cases h : v.reqReady = 1#1 <;> simp_all [Offer.shown, LoadBuffer.Send]
  all_goals exact ⟨rfl, hd, hk⟩

theorem does_recv (hr : Rel dq D K r s) (hw : ∀ {x b}, K x b → da b = view x)
    (h₁ : v.recvValid = .ofBool (decide (0 < r.kept.length)))
    (h₂ : ∀ x, r.kept[0]? = some x → v.recvData = x) : ∃ s', (loader keep view n).evFires
      (Offer.shown ⟨v.recvValid, v.recvReady, .out (port n "recv") ⟨_, da v.recvData⟩⟩) s s' ∧
      Rel dq D K { r with kept := if v.recvReady = 1#1 then r.kept.tail else r.kept } s' := by
  obtain ⟨out, due, kept⟩ := r
  obtain ⟨sout, sdue, skept⟩ := s
  obtain ⟨rfl, hd, hk⟩ := hr
  cases hk <;> by_cases h : v.recvReady = 1#1 <;> simp_all [Offer.shown]
  · exact ⟨rfl, hd, .nil⟩
  · exact ⟨rfl, hd, .nil⟩
  · rename_i a _ _ _ ha hl
    exact ⟨⟨a.1, a.2, hw _ _ ha, rfl⟩, rfl, hd, hl⟩
  · exact ⟨rfl, hd, .cons ‹_› ‹_›⟩

theorem does_resp (hr : Rel dq D K r s) (h : Reads keep dq da view note drops D K)
    (h₁ : v.respReady = 1#1 → 0 < r.due.length) : ∃ s', (loader keep view n).evFires
      (Offer.shown ⟨v.respReady, v.respValid, .inp (port n "resp") ⟨_, v.respData⟩⟩) s s' ∧
      Rel dq D K { r with
        due := if v.respValid = 1#1 ∧ v.respReady = 1#1 then r.due.tail else r.due
        kept := r.kept ++ if v.respValid = 1#1 ∧ v.respReady = 1#1 then
          (r.due.head?.filter fun b => !(drops && b != 0#t)).toList.map
            fun b => v.respData ++ b.extractLsb' 0 m
          else [] } s' := by
  obtain ⟨out, due, kept⟩ := r
  obtain ⟨sout, sdue, skept⟩ := s
  obtain ⟨rfl, hd, hk⟩ := hr
  cases hd <;> by_cases hv : v.respValid = 1#1 <;> by_cases hr : v.respReady = 1#1 <;>
    simp_all [Offer.shown]
  · exact ⟨rfl, .nil, hk⟩
  · exact ⟨rfl, .nil, hk⟩
  · rename_i d b _ _ hd' hl
    refine ⟨rfl, hl, List.rel_append hk ?_⟩
    have := h.keeps hd'
    cases d <;> simp_all [Option.filter]
    exact h.word _ hd'
  all_goals exact ⟨rfl, .cons ‹_› ‹_›, hk⟩

theorem does_send (hr : Rel dq D K r s) (h : ∀ x, D (keep (dq x)) (note x)) :
    ∃ s', (loader keep view n).evFires
      (Offer.shown ⟨v.sendReady, v.sendValid, .inp (port n "send") ⟨_, dq v.sendData⟩⟩) s s' ∧
      Rel dq D K { r with
        out := r.sent v
        due := r.due ++ if v.sendValid = 1#1 ∧ v.sendReady = 1#1 then [note v.sendData] else [] } s' := by
  obtain ⟨out, due, kept⟩ := r
  obtain ⟨sout, sdue, skept⟩ := s
  obtain ⟨rfl, hd, hk⟩ := hr
  by_cases hv : v.sendValid = 1#1 <;> by_cases hr : v.sendReady = 1#1 <;>
    simp [Offer.shown, hv, hr, LoadBuffer.ask, Regs.sent]
  · exact ⟨by simp, List.rel_append hd (.cons (h _) .nil), hk⟩
  all_goals exact ⟨rfl, hd, hk⟩

end

theorem machine_obeys {drops D K} (h : Reads keep dq da view note drops D K) :
    (machine m note drops).Obeys (loader keep view n) (.line (order n)) (pins n dq da)
      (Rel dq D K) :=
  .of_line (fun v => [⟨v.recvValid, v.recvReady, .out (port n "recv") ⟨_, da v.recvData⟩⟩,
      ⟨v.respReady, v.respValid, .inp (port n "resp") ⟨_, v.respData⟩⟩,
      ⟨v.sendReady, v.sendValid, .inp (port n "send") ⟨_, dq v.sendData⟩⟩,
      ⟨v.reqValid, v.reqReady, .out (port n "req") ⟨_, dq v.reqData⟩⟩])
    (fun _ => rfl) (by simp)
    (fun _ => (List.perm_append_comm (l₁ := [_, _, _]) (l₂ := [_])).trans
      (((List.Perm.swap _ _ _).cons _).cons _))
    ((List.perm_append_comm (l₁ := [_, _, _]) (l₂ := [_])).trans
      (((List.Perm.swap _ _ _).cons _).cons _)).symm
    (fun r (hr : r = {}) => ⟨{}, rfl, by subst hr; exact ⟨rfl, .nil, .nil⟩⟩) (by
      rintro r v s ⟨h₁, h₂, h₃, h₄, h₅⟩ hr
      obtain ⟨s₁, f₁, hr⟩ := does_recv (n := n) (keep := keep) hr h.shows h₃ h₄
      obtain ⟨s₂, f₂, hr⟩ := does_resp (n := n) hr h h₅
      obtain ⟨s₃, f₃, hr⟩ := does_send (n := n) (view := view) (v := v) hr h.asks
      obtain ⟨s₄, f₄, hr⟩ := does_req (n := n) (keep := keep) (view := view) hr h₁ h₂
      refine ⟨s₄, ?_, hr⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, evFires_append]
      exact ⟨s₁, f₁, s₂, f₂, s₃, f₃, f₄⟩)

/-- The three queues, from nets 1000, 3000 and 5000 on. -/
abbrev outs (q : Nat) : Slots := ⟨"out", 1, q, 1000⟩
abbrev dues (t : Nat) : Slots := ⟨"due", 3, t, 3000⟩
abbrev keeps (m : Nat) : Slots := ⟨"kept", 2, 32 + m, 5000⟩

/-- Is the answer of the oldest request dropped? -/
def dropped (t : Nat) (drops : Bool) : List Cell :=
  if drops then [⟨"dropped", .unary .reduceOr false t 1 (bus t ((dues t).data 0)) [.net 16]⟩]
  else [⟨"dropped", .unary .reduceOr false 1 1 [.zero] [.net 16]⟩]

/-- `noted` are the bits of the request to note. -/
def rtl (q t m : Nat) (noted : List Bit) (drops : Bool) : YosysModule where
  name := "loader"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"send_valid", .input, [.net 3]⟩,
    ⟨"send_ready", .output, [.net 4]⟩, ⟨"send_data", .input, bus q 100⟩,
    ⟨"req_valid", .output, [.net 5]⟩, ⟨"req_ready", .input, [.net 6]⟩,
    ⟨"req_data", .output, bus q 400⟩, ⟨"resp_valid", .input, [.net 7]⟩,
    ⟨"resp_ready", .output, [.net 8]⟩, ⟨"resp_data", .input, bus 32 300⟩,
    ⟨"recv_valid", .output, [.net ((keeps m).full 0)]⟩, ⟨"recv_ready", .input, [.net 10]⟩,
    ⟨"recv_data", .output, bus (32 + m) ((keeps m).data 0)⟩]
  cells := (outs q).cells (.net 2) (.net 6) (.net 19) (bus q 100) ++
    (dues t).cells (.net 2) (.net 12) (.net 11) noted ++
    (keeps m).cells (.net 2) (.net 10) (.net 13) (bus m ((dues t).data 0) ++ bus 32 300) ++
    dropped t drops ++ open Gate in [
    -- is there room in the next cycle?
    any [(outs q).fullD 0, (dues t).fullD 2] 14, not 14 15, reg 1 [.net 15] 4,
    all [3, 4] 11,
    -- the request goes out at once, or waits
    any [(outs q).full 0, 11] 5, mux q (bus q 100) (bus q ((outs q).data 0)) ((outs q).full 0) 400,
    not 6 18, all [11, 18] 19,
    not ((keeps m).full 1) 20, all [(dues t).full 0, 20] 8, all [7, 8] 12,
    not 16 17, all [12, 17] 13]
  inits := (4, true) :: ((outs q).inits ++ (dues t).inits ++ (keeps m).inits)
  netnames := []

/-- The bits `noted` are the note. -/
def Notes (noted : List Bit) (note : BitVec q → BitVec t) : Prop :=
  ∀ (env : NetEnv) k, evalBitsW env k t noted = note (evalBitsW env k q (bus q 100))

theorem dropped_eq {env : NetEnv} {drops : Bool} (h : ∀ c ∈ dropped t drops, cellValid env c) (k : Nat) :
    evalBitsW env k 1 [.net 16] =
      .ofBool (drops && evalBitsW env k t (bus t ((dues t).data 0)) != 0#t) := by
  cases drops <;> gates [dropped, ite_true, ite_false, Bool.false_eq_true] at h <;> simp [h, zero_bit]

theorem rtl_computes {noted} {drops : Bool} (hn : Notes noted note) (hm : m ≤ t) :
    Computes (rtl q t m noted drops) (pins n dq da) (machine m note drops) := by
  intro env hv
  have h := hv.2
  simp only [rtl, List.forall_mem_append] at h
  obtain ⟨⟨⟨⟨ho, hu⟩, hk⟩, ha⟩, h⟩ := h
  obtain ⟨r0, h0⟩ := List.forall_mem_cons.mp hv.1
  simp only [List.forall_mem_append] at h0
  simp only [Slots.cells, List.forall_mem_append] at ho hu hk
  obtain ⟨out, o0, ho'⟩ := Slots.runs ho.1 (Slots.fill_fills ho.2) h0.1.1
  obtain ⟨due, u0, hu'⟩ := Slots.runs hu.1 (Slots.fill_fills hu.2) h0.1.2
  obtain ⟨kept, k0, hk⟩ := Slots.runs hk.1 (Slots.fill_fills hk.2) h0.2
  gates! [] at h
  obtain ⟨full, notFull, room, sends, reqValid, reqData, stays, waits, kroom, respReady, answers,
    keep, keepOn⟩ := h
  -- the register tells the truth
  have send : ∀ k, evalBitsW env k 1 [.net 4] = 1#1 → out k = [] ∧ (due k).length < 3 := by
    intro k
    cases k with
    | zero => simp [o0, u0]
    | succ k =>
      have o := (ho' (k + 1)).1.full 0 (by simp)
      have u := (hu' (k + 1)).1.full 2 (by simp)
      rw [Slots.full_next ho.1 k 0 (by simp)] at o
      rw [Slots.full_next hu.1 k 2 (by simp)] at u
      rw [room, notFull, full, o, u]
      simp [ofBool_eq_one]
      grind
  refine ⟨fun k => ⟨out k, due k, kept k⟩, by simp [machine, o0, u0, k0], fun k => ?_⟩
  replace send := send k
  obtain ⟨on, onext⟩ := ho' k
  obtain ⟨un, unext⟩ := hu' k
  obtain ⟨kn, knext⟩ := hk k
  have ports : (pins n dq da).view (rtl q t m noted drops) env k =
      ⟨evalBitsW env k 1 [.net 3], evalBitsW env k 1 [.net 4], evalBitsW env k q (bus q 100),
        evalBitsW env k 1 [.net 5], evalBitsW env k 1 [.net 6], evalBitsW env k q (bus q 400),
        evalBitsW env k 1 [.net 7], evalBitsW env k 1 [.net 8], evalBitsW env k 32 (bus 32 300),
        evalBitsW env k 1 [.net ((keeps m).full 0)], evalBitsW env k 1 [.net 10],
        evalBitsW env k (32 + m) (bus (32 + m) ((keeps m).data 0))⟩ := rfl
  have ol := on.length
  have ul := un.length
  have kl := kn.length
  have resp : evalBitsW env k 1 [.net 8] = 1#1 → 0 < (due k).length ∧ (kept k).length < 2 := by
    simp [respReady, kroom, un.full 0, kn.full 1, ofBool_eq_one]
    omega
  have kept_eq : evalBitsW env k (32 + m) (bus m ((dues t).data 0) ++ bus 32 300) =
      evalBitsW env k 32 (bus 32 300) ++
        (evalBitsW env k t (bus t ((dues t).data 0))).extractLsb' 0 m := by
    rw [append_eq bus_length, ← bus_part 0 (by omega), Nat.add_zero]
  have keep_eq : evalBitsW env k 1 [.net 17] =
      .ofBool (!(drops && evalBitsW env k t (bus t ((dues t).data 0)) != 0#t)) := by
    rw [keep, dropped_eq ha, BitVec.not_ofBool]
  have first := on.data 0
  have some := on.full 0 (by simp)
  rw [ports]
  refine ⟨⟨?_, ?_, kn.full 0 (by simp), kn.data 0, fun h => (resp h).1⟩, ?_⟩
  · simp only [reqValid, some, sends, Regs.sent, ← bit_and_eq_one]
    rcases bit_cases (evalBitsW env k 1 [.net 3] &&& evalBitsW env k 1 [.net 4]) with e | e <;> simp [e]
  · intro x hx
    simp only [Regs.sent] at hx
    simp only [reqData, some, ofBool_eq_one, decide_eq_true_eq]
    clear * - hx first
    generalize out k = l at *
    cases l <;> simp_all
    grind
  simp only [machine, Regs.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [onext, Slots.left, Regs.sent, waits, stays, sends, bit_and_eq_one, bit_not_eq_one]
    by_cases hs : evalBitsW env k 1 [.net 4] = 1#1
    · rcases bit_cases (evalBitsW env k 1 [.net 6]) with e | e <;>
        by_cases hv : evalBitsW env k 1 [.net 3] = 1#1 <;> simp [e, hv, hs, (send hs).1]
    · simp only [hs, and_false, false_and, ite_false, List.append_nil]
      rw [List.take_of_length_le]
      split <;> grind
  · rw [unext, List.take_of_length_le]
    · simp only [Slots.left, sends, answers, bit_and_eq_one, hn env]
    · simp only [Slots.left, sends, bit_and_eq_one, List.length_append]
      split <;> split <;> simp <;> grind
  · rw [knext, List.take_of_length_le]
    · simp only [Slots.left, keepOn, answers, bit_and_eq_one]
      by_cases ha : evalBitsW env k 1 [.net 7] = 1#1 ∧ evalBitsW env k 1 [.net 8] = 1#1
      · have first := un.data 0
        obtain ⟨b, l, hb⟩ := List.exists_cons_of_length_pos (resp ha.2).1
        rw [first b (by simp [hb])] at kept_eq keep_eq
        simp only [ha, hb, keep_eq, kept_eq, ofBool_eq_one, true_and, and_self, ite_true,
          List.head?_cons, Option.filter_some]
        generalize (!(drops && b != 0#t)) = p
        cases p <;> rfl
      · simp [ha]
    · simp only [Slots.left, keepOn, answers, bit_and_eq_one, List.length_append]
      split <;> split <;> simp <;> grind

theorem rtl_tracks {env noted drops} {D : Option Word → BitVec t → Prop} {K}
    (h : Reads keep dq da view note drops D K) (hn : Notes noted note) (hm : m ≤ t)
    (hv : (rtl q t m noted drops).valid env) :
    ∃ Inv, Tracks (loader keep view n) (.line (order n)) (fun k =>
      (pins n dq da).handshakes ((pins n dq da).view (rtl q t m noted drops) env k)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes (n := n) (dq := dq) (da := da) hn hm env hv
  exact ⟨_, (machine_obeys h).tracks hs hr⟩

/-! ## The two ports -/

/-- What to fetch: the address, without the tags. -/
def addrOf (b : BitVec 34) : Word := b.extractLsb' 0 32

/-- An instruction with its address. -/
def fetchedOf (b : BitVec (32 + 34)) : Fetched := (b.extractLsb' 0 32, b.extractLsb' 34 32)

/-- For instructions, a note is the address with its tags, and it is kept with the word. -/
theorem reads_ib : Reads some addrOf fetchedOf id id false (t := 34)
    (fun d b => d = some (addrOf b)) (fun x b => x = fetchedOf b) where
  asks x := by simp
  keeps h := by simp [h]
  word w h := by
    cases h
    simp only [fetchedOf, addrOf, Prod.mk.injEq]
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> simp <;> grind
  shows h := by simp [h]

theorem notes_ib : Notes (bus 34 100) (id : BitVec 34 → BitVec 34) := fun _ _ => rfl

/-- For data, a note is the two bits "this is a store" and "this is for a device". -/
def noted (x : BitVec 69) : BitVec 2 := x.extractLsb' 68 1 ++ x.extractLsb' 31 1

theorem reads_db : Reads (early mmio) reqOf (id : Word → Word) Prod.snd noted true (m := 0)
    (fun d b => d.isSome = (b == 0#2)) (fun x b => x.2 = b) where
  asks x := by
    have bit : x.getLsbD 31 = decide (x.extractLsb' 31 1 = 1#1) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ← ofBool_eq_one]
      constructor <;> intro h <;> rw [← h] <;> apply BitVec.eq_of_getLsbD_eq <;> simp
    have : mmio (reqOf x).addr = decide (x.extractLsb' 31 1 = 1#1) := by
      rw [← bit]
      simp [mmio, reqOf]
    simp only [early, this, noted, show (reqOf x).we = decide (x.extractLsb' 68 1 = 1#1) from rfl]
    generalize x.extractLsb' 68 1 = a
    generalize x.extractLsb' 31 1 = b
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp
  keeps h := by simp [h, bne]
  word w _ := by
    apply BitVec.eq_of_getLsbD_eq
    simp
  shows h := h.symm

theorem notes_db : Notes [.net 131, .net 168] noted := by
  intro env k
  rw [noted, ← bus_part (lo := 100) 68 (by omega), ← bus_part (lo := 100) 31 (by omega)]
  exact append_eq (m := 1) (n := 1) (l := bus 1 131) (l' := bus 1 168) rfl

end Graphiti.AtomicActions.Rv32.Loader

#print axioms Graphiti.AtomicActions.Rv32.Loader.rtl_tracks
