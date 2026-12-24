/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Primitives.Multi

@[expose] public section

/-!
# One transaction with the outside

`client Q T A n` asks a question of type `Q` and waits for the answer, of type `A`, one at
a time.  Rules call `send` and `recv`.  The other two methods are for the ports of a
design: `req` shows the question, `resp` takes the answer.

    send (q, t)  →  req q  →  resp a  →  recv (t, a)

`t` is a note that the design keeps with the question, to know what to do with the answer.
An answer that nobody asked for is refused.
-/

namespace Graphiti

namespace AtomicActions

inductive Client (Q T A : Type) where
  | idle
  | asked (q : Q) (t : T)
  | waiting (t : T)
  | answered (t : T) (a : A)

variable (Q T A : Type) in
def client (n : String) : Module String (Client Q T A) :=
  primN
    [(port n "send", ⟨Q × T, fun s x s' => s = .idle ∧ s' = .asked x.1 x.2⟩),
      (port n "resp", ⟨A, fun s a s' => ∃ t, s = .waiting t ∧ s' = .answered t a⟩)]
    [(port n "req", ⟨Q, fun s q s' => ∃ t, s = .asked q t ∧ s' = .waiting t⟩),
      (port n "recv", ⟨T × A, fun s x s' => s = .answered x.1 x.2 ∧ s' = .idle⟩)]
    (· = .idle)

variable {Q T A : Type} {n : String} {p : InternalPort String} {v : Σ T : Type, T}

@[simp] theorem client_inp {s s'} : (client Q T A n).evStep (.inp p v) s s' ↔
    (p = port n "send" ∧ ∃ x : Q × T, v = ⟨_, x⟩ ∧ s = .idle ∧ s' = .asked x.1 x.2) ∨
    (p = port n "resp" ∧ ∃ a : A, v = ⟨_, a⟩ ∧ ∃ t, s = .waiting t ∧ s' = .answered t a) := by
  simp only [client, primN_inp, PortList.Fires]
  split <;> simp_all

@[simp] theorem client_out {s s'} : (client Q T A n).evStep (.out p v) s s' ↔
    (p = port n "req" ∧ ∃ q : Q, v = ⟨_, q⟩ ∧ ∃ t, s = .asked q t ∧ s' = .waiting t) ∨
    (p = port n "recv" ∧ ∃ x : T × A, v = ⟨_, x⟩ ∧ s = .answered x.1 x.2 ∧ s' = .idle) := by
  simp only [client, primN_out, PortList.Fires]
  split <;> simp_all

@[simp] theorem client_owns_inp :
    (client Q T A n).owns (.inp p) = decide (p = port n "send" ∨ p = port n "resp") := by
  simp [client]

@[simp] theorem client_owns_out :
    (client Q T A n).owns (.out p) = decide (p = port n "req" ∨ p = port n "recv") := by
  simp [client]

@[simp] theorem client_internals : (client Q T A n).internals = [] := rfl

end AtomicActions

end Graphiti
