/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.IR
public import Graphiti.Projects.CFG.Semantics.RTL

/-!
# Tuples of values and the functions of pure nodes

The rewrites combine reads and writes into nodes that handle a tuple of values.  This file defines the operations on these
tuples, and the functions that pure nodes compute.
-/

@[expose] public section

namespace Graphiti.CFG

@[reducible] def Ty.denote : Ty → Type
  | .state => State
  | .val => Val
  | .mem => Mem
  | .bool => Bool
  | .unit => Unit
  | .prod a b => a.denote × b.denote

/-! ### Tuples of values -/

namespace Tup

/-- The tuple of `f 0, …, f (n - 1)`. -/
def ofFn : (n : Nat) → (Nat → Val) → (Ty.tup n).denote
  | 0, _ => ()
  | 1, f => f 0
  | n + 2, f => (ofFn (n + 1) f, f (n + 1))

/-- The `k`-th value of a tuple. -/
def get : (n : Nat) → (Ty.tup n).denote → Nat → Val
  | 0, _, _ => .undef
  | 1, v, _ => v
  | n + 2, x, k => if k = n + 1 then x.2 else get (n + 1) x.1 k

/-- The values of a tuple. -/
def toList (n : Nat) (x : (Ty.tup n).denote) : List Val := (List.range n).map (get n x)

/-- The operations on tuples. -/
def take (n size : Nat) (x : (Ty.tup size).denote) : (Ty.tup n).denote := ofFn n (get size x)
def drop (n size rest : Nat) (x : (Ty.tup size).denote) : (Ty.tup rest).denote := ofFn rest fun k => get size x (n + k)
def set (n size : Nat) (x : (Ty.tup size).denote) (v : Val) : (Ty.tup size).denote :=
  ofFn size fun k => if k = n then v else get size x k
def append (m n : Nat) (x : (Ty.tup m).denote) (y : (Ty.tup n).denote) : (Ty.tup (m + n)).denote :=
  ofFn (m + n) fun k => if k < m then get m x k else get n y (k - m)

/-- The values of the first `n` registers of `l`. -/
def regs (l : List Reg) (n : Nat) (s : State) : (Ty.tup n).denote := ofFn n fun k => s.regs (l.getD k 0)

@[simp] theorem get_ofFn {n k f} (h : k < n) : get n (ofFn n f) k = f k := by
  fun_induction ofFn n f <;> grind [get]

theorem ofFn_congr {n f g} (h : ∀ k < n, f k = g k) : ofFn n f = ofFn n g := by
  fun_induction ofFn n f <;> grind [ofFn]

@[simp] theorem ofFn_get : ∀ {n x}, ofFn n (get n x) = x
  | 0, _ | 1, _ => rfl
  | n + 2, (x, v) => by
    rw [ofFn, ofFn_congr (g := get (n + 1) x) (by grind [get]), ofFn_get]
    simp only [get, if_true]
    rfl

@[simp] theorem get_regs {l n k s} (h : k < n) : get n (regs l n s) k = s.regs (l.getD k 0) := get_ofFn h

@[simp] theorem take_regs {l₁ l₂ s size} (h : l₁.length ≤ size) :
    take l₁.length size (regs (l₁ ++ l₂) size s) = regs l₁ l₁.length s :=
  ofFn_congr fun k hk => by rw [get_regs (by omega)]; grind

@[simp] theorem drop_regs {l₁ l₂ s} :
    drop l₁.length (l₁.length + l₂.length) l₂.length (regs (l₁ ++ l₂) (l₁.length + l₂.length) s)
      = regs l₂ l₂.length s :=
  ofFn_congr fun k hk => by rw [get_regs (by omega)]; grind

@[simp] theorem take_append {m n x y} : take m (m + n) (append m n x y) = x := by
  rw [← ofFn_get (x := x)]
  exact ofFn_congr fun k hk => by rw [append, get_ofFn (by omega)]; grind [ofFn_get]

@[simp] theorem drop_append {m n x y} : drop m (m + n) n (append m n x y) = y := by
  rw [← ofFn_get (x := y)]
  exact ofFn_congr fun k hk => by rw [append, get_ofFn (by omega)]; grind [ofFn_get]

@[simp] theorem length_toList {n x} : (toList n x).length = n := by simp [toList]

theorem toList_regs {l : List Reg} {s} : toList l.length (regs l l.length s) = l.map s.regs := by
  apply List.ext_getElem <;> simp +contextual [toList]

theorem toList_take_drop {m n x} : toList m (take m (m + n) x) ++ toList n (drop m (m + n) n x) = toList (m + n) x := by
  apply List.ext_getElem <;> simp [toList]
  grind [take, drop, get_ofFn]

end Tup

theorem State.sets_append {l₁ l₂ vs₁ vs₂} {s : State} (h : l₁.length = vs₁.length) :
    s.sets (l₁ ++ l₂) (vs₁ ++ vs₂) = (s.sets l₁ vs₁).sets l₂ vs₂ := by
  simp [State.sets, List.zip_append h, List.foldl_append]

/-- Writing back values that were read does not change the state. -/
theorem State.sets_regs {l} {s : State} : s.sets l (l.map s.regs) = s := by
  induction l <;> simp_all [State.set]

/-- A write to two lists of registers is a sequence of two writes. -/
theorem State.sets_tuple {l₁ l₂ : List Reg} {s : State} {x} :
    s.sets (l₁ ++ l₂) (Tup.toList (l₁.length + l₂.length) x)
      = (s.sets l₁ (Tup.toList _ (Tup.take l₁.length _ x))).sets l₂ (Tup.toList _ (Tup.drop l₁.length _ l₂.length x)) := by
  rw [← Tup.toList_take_drop, State.sets_append (by simp)]


/-- Writing back values that were read together with other values only writes the other values. -/
theorem State.sets_tuple_regs {l₁ l₂ : List Reg} {s : State} {x}
    (h : Tup.take l₁.length (l₁.length + l₂.length) x = Tup.regs l₁ l₁.length s) :
    s.sets (l₁ ++ l₂) (Tup.toList (l₁.length + l₂.length) x)
      = s.sets l₂ (Tup.toList _ (Tup.drop l₁.length _ l₂.length x)) := by
  rw [State.sets_tuple, h, Tup.toList_regs, State.sets_regs]

/-! ### Expressions -/

/-- The value of an expression, given the values of the variables. -/
def Expr.eval (ρ : Nat → Val) : Expr → Val
  | .var n => ρ n
  | .const o => o.unit []
  | .unary o a => o.unit [a.eval ρ]
  | .binary o a b => o.unit [a.eval ρ, b.eval ρ]

theorem Expr.eval_subst {σ : Nat → Expr} {ρ : Nat → Val} {e : Expr} :
    (e.subst σ).eval ρ = e.eval fun r => (σ r).eval ρ := by
  induction e <;> simp_all [Expr.subst, Expr.eval]

theorem Expr.eval_congr {ρ ρ' : Nat → Val} {e : Expr} (h : ∀ r ∈ e.vars, ρ r = ρ' r) : e.eval ρ = e.eval ρ' := by
  induction e <;> simp_all [Expr.vars, Expr.eval]

/-- The tuple of the values of the first `n` expressions in `es`. -/
def Tup.exprs (n : Nat) (es : List Expr) (ρ : Nat → Val) : (Ty.tup n).denote :=
  Tup.ofFn n fun k => (es.getD k default).eval ρ

/-- Assign to registers in parallel.  The first assignment to a register wins. -/
def State.assign (l : List (Reg × Expr)) (s : State) : State :=
  { s with regs := fun r => ((l.lookup r).getD (.var r)).eval s.regs }

/-- The memory after the function has returned, which frees its stack frame. -/
def State.finalMem (s : State) : Mem :=
  match s.sp with
  | .ptr b 0 => s.mem.free b
  | _ => s.mem

/-! ### Functions -/

/-- Apply `f`, which expects an argument of type `a`, to an argument of type `a'`. -/
def Fn.on (a b : Ty) (f : a.denote → b.denote) (a' : Ty) : Option (Σ b : Ty, (a'.denote → b.denote)) :=
  if h : a' = a then some ⟨b, h ▸ f⟩ else none

@[simp] theorem Fn.on_self {a b f} : Fn.on a b f a = some ⟨b, f⟩ := by simp [Fn.on]

theorem Fn.on_tup1 {n b} {f : List Val → b.denote} (h : n = 1) :
    Fn.on (.tup n) b (fun x => f (Tup.toList n x)) .val = some ⟨b, fun v => f [v]⟩ := by
  subst h; rfl

theorem Fn.on_tup2 {n b} {f : List Val → b.denote} (h : n = 2) :
    Fn.on (.tup n) b (fun x => f (Tup.toList n x)) (.prod .val .val) = some ⟨b, fun v => f [v.1, v.2]⟩ := by
  subst h; rfl

/-- The function that `f` computes on arguments of type `a`, together with the type of the result. -/
def Fn.denote : Fn → (a : Ty) → Option (Σ b : Ty, (a.denote → b.denote))
  | .id, a => some ⟨a, fun x => x⟩
  | .comp g f, a => (f.denote a).bind fun f => (g.denote f.1).map fun g => ⟨g.1, fun x => g.2 (f.2 x)⟩
  | .map f g, .prod a b =>
    (f.denote a).bind fun f => (g.denote b).map fun g => ⟨.prod f.1 g.1, fun x => (f.2 x.1, g.2 x.2)⟩
  | .dup, a => some ⟨.prod a a, fun x => (x, x)⟩
  | .fst, .prod a _ => some ⟨a, fun x => x.1⟩
  | .snd, .prod _ b => some ⟨b, fun x => x.2⟩
  | .swap, .prod a b => some ⟨.prod b a, fun x => (x.2, x.1)⟩
  | .assocL, .prod a (.prod b c) => some ⟨.prod (.prod a b) c, fun x => ((x.1, x.2.1), x.2.2)⟩
  | .assocR, .prod (.prod a b) c => some ⟨.prod a (.prod b c), fun x => (x.1.1, (x.1.2, x.2))⟩
  | .op o, a => Fn.on (.tup o.arity) .val (fun x => o.unit (Tup.toList _ x)) a
  | .cond c, a => Fn.on (.tup c.arity) .bool (fun x => c.unit (Tup.toList _ x)) a
  | .tup t, a =>
    match t with
    | .take n size => Fn.on (.tup size) (.tup n) (Tup.take n size) a
    | .drop n size => Fn.on (.tup size) (.tup (size - n)) (Tup.drop n size (size - n)) a
    | .at n size => Fn.on (.tup size) .val (Tup.get size · n) a
    | .set n size => Fn.on (.prod (.tup size) .val) (.tup size) (fun x => Tup.set n size x.1 x.2) a
    | .append m n => Fn.on (.prod (.tup m) (.tup n)) (.tup (m + n)) (fun x => Tup.append m n x.1 x.2) a
  | .assign l, a => Fn.on .state .state (State.assign l) a
  | .test c args, a => Fn.on .state .bool (fun s => c.unit (args.map (·.eval s.regs))) a
  | .observe es, a => Fn.on .state (.prod (.tup es.length) .mem) (fun s => (Tup.exprs es.length es s.regs, s.finalMem)) a
  | .testN n c args, a => Fn.on (.tup n) .bool (fun x => c.unit (args.map (·.eval (Tup.get n x)))) a
  | .exprs n es, a => Fn.on (.tup n) (.tup es.length) (fun x => Tup.exprs es.length es (Tup.get n x)) a
  | _, _ => none

end Graphiti.CFG
