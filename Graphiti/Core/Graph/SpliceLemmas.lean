/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Graph.Splice
public import Graphiti.Core.Graph.ExprHighLemmas

@[expose] public section

open Batteries (AssocList)

namespace Graphiti

/-! # Replacing a subgraph implements the original graph -/

namespace ExprLow

variable {Ident Typ : Type _} [DecidableEq Ident] {ε : Env Ident Typ}

/-- `e'` implements `e`, and it is well-formed and well-typed if `e` is. -/
def Implements (ε : Env Ident Typ) (e' e : ExprLow Ident Typ) : Prop :=
  e.well_formed ε → e.well_typed ε → e'.well_formed ε ∧ e'.well_typed ε ∧ [e| e', ε ] ⊑ [e| e, ε ]

theorem Implements.refl (e : ExprLow Ident Typ) : Implements ε e e := fun h h' => ⟨h, h', Module.refines_reflexive⟩

theorem Implements.trans {e₁ e₂ e₃ : ExprLow Ident Typ} (h : Implements ε e₁ e₂) (h' : Implements ε e₂ e₃) :
    Implements ε e₁ e₃ := by
  intro hf ht
  have := h' hf ht
  have := h this.1 this.2.1
  grind [Module.refines_transitive]

theorem Implements.connect {e' e : ExprLow Ident Typ} {c} (h : Implements ε e' e) :
    Implements ε (.connect c e') (.connect c e) := by
  intro hf ht
  rw [well_formed_connect] at hf
  have := h hf ht.1
  grind [well_formed_connect, well_formed_refines_well_typed2, refines_connect, well_formed_implies_wf]

theorem Implements.product {a e' e : ExprLow Ident Typ} (h : Implements ε e' e) :
    Implements ε (.product a e') (.product a e) := by
  intro hf ht
  rw [well_formed_product] at hf
  have := h hf.2 ht.2
  have : (ExprLow.product a e').well_typed ε := ⟨ht.1, this.2.1⟩
  grind [well_formed_product, refines_product, well_formed_implies_wf, Module.refines_reflexive]

theorem Implements.comm_base [DecidableEq Typ] {e' e : ExprLow Ident Typ} {i t} (h : comm_base_ i t e = some e') :
    Implements ε e' e := by
  grind [Implements, wf_comm_base_, wt_comm_base_, refines_comm_base_]

/-- The ports of two connections of a well-typed expression are different. -/
theorem well_typed_connect_connect {e : ExprLow Ident Typ} {c c'} (h : (ExprLow.connect c (.connect c' e)).well_typed ε) :
    c.output ≠ c'.output ∧ c.input ≠ c'.input := by
  obtain ⟨-, mi, T, hb, hi, ho⟩ := h
  simp only [build_module_interface, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨mi', -, ⟨⟩⟩ := hb
  constructor <;> intro h <;> grind [AssocList.find?_eraseAll_eq]

theorem Implements.swap {e : ExprLow Ident Typ} {c c'} :
    Implements ε (.connect c' (.connect c e)) (.connect c (.connect c' e)) := by
  intro hf ht
  have := well_typed_connect_connect ht
  have h : comm_connection'_ c (.connect c (.connect c' e)) = some (.connect c' (.connect c e)) := by
    simp [comm_connection'_, this]
  grind [wf_comm_connection'_, refines_comm_connection'_, well_typed_comm_connection'_2]

theorem refines_product_connect' {e₁ e₂ : ExprLow Ident Typ} {c} (h₁ : well_formed ε e₁) (h₂ : well_formed ε e₂)
    (ho : ¬findOutput c.output e₁) (hi : ¬findInput c.input e₁) :
    [e| e₁.product (connect c e₂), ε ] ⊑ [e| connect c (e₁.product e₂), ε ] := by
  obtain ⟨⟨T₁, m₁⟩, hb₁⟩ := Option.isSome_iff_exists.mp (wf_builds_module (well_formed_implies_wf h₁))
  obtain ⟨⟨T₂, m₂⟩, hb₂⟩ := Option.isSome_iff_exists.mp (wf_builds_module (well_formed_implies_wf h₂))
  simp only [build_module_expr, build_module', build_module]
  rw [hb₁, hb₂]
  apply Module.refines_reflexive_ext
  apply Module.comm_conn_product_EqExt <;> grind [findOutput_iff_contains, findInput_iff_contains]

/-- Connect the ports of an expression. -/
def connects (cs : List (Connection Ident)) (e : ExprLow Ident Typ) : ExprLow Ident Typ := cs.foldr .connect e

theorem Implements.connects {e' e : ExprLow Ident Typ} (h : Implements ε e' e) (cs) :
    Implements ε (connects cs e') (connects cs e) := by
  induction cs <;> grind [ExprLow.connects, Implements.connect]

theorem Implements.connects_perm {e : ExprLow Ident Typ} {cs cs'} (h : cs'.Perm cs) :
    Implements ε (ExprLow.connects cs' e) (ExprLow.connects cs e) := by
  induction h <;> grind [ExprLow.connects, Implements.refl, Implements.connect, Implements.swap, Implements.trans]

omit [DecidableEq Ident] in
theorem connects_append {e : ExprLow Ident Typ} {cs cs'} : connects (cs ++ cs') e = connects cs (connects cs' e) := by
  simp [connects]

/-- Neither endpoint of the connection is a port of the node. -/
def Avoids (c : Connection Ident) (p : PortMapping Ident) : Prop :=
  c.output ∉ p.output.valsList ∧ c.input ∉ p.input.valsList

theorem avoids_find {c : Connection Ident} {p} {t : Typ} (h : Avoids c p) :
    findInput c.input (.base p t) = false ∧ findOutput c.output (.base p t) = false := by
  simp only [Avoids, AssocList.valsList] at h
  simp [findInput, findOutput]
  grind

theorem Implements.hoist {e : ExprLow Ident Typ} {c p t} (h : Avoids c p) :
    Implements ε (.connect c (.product (.base p t) e)) (.product (.base p t) (.connect c e)) := by
  intro hf ht
  have := avoids_find (t := t) h
  simp only [well_formed_product, well_formed_connect] at hf ⊢
  grind [refines_product_connect, well_typed_comm_connect_iff]

theorem Implements.sink {e : ExprLow Ident Typ} {c p t} (h : Avoids c p) :
    Implements ε (.product (.base p t) (.connect c e)) (.connect c (.product (.base p t) e)) := by
  intro hf ht
  have := avoids_find (t := t) h
  simp only [well_formed_product, well_formed_connect] at hf ⊢
  grind [refines_product_connect', well_typed_comm_connect_iff]


end ExprLow

namespace ExprHigh

open ExprLow

variable {Ident Typ : Type _} [DecidableEq Ident] {ε : Env Ident Typ}

omit [DecidableEq Ident] in
@[simp] theorem nodes_nil : nodes ([] : List (Entry Ident Typ)) = none := rfl

omit [DecidableEq Ident] in
@[simp] theorem nodes_eq_none {l : List (Entry Ident Typ)} : nodes l = none ↔ l = [] := by
  cases l <;> simp [nodes, generate_product]; split <;> simp

omit [DecidableEq Ident] in
theorem lower_eq (g : ExprHigh Ident Typ) : g.lower = (nodes g.modules.toList).map (connects g.connections) := by
  unfold lower lower' nodes connects
  rcases g.modules.toList with _ | ⟨x, l⟩ <;> simp
  split <;> simp_all [generate_product, uncurry]

/-- The product of the nodes `l` and the expression `e`. -/
def surround (l : List (Entry Ident Typ)) (e : ExprLow Ident Typ) : ExprLow Ident Typ :=
  l.foldr (fun x => .product (.base x.2.1 x.2.2)) e

omit [DecidableEq Ident] in
theorem nodes_append {l l' : List (Entry Ident Typ)} {e} (h : nodes l' = some e) : nodes (l ++ l') = some (surround l e) := by
  induction l <;> simp_all [nodes, surround, generate_product, uncurry]

theorem _root_.Graphiti.ExprLow.Implements.surround {e' e : ExprLow Ident Typ} (h : Implements ε e' e) (l : List (Entry Ident Typ)) :
    Implements ε (surround l e') (surround l e) := by
  induction l <;> grind [ExprHigh.surround, Implements.product]

theorem hoist_base {cs} {p t} {e : ExprLow Ident Typ} (h : ∀ c ∈ cs, Avoids c p) :
    Implements ε (connects cs (.product (.base p t) e)) (.product (.base p t) (connects cs e)) ∧
    Implements ε (.product (.base p t) (connects cs e)) (connects cs (.product (.base p t) e)) := by
  induction cs with
  | nil => exact ⟨.refl _, .refl _⟩
  | cons c cs ih =>
    simp only [List.forall_mem_cons] at h
    exact ⟨(ih h.2).1.connect.trans (.hoist h.1), (Implements.sink h.1).trans (ih h.2).2.connect⟩

theorem hoist {l : List (Entry Ident Typ)} {cs} {e : ExprLow Ident Typ} (h : ∀ x ∈ l, ∀ c ∈ cs, Avoids c x.2.1) :
    Implements ε (connects cs (surround l e)) (surround l (connects cs e)) ∧
    Implements ε (surround l (connects cs e)) (connects cs (surround l e)) := by
  induction l with
  | nil => exact ⟨.refl _, .refl _⟩
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    exact ⟨(hoist_base h.1).1.trans (ih h.2).1.product, (ih h.2).2.product.trans (hoist_base h.1).2⟩

omit [DecidableEq Ident] in
theorem nodes_cons {x} {l : List (Entry Ident Typ)} : nodes (x :: l) = generate_product x (nodes l) := rfl

theorem nodes_perm [DecidableEq Typ] {l l' : List (Entry Ident Typ)} (h : l'.Perm l) :
    l.Pairwise (fun x y => inst_disjoint x.2.1 y.2.1 ∧ inst_disjoint y.2.1 x.2.1) →
    ∀ e e', nodes l = some e → nodes l' = some e' → Implements ε e' e := by
  induction h with
  | nil => simp
  | @cons x l' l h ih =>
    intro hp e e' he he'
    replace ih := ih hp.of_cons
    rw [nodes_cons] at he he'
    cases hl : nodes l <;> cases hl' : nodes l' <;> simp_all [generate_product, uncurry, -List.pairwise_cons] <;>
      subst_vars <;> solve_by_elim [Implements.refl, Implements.product]
  | swap x y l =>
    intro hp e e' he he'
    have hd := ((List.pairwise_cons.mp hp).1 y (by simp)).2
    refine .comm_base (i := x.2.1) (t := x.2.2) ?_
    rw [nodes_cons, nodes_cons] at he he'
    cases hl : nodes l <;> simp_all [generate_product, uncurry] <;> subst he he' <;> simp [comm_base_, hd]
  | @trans l₁ l₂ l₃ h h' ih ih' =>
    intro hp e e' he he'
    cases hl : nodes l₂ with
    | none => simp_all
    | some e₂ =>
      have := (h'.pairwise_iff fun h => h.symm).mpr hp
      grind [Implements.trans]

section Extract

variable [Hashable Ident]

omit [Hashable Ident] in
theorem foldlM_extract {m : AssocList Ident (PortMapping Ident × Typ)} {sub : List Ident} {acc} :
    sub.foldlM (fun a b => do let l ← m.find? b; return a.cons b l) acc =
      (sub.mapM fun k => m.toList.find? (·.1 == k)).map fun old => (old.reverse ++ acc.toList).toAssocList := by
  induction sub generalizing acc with
  | nil => simp
  | cons b sub ih =>
    rw [List.foldlM_cons, List.mapM_cons]
    cases h : m.toList.find? (·.1 == b) with
    | none => simp [h]
    | some x =>
      obtain ⟨k, v⟩ := x
      obtain rfl : k = b := by simpa using List.find?_some h
      have h' : m.find? k = some v := by simp [h]
      simp only [h', Option.bind_eq_bind, Option.bind_some, Option.pure_def] at ih ⊢
      rw [ih]
      cases sub.mapM fun k => m.toList.find? (·.1 == k) <;> simp

omit [DecidableEq Ident] [Hashable Ident] in
theorem foldl_ports {l : List (Entry Ident Typ)} {acc : PortMapping Ident} :
    (l.foldl (fun m x => m.append x.2.1) acc).output.valsList =
      acc.output.valsList ++ l.flatMap (·.2.1.output.valsList) ∧
    (l.foldl (fun m x => m.append x.2.1) acc).input.valsList =
      acc.input.valsList ++ l.flatMap (·.2.1.input.valsList) := by
  induction l generalizing acc <;> simp_all [PortMapping.append, AssocList.valsList, AssocList.append_eq]

omit [Hashable Ident] in
theorem findEntryP?_isSome {m : PortMap Ident (InternalPort Ident)} {p} :
    (m.findEntryP? (fun _ k => k = p)).isSome = decide (p ∈ m.valsList) := by
  rw [Bool.eq_iff_iff]; simp [AssocList.valsList]; grind

theorem mapM_find {α κ} [BEq κ] [LawfulBEq κ] {key : α → κ} {l old : List α} (hl : (l.map key).Nodup) (h : ∀ x ∈ old, x ∈ l) :
    ((old.map key).mapM fun k => l.find? (key · == k)) = some old := by
  have : ∀ x ∈ l, l.find? (key · == key x) = some x := by
    clear h; induction l <;> grind
  induction old <;> simp_all [List.mapM_cons]

/-- `extract` finds the same subgraph, up to the order of its connections. -/
theorem Extracted.extract {Typ} {g old : ExprHigh String Typ} {sub} (h : g.Extracted sub old) (hg : g.Unique) (hs : sub.Nodup) :
    ∃ g₁ g₂, g.extract sub = some (g₁, g₂) ∧ g₁.modules = old.modules ∧ g₁.connections.Perm old.connections := by
  have hr {p : InternalPort String} {f : Entry String Typ → List (InternalPort String)} :
      p ∈ (∅ : PortMap String (InternalPort String)).valsList ++ (old.modules.toList.reverse ++ []).toAssocList.toList.flatMap f ↔
        p ∈ old.modules.toList.flatMap f := by simp [EmptyCollection.emptyCollection, AssocList.valsList]
  have hi : (∅ : PortMapping String).input = ∅ ∧ (∅ : PortMapping String).output = ∅ := ⟨rfl, rfl⟩
  have he : (∅ : AssocList String (PortMapping String × Typ)).toList = [] := rfl
  unfold ExprHigh.extract
  rw [foldlM_extract, ← h.names, mapM_find hg.nodes h.modules]
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, findEntryP?_isSome, foldl_ports, hi, he, hr,
    Option.pure_def, List.partition_eq_filter_filter]
  refine ⟨_, _, rfl, by simp, ?_⟩
  rw [List.perm_ext_iff_of_nodup (hg.outputs.of_map.filter _) (h.nodup_connections hg hs).of_map]
  simp [h.connections, inputs, outputs]

end Extract

/-- The rest of the graph around the expression `e`. -/
def around (rest : ExprHigh Ident Typ) (e : ExprLow Ident Typ) : ExprLow Ident Typ :=
  connects rest.connections (surround rest.modules.toList e)

omit [DecidableEq Ident] in
theorem nodes_isSome {l : List (Entry Ident Typ)} (h : l ≠ []) : ∃ e, nodes l = some e :=
  Option.ne_none_iff_exists'.mp (by simpa)

/-- All ports of the nodes are different. -/
def Distinct (l : List (Entry Ident Typ)) : Prop :=
  l.Pairwise fun x y => inst_disjoint x.2.1 y.2.1 ∧ inst_disjoint y.2.1 x.2.1

theorem splice_perm {Typ} {rest new : ExprHigh String Typ} :
    (rest.splice new).modules.toList.Perm (rest.modules.toList ++ new.modules.toList) := by
  simp only [splice, List.toList_toAssocList]; exact List.reverse_perm _

/-- The result of `splice` implements the new nodes, surrounded by the rest of the graph. -/
theorem splice_around {Typ} [DecidableEq Typ] {rest new : ExprHigh String Typ} {e} (he : new.lower = some e)
    (hd : Distinct (rest.modules.toList ++ new.modules.toList))
    (ha : ∀ x ∈ rest.modules.toList, ∀ c ∈ new.connections, Avoids c x.2.1) :
    ∃ e', (rest.splice new).lower = some e' ∧ ∀ {ε}, Implements ε e' (rest.around e) := by
  rw [lower_eq, Option.map_eq_some_iff] at he
  obtain ⟨n, hn, rfl⟩ := he
  obtain ⟨n', hn'⟩ : ∃ n', nodes (rest.splice new).modules.toList = some n' := by
    apply nodes_isSome; intro h; simp_all [splice]
  refine ⟨connects (rest.splice new).connections n', by simp [lower_eq, hn'], fun {ε} => ?_⟩
  have h₁ := (nodes_perm splice_perm hd _ _ (nodes_append hn) hn').connects (ε := ε) (rest.splice new).connections
  have h₂ := (hoist (ε := ε) (e := n) ha).1.connects rest.connections
  rw [← connects_append] at h₂
  exact h₁.trans h₂

/-- The pattern implements the subgraph, and it is well-formed and well-typed. -/
theorem pattern_implements [DecidableEq Typ] {old pat : ExprHigh Ident Typ} {e e' n n'}
    (he : old.lower = some e) (he' : pat.lower = some e') (hc : pat.connections.Perm old.connections)
    (hn : nodes old.modules.toList = some n) (hn' : nodes pat.modules.toList = some n') (h : n.check_eq n') :
    Implements ε e' e := by
  simp only [lower_eq, hn, hn', Option.map_some, Option.some.injEq] at he he'
  subst he he'
  refine (Implements.connects_perm hc).trans (.connects (fun hf ht => ?_) _)
  grind [check_eq_well_formed, eq_check_well_typed, check_eq_refines2, well_formed_implies_wf]

theorem around_wf {rest : ExprHigh Ident Typ} {e : ExprLow Ident Typ} :
    ((rest.around e).well_formed ε → e.well_formed ε) ∧ ((rest.around e).well_typed ε → e.well_typed ε) := by
  unfold around connects surround
  induction rest.connections with
  | nil => induction rest.modules.toList <;> simp_all [well_formed_product, ExprLow.well_typed]
  | cons => simp_all [well_formed_connect, ExprLow.well_typed]

theorem Unique.distinct {Typ} {g : ExprHigh String Typ} (h : g.Unique) {l} (hp : g.modules.toList.Perm l) : Distinct l := by
  have hi := (hp.portOwners.map _).nodup_iff.mp h.inputOwners
  have ho := (hp.portOwners.map _).nodup_iff.mp h.outputOwners
  simp only [map_portOwners, List.nodup_flatMap] at hi ho
  refine (hi.2.and ho.2).imp fun ⟨h₁, h₂⟩ => ?_
  simp only [Function.onFun, List.Disjoint] at h₁ h₂
  simp only [inst_disjoint, AssocList.disjoint_vals, List.inter, Bool.decide_and, Bool.and_eq_true,
    decide_eq_true_eq, List.filter_eq_nil_iff, List.elem_eq_mem]
  grind

namespace Extracted

variable {Typ : Type _} {g old new : ExprHigh String Typ} {sub}

/-- The connections of the subgraph do not have an endpoint in the rest of the graph. -/
theorem avoids_old (h : g.Extracted sub old) (hg : g.Unique) (hs : sub.Nodup) :
    ∀ y ∈ (g.without old).modules.toList, ∀ c ∈ old.connections, Avoids c y.2.1 := by
  have hp := h.perm_modules hg hs
  have hi := (hp.portOwners.map _).nodup_iff.mp hg.inputOwners
  have ho := (hp.portOwners.map _).nodup_iff.mp hg.outputOwners
  simp only [map_portOwners, List.flatMap_append, List.nodup_append', List.Disjoint] at hi ho
  intro y hy c hc
  have := (h.connections c).mp hc
  grind [Avoids, inputs, outputs]

theorem avoids_new {l : GraphLookup String Typ} (h : g.Extracted sub old) (hg : g.Unique) (hl : l.For g) (hf : l.Fresh sub old new) :
    ∀ y ∈ (g.without old).modules.toList, ∀ c ∈ new.connections, Avoids c y.2.1 := by
  have hp := h.perm_modules hg hf.sub_nodup
  have hs := h.mem_modules hg
  intro y hy c hc
  have hf := hf.connections c hc
  simp only [GraphLookup.freeConnection, Bool.and_eq_true] at hf
  have ho := GraphLookup.freeIn_spec ⟨hg.outputOwners, hl.outputOwner⟩ hp hs hf.1
  have hi := GraphLookup.freeIn_spec ⟨hg.inputOwners, hl.inputOwner⟩ hp hs hf.2
  simp only [map_portOwners, List.mem_flatMap] at ho hi
  grind [Avoids]

/-- The graph is the subgraph, surrounded by the rest of the graph. -/
theorem around_old [DecidableEq Typ] {ε : Env String Typ} (h : g.Extracted sub old) (hg : g.Unique) (hs : sub.Nodup) {e e_old}
    (he : g.lower = some e) (ho : old.lower = some e_old) : Implements ε ((g.without old).around e_old) e := by
  rw [lower_eq, Option.map_eq_some_iff] at he ho
  obtain ⟨n, hn, rfl⟩ := he
  obtain ⟨n₁, hn₁, rfl⟩ := ho
  have hp := (h.perm_modules hg hs).trans List.perm_append_comm
  have hc := (h.perm_connections hg hs).trans List.perm_append_comm
  have h₁ := (hoist (ε := ε) (e := n₁) (h.avoids_old hg hs)).2.connects (g.without old).connections
  have h₂ := Implements.connects_perm (ε := ε) (e := surround (g.without old).modules.toList n₁) hc.symm
  have h₃ := (nodes_perm hp.symm (hg.distinct (.refl _)) _ _ hn (nodes_append hn₁)).connects (ε := ε) g.connections
  rw [connects_append] at h₂
  grind [Implements.trans, around]

end Extracted

end ExprHigh

namespace IndexedGraph

open ExprLow ExprHigh

variable {Typ : Type _} {g g' : IndexedGraph Typ}

/--
Replacing the nodes `old` by the nodes `new` implements the graph if `new` implements the pattern, which is well-formed
and well-typed if the graph is.
-/
theorem splice_correct [DecidableEq Typ] {sub} {old pat new : ExprHigh String Typ}
    {e e_old e_pat e_new : ExprLow String Typ} (h : g.splice sub new = some g') (hx : g.lookup.extract sub = some old)
    (hq : old.isPattern pat) (he : g.graph.lower = some e) (ho : old.lower = some e_old) (hp : pat.lower = some e_pat)
    (hn : new.lower = some e_new) :
    (∀ {ε}, e.well_formed ε → e.well_typed ε → e_pat.well_formed ε ∧ e_pat.well_typed ε) ∧
    ∃ e', g'.graph.lower = some e' ∧ ∀ {ε}, Implements ε e_new e_pat → Implements ε e' e := by
  obtain ⟨_, hx', hf, hg⟩ := splice_eq_some h
  cases hx.symm.trans hx'
  have hx := g.lookup_for.extracted hx
  obtain ⟨n, n', hc, hn₁, hn₂, hq⟩ : ∃ n n', pat.connections.Perm old.connections ∧
      nodes old.modules.toList = some n ∧ nodes pat.modules.toList = some n' ∧ n.check_eq n' := by
    simp only [isPattern, Bool.and_eq_true, List.isPerm_iff] at hq
    grind
  have hr {ε} : Implements ε ((g.graph.without old).around e_old) e := hx.around_old g.unique hf.sub_nodup he ho
  have hi {ε} : Implements ε e_pat e_old := pattern_implements ho hp hc hn₁ hn₂ hq
  have hd : Distinct ((g.graph.without old).modules.toList ++ new.modules.toList) :=
    g'.unique.distinct (hg ▸ splice_perm)
  obtain ⟨e', hl', hi'⟩ := splice_around hn hd (hx.avoids_new g.unique g.lookup_for hf)
  refine ⟨fun hf ht => ?_, e', hg ▸ hl', fun h => hi'.trans (.trans (((h.trans hi).surround _).connects _) hr)⟩
  have h₁ := hr hf ht
  have h₂ := hi (around_wf.1 h₁.1) (around_wf.2 h₁.2.1)
  simp [h₂]

end IndexedGraph

end Graphiti
