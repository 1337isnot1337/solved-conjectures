import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fintype.Lattice

/-!
# Tree-decompositions

Definitions and standard facts about treewidth that are used in
`Conjectures.NearestNeighbourProducts`:

* `exists_bag_of_pairwise`: finitely many subtrees that meet pairwise have a common node;
* `exists_bag_touching`: finitely many connected sets of vertices that touch pairwise all meet
  a common bag;
* `HasWidthAtMost.glue`: a clique-sum has treewidth at most `k` if both parts have;
* `HasWidthAtMost.eliminate`: adding a vertex whose neighbours lie in a clique of size at most `k`.

The definitions and the lemmas about the ancestor order of a rooted tree are stated here in full, so
that this module does not depend on other modules about treewidth.
-/

namespace NearestNeighbourProducts

open SimpleGraph Relation
open scoped Classical

universe u v

/-- A tree-decomposition of a graph `G` with node set `ι`: a tree with a finite set of vertices, the
bag, at each node, such that the nodes whose bags contain a given vertex induce a nonempty connected
subgraph of the tree, and both ends of every edge lie in a common bag. -/
structure TreeDecomposition {V : Type u} (G : SimpleGraph V) (ι : Type v) where
  /-- The tree. -/
  tree : SimpleGraph ι
  isTree : tree.IsTree
  /-- The bag at a node. -/
  bag : ι → Finset V
  connected : ∀ v, (tree.induce {i | v ∈ bag i}).Connected
  edge : ∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i

/-- `G` has a tree-decomposition with a finite tree and at most `k + 1` vertices in every bag. For a
finite graph this says that the treewidth is at most `k`. -/
def HasWidthAtMost {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (D : TreeDecomposition G ι), ∀ i, (D.bag i).card ≤ k + 1

/-- The treewidth of a finite graph: the least `k` such that `G` has a tree-decomposition with at
most `k + 1` vertices in every bag. -/
noncomputable def treewidth {V : Type u} (G : SimpleGraph V) : ℕ := sInf {k | HasWidthAtMost G k}

lemma HasWidthAtMost.mono {V : Type u} {G : SimpleGraph V} {k l : ℕ} (h : HasWidthAtMost G k)
    (hkl : k ≤ l) : HasWidthAtMost G l := by
  obtain ⟨ι, hι, D, hD⟩ := h
  exact ⟨ι, hι, D, fun i => (hD i).trans (by omega)⟩

/-- A graph with at most `k + 1` vertices has treewidth at most `k`. -/
lemma hasWidthAtMost_of_card {V : Type u} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (h : Nat.card V ≤ k + 1) : HasWidthAtMost G k := by
  have := Fintype.ofFinite V
  refine ⟨Unit, inferInstance, ⟨⊥, IsTree.of_subsingleton, fun _ => Finset.univ,
      fun v => ?_, fun u v _ => ⟨(), Finset.mem_univ _, Finset.mem_univ _⟩⟩, fun _ => ?_⟩
  · have : Nonempty {i : Unit | v ∈ (Finset.univ : Finset V)} := ⟨⟨(), Finset.mem_univ v⟩⟩
    exact (IsTree.of_subsingleton).connected
  · rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]

/-- For finite graphs the minimum in the definition of the treewidth is attained. -/
lemma treewidth_le_iff {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    treewidth G ≤ k ↔ HasWidthAtMost G k := by
  have hne : {k | HasWidthAtMost G k}.Nonempty :=
    ⟨Nat.card V, hasWidthAtMost_of_card G (Nat.le_succ _)⟩
  exact ⟨fun h => (Nat.sInf_mem hne : HasWidthAtMost G (treewidth G)).mono h,
    fun h => Nat.sInf_le h⟩

/-- Treewidth does not increase when passing to a contained graph. -/
lemma HasWidthAtMost.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : HasWidthAtMost H k) (f : V → W) (hf : Function.Injective f)
    (hadj : ∀ x y, G.Adj x y → H.Adj (f x) (f y)) : HasWidthAtMost G k := by
  obtain ⟨ι, hι, D, hD⟩ := h
  refine ⟨ι, hι, ⟨D.tree, D.isTree, fun i => (D.bag i).preimage f hf.injOn, fun v => ?_,
    fun x y hxy => ?_⟩, fun i => ?_⟩
  · have : {i | v ∈ (D.bag i).preimage f hf.injOn} = {i | f v ∈ D.bag i} := by
      ext i; simp
    rw [this]; exact D.connected (f v)
  · simpa using D.edge _ _ (hadj x y hxy)
  · refine (Finset.card_le_card_of_injOn f (fun x hx => ?_) hf.injOn).trans (hD i)
    simpa using hx

/-! ## Subtrees of a tree -/

section Tree

variable {ι : Type*} {T : SimpleGraph ι}

/-- `a` lies on the path from the root `r` to `b`. -/
def Above (T : SimpleGraph ι) (r a b : ι) : Prop := T.dist r a + T.dist a b = T.dist r b

lemma dist_add_of_mem {a b x : ι} {p : T.Walk a b} (hp : p.length = T.dist a b)
    (hx : x ∈ p.support) : T.dist a x + T.dist x b = T.dist a b := by
  obtain ⟨q, s, rfl⟩ := Walk.mem_support_iff_exists_append.1 hx
  rw [Walk.length_append] at hp
  have h1 := dist_le q
  have h2 := dist_le s
  have h3 := (Walk.reachable q).dist_triangle_left (w := b)
  omega

lemma length_eq_dist (hT : T.IsTree) {a b : ι} {p : T.Walk a b} (hp : p.IsPath) :
    p.length = T.dist a b := by
  obtain ⟨q, hq, hq'⟩ := hT.connected.exists_path_of_dist a b
  have := (hT.isAcyclic.subsingleton_path a b).elim ⟨p, hp⟩ ⟨q, hq⟩
  rw [← hq', show p = q from congrArg Subtype.val this]

lemma mem_of_dist_add (hT : T.IsTree) {a b x : ι} {p : T.Walk a b} (hp : p.IsPath)
    (hx : T.dist a x + T.dist x b = T.dist a b) : x ∈ p.support := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist a x
  obtain ⟨s, hs⟩ := hT.connected.exists_walk_length_eq_dist x b
  have hqs : (q.append s).IsPath := Walk.isPath_of_length_eq_dist _ (by
    rw [Walk.length_append]; omega)
  have := (hT.isAcyclic.subsingleton_path a b).elim ⟨p, hp⟩ ⟨_, hqs⟩
  rw [show p = q.append s from congrArg Subtype.val this, Walk.mem_support_append_iff]
  exact Or.inl q.end_mem_support

lemma above_chain (hT : T.IsTree) {r a b c : ι} (h : Above T r a c) (h' : Above T r b c) :
    Above T r a b ∨ Above T r b a := by
  obtain ⟨p, hp, hp'⟩ := hT.connected.exists_path_of_dist r c
  have ha := mem_of_dist_add hT hp h
  have hb := mem_of_dist_add hT hp h'
  obtain ⟨q, s, rfl⟩ := Walk.mem_support_iff_exists_append.1 ha
  rcases (Walk.mem_support_append_iff _ _).1 hb with hb | hb
  · exact Or.inr (dist_add_of_mem (length_eq_dist hT hp.of_append_left) hb)
  · have := dist_add_of_mem (length_eq_dist hT hp.of_append_right) hb
    unfold Above at *
    left; omega

/-- A connected set `C` of nodes contains the path between any two of its nodes. -/
lemma mem_of_between (hT : T.IsTree) {C : Set ι} (hC : (T.induce C).Connected) {a b x : ι}
    (ha : a ∈ C) (hb : b ∈ C) (hx : T.dist a x + T.dist x b = T.dist a b) : x ∈ C := by
  obtain ⟨p, hp⟩ := (hC.preconnected ⟨a, ha⟩ ⟨b, hb⟩).exists_isPath
  have := mem_of_dist_add hT
    (Walk.IsPath.map (f := (Embedding.induce C).toHom) Subtype.val_injective hp) hx
  rw [Walk.support_map, List.mem_map] at this
  obtain ⟨y, _, rfl⟩ := this
  exact y.2

/-- A nonempty connected set of nodes has a highest node. -/
lemma exists_highest (hT : T.IsTree) (r : ι) {C : Set ι} (hC : (T.induce C).Connected) :
    ∃ t ∈ C, ∀ x ∈ C, Above T r t x := by
  obtain ⟨⟨a, ha⟩⟩ := hC.nonempty
  obtain ⟨t, ht, hmin⟩ : ∃ t ∈ C, ∀ x ∈ C, T.dist r t ≤ T.dist r x := by
    have hne : (T.dist r '' C).Nonempty := ⟨_, a, ha, rfl⟩
    obtain ⟨t, ht, h⟩ := Nat.sInf_mem hne
    exact ⟨t, ht, fun x hx => h ▸ Nat.sInf_le ⟨x, hx, rfl⟩⟩
  refine ⟨t, ht, fun x hx => ?_⟩
  obtain ⟨p, hp, hp'⟩ := hT.connected.exists_path_of_dist r t
  obtain ⟨q, hq, hq'⟩ := hT.connected.exists_path_of_dist t x
  have hpath : (p.append q).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hp, hq.tail, fun y hy hy' => ?_⟩
    have h1 := dist_add_of_mem hp' hy
    have hyC := mem_of_between hT hC ht hx (dist_add_of_mem hq' (List.mem_of_mem_tail hy'))
    have h2 := hmin y hyC
    have h3 : y = t := (hT.connected.dist_eq_zero_iff).1 (by omega)
    subst h3
    have := hq.support_nodup
    rw [← Walk.cons_tail_support] at this
    exact (List.nodup_cons.1 this).1 hy'
  have := length_eq_dist hT hpath
  rw [Walk.length_append] at this
  unfold Above; omega

/-- The Helly property: finitely many connected sets of nodes that meet pairwise have a common
node. -/
lemma exists_common_node (hT : T.IsTree) {κ : Type*} [Finite κ] (C : κ → Set ι)
    (hC : ∀ a, (T.induce (C a)).Connected) (hmeet : ∀ a b, (C a ∩ C b).Nonempty) :
    ∃ i, ∀ a, i ∈ C a := by
  obtain ⟨r⟩ := hT.connected.nonempty
  cases isEmpty_or_nonempty κ with
  | inl h => exact ⟨r, fun a => h.elim a⟩
  | inr h =>
    choose t ht htop using fun a => exists_highest hT r (hC a)
    obtain ⟨a, ha⟩ := Finite.exists_max fun a => T.dist r (t a)
    refine ⟨t a, fun b => ?_⟩
    obtain ⟨x, hxa, hxb⟩ := hmeet a b
    have h1 := htop a x hxa
    have h2 := htop b x hxb
    have h3 := ha b
    have h5 : T.dist (t a) (t b) = T.dist (t b) (t a) := T.dist_comm
    refine mem_of_between hT (hC b) (ht b) hxb ?_
    rcases above_chain hT h1 h2 with h4 | h4 <;> unfold Above at * <;> omega

/-- The image of a connected set of nodes under a homomorphism is connected. -/
lemma connected_image {ι' : Type*} {T' : SimpleGraph ι'} (f : ι → ι')
    (hf : ∀ a b, T.Adj a b → T'.Adj (f a) (f b)) {C : Set ι} (hC : (T.induce C).Connected) :
    (T'.induce (f '' C)).Connected := by
  let g : T.induce C →g T'.induce (f '' C) :=
    ⟨fun x => ⟨f x, x, x.2, rfl⟩, fun {a b} h => hf _ _ h⟩
  refine hC.map g ?_
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

/-- In a disjoint union of two graphs, a connection between two vertices of the first graph that
avoids an edge stays in the first graph. -/
lemma reachable_of_sum {ι' : Type*} {T' : SimpleGraph ι'} {a b x : ι} {y : ι ⊕ ι'}
    (h : ((T ⊕g T').deleteEdges {s(.inl a, .inl b)}).Reachable (.inl x) y) :
    ∃ z, y = .inl z ∧ (T.deleteEdges {s(a, b)}).Reachable x z := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨x, rfl, .refl _⟩
  | @tail c d _ hcd ih =>
    obtain ⟨z, rfl, hz⟩ := ih
    rw [deleteEdges_adj] at hcd
    rcases d with d | d
    · refine ⟨d, rfl, hz.trans (Adj.reachable ?_)⟩
      rw [deleteEdges_adj]
      simpa using hcd
    · exact absurd hcd.1 (not_adj_sum_inl_inr _ _)

lemma not_reachable_sum_deleteEdges {ι' : Type*} {T' : SimpleGraph ι'} {a b : ι}
    (h : T.IsAcyclic) (hab : T.Adj a b) :
    ¬ ((T ⊕g T').deleteEdges {s(.inl a, .inl b)}).Reachable (.inl a) (.inl b) := by
  intro hr
  obtain ⟨z, hz, hr⟩ := reachable_of_sum hr
  obtain rfl := Sum.inl.inj hz
  exact isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 h hab) hr

/-- A disjoint union of two forests is a forest. -/
lemma isAcyclic_sum {ι' : Type*} {T' : SimpleGraph ι'} (h : T.IsAcyclic) (h' : T'.IsAcyclic) :
    (T ⊕g T').IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro (a | a) (b | b) hab
  · exact isBridge_iff.2 (not_reachable_sum_deleteEdges h (sum_adj_inl.1 hab))
  · exact absurd hab (not_adj_sum_inl_inr _ _)
  · exact absurd hab.symm (not_adj_sum_inl_inr _ _)
  · refine isBridge_iff.2 fun hr =>
      not_reachable_sum_deleteEdges (T' := T) h' (sum_adj_inr.1 hab) ?_
    refine (hr.map (G' := (T' ⊕g T).deleteEdges {s(.inl a, .inl b)}) ⟨Sum.swap, ?_⟩)
    rintro (x | x) (y | y) hxy <;> rw [deleteEdges_adj] at hxy ⊢ <;>
      first | (simp at hxy; done) | simpa using hxy

end Tree

/-! ## Connected sets of vertices and bags -/

/-- `y` can be reached from `x` by steps along edges into `K`. -/
def Conn {V : Type*} (G : SimpleGraph V) (K : Set V) : V → V → Prop :=
  ReflTransGen fun a b => G.Adj a b ∧ b ∈ K

variable {V : Type u} {G : SimpleGraph V} {ι : Type v}

/-- The nodes whose bags meet a connected set of vertices form a connected set. -/
lemma TreeDecomposition.connected_meet (D : TreeDecomposition G ι) {U : Set V} {u : V}
    (hu : u ∈ U) (hU : ∀ x ∈ U, Conn G U u x) :
    (D.tree.induce {i | ∃ x ∈ U, x ∈ D.bag i}).Connected := by
  have key : ∀ x, Conn G U u x → ∃ C : Set ι, C ⊆ {i | ∃ x ∈ U, x ∈ D.bag i} ∧
      (D.tree.induce C).Connected ∧ {i | u ∈ D.bag i} ⊆ C ∧ {i | x ∈ D.bag i} ⊆ C := by
    intro x hx
    induction hx with
    | refl => exact ⟨_, fun i hi => ⟨u, hu, hi⟩, D.connected u, le_rfl, le_rfl⟩
    | @tail a b _ hab ih =>
      obtain ⟨C, h1, h2, h3, h4⟩ := ih
      obtain ⟨i, hi, hi'⟩ := D.edge _ _ hab.1
      exact ⟨C ∪ {i | b ∈ D.bag i}, Set.union_subset h1 fun i hi => ⟨b, hab.2, hi⟩,
        induce_union_connected h2.preconnected (D.connected b).preconnected ⟨i, h4 hi, hi'⟩,
        h3.trans Set.subset_union_left, Set.subset_union_right⟩
  obtain ⟨⟨i, hi⟩⟩ := (D.connected u).nonempty
  refine (connected_iff_exists_forall_reachable _).2 ⟨⟨i, u, hu, hi⟩, ?_⟩
  rintro ⟨j, x, hx, hj⟩
  obtain ⟨C, h1, h2, h3, h4⟩ := key x (hU x hx)
  exact (h2.preconnected ⟨i, h3 hi⟩ ⟨j, h4 hj⟩).map (induceHomOfLE _ h1).toHom

/-- Finitely many connected sets of vertices that touch pairwise all meet a common bag. -/
lemma TreeDecomposition.exists_bag_touching (D : TreeDecomposition G ι) {κ : Type*} [Finite κ]
    (U : κ → Set V) (hU : ∀ a, ∃ u ∈ U a, ∀ x ∈ U a, Conn G (U a) u x)
    (ht : ∀ a b, ∃ x ∈ U a, ∃ y ∈ U b, x = y ∨ G.Adj x y) :
    ∃ i, ∀ a, ∃ x ∈ U a, x ∈ D.bag i := by
  refine exists_common_node D.isTree (fun a => {i | ∃ x ∈ U a, x ∈ D.bag i}) (fun a => ?_) ?_
  · obtain ⟨u, hu, h⟩ := hU a
    exact D.connected_meet hu h
  · intro a b
    obtain ⟨x, hx, y, hy, rfl | h⟩ := ht a b
    · obtain ⟨⟨i, hi⟩⟩ := (D.connected x).nonempty
      exact ⟨i, ⟨x, hx, hi⟩, ⟨x, hy, hi⟩⟩
    · obtain ⟨i, hi, hi'⟩ := D.edge _ _ h
      exact ⟨i, ⟨x, hx, hi⟩, ⟨y, hy, hi'⟩⟩

/-- Every finite clique is contained in a bag. -/
lemma TreeDecomposition.exists_bag_clique (D : TreeDecomposition G ι) {K : Set V} (hK : K.Finite)
    (h : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) : ∃ i, ∀ x ∈ K, x ∈ D.bag i := by
  have := hK.to_subtype
  obtain ⟨i, hi⟩ := D.exists_bag_touching (fun a : K => {(a : V)})
    (fun a => ⟨a, rfl, fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact .refl⟩)
    (fun a b => ⟨a, rfl, b, rfl, or_iff_not_imp_left.2 (h a a.2 b b.2)⟩)
  exact ⟨i, fun x hx => by obtain ⟨y, rfl, hy⟩ := hi ⟨x, hx⟩; exact hy⟩

/-! ## Clique-sums -/

/-- If `G` is covered by two graphs that are glued along a set which is a clique in both of them,
then a bound for the treewidth of the two graphs holds for `G`. -/
lemma HasWidthAtMost.glue {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {k : ℕ} (f₁ : V₁ ↪ V) (f₂ : V₂ ↪ V)
    (hcov : ∀ v, v ∈ Set.range f₁ ∨ v ∈ Set.range f₂)
    (hG : ∀ x y, G.Adj x y → (G₁.map f₁).Adj x y ∨ (G₂.map f₂).Adj x y)
    (h₁ : ∀ a b, a ≠ b → f₁ a ∈ Set.range f₂ → f₁ b ∈ Set.range f₂ → G₁.Adj a b)
    (h₂ : ∀ a b, a ≠ b → f₂ a ∈ Set.range f₁ → f₂ b ∈ Set.range f₁ → G₂.Adj a b)
    (w₁ : HasWidthAtMost G₁ k) (w₂ : HasWidthAtMost G₂ k) : HasWidthAtMost G k := by
  obtain ⟨ι₁, _, D₁, hD₁⟩ := w₁
  obtain ⟨ι₂, _, D₂, hD₂⟩ := w₂
  obtain ⟨i₁, hi₁⟩ := D₁.exists_bag_clique (K := {a | f₁ a ∈ Set.range f₂}) (Set.toFinite _)
    fun a ha b hb hab => h₁ a b hab ha hb
  obtain ⟨i₂, hi₂⟩ := D₂.exists_bag_clique (K := {a | f₂ a ∈ Set.range f₁}) (Set.toFinite _)
    fun a ha b hb hab => h₂ a b hab ha hb
  let T := (D₁.tree ⊕g D₂.tree) ⊔ edge (Sum.inl i₁) (Sum.inr i₂)
  have hT : T.IsTree := by
    refine ⟨D₁.isTree.connected.sum_sup_edge D₂.isTree.connected, ?_⟩
    refine IsAcyclic.sup_edge_of_not_reachable (not_reachable_sum_inl_inr _ _) ?_
    exact isAcyclic_sum D₁.isTree.isAcyclic D₂.isTree.isAcyclic
  have hl : ∀ a b, D₁.tree.Adj a b → T.Adj (.inl a) (.inl b) := fun a b h => Or.inl (by simpa)
  have hr : ∀ a b, D₂.tree.Adj a b → T.Adj (.inr a) (.inr b) := fun a b h => Or.inl (by simpa)
  have hlr : T.Adj (.inl i₁) (.inr i₂) := Or.inr (by simp [edge_adj])
  let B : ι₁ ⊕ ι₂ → Finset V :=
    Sum.elim (fun i => (D₁.bag i).map f₁) (fun i => (D₂.bag i).map f₂)
  have hB : ∀ v, {i | v ∈ B i} =
      Sum.inl '' {i | v ∈ (D₁.bag i).map f₁} ∪ Sum.inr '' {i | v ∈ (D₂.bag i).map f₂} := by
    intro v; ext (i | i) <;> simp [B]
  have e₁ : ∀ a, {i | f₁ a ∈ (D₁.bag i).map f₁} = {i | a ∈ D₁.bag i} := by intro a; ext; simp
  have e₂ : ∀ a, {i | f₂ a ∈ (D₂.bag i).map f₂} = {i | a ∈ D₂.bag i} := by intro a; ext; simp
  have c₁ := fun a => connected_image (T' := T) Sum.inl hl (D₁.connected a)
  have c₂ := fun a => connected_image (T' := T) Sum.inr hr (D₂.connected a)
  refine ⟨ι₁ ⊕ ι₂, inferInstance, ⟨T, hT, B, fun v => ?_, fun x y hxy => ?_⟩, ?_⟩
  · rw [hB]
    by_cases hv₁ : v ∈ Set.range f₁
    · obtain ⟨a, rfl⟩ := hv₁
      by_cases hv₂ : f₁ a ∈ Set.range f₂
      · obtain ⟨b, hb⟩ := hv₂
        have hb₂ : {i | f₁ a ∈ (D₂.bag i).map f₂} = {i | b ∈ D₂.bag i} := by rw [← hb, e₂]
        rw [e₁, hb₂]
        have m₁ : Sum.inl i₁ ∈ Sum.inl (β := ι₂) '' {i | a ∈ D₁.bag i} :=
          ⟨i₁, hi₁ a ⟨b, hb⟩, rfl⟩
        have m₂ : Sum.inr i₂ ∈ Sum.inr (α := ι₁) '' {i | b ∈ D₂.bag i} :=
          ⟨i₂, hi₂ b ⟨a, hb.symm⟩, rfl⟩
        have h := induce_union_connected (induce_union_connected (c₁ a).preconnected
          (induce_pair_connected_of_adj hlr).preconnected ⟨_, m₁, by simp⟩).preconnected
          (c₂ b).preconnected ⟨_, Or.inr (by simp), m₂⟩
        have e₁' := Set.insert_eq_of_mem (Set.mem_union_left
          (Sum.inr '' {i | b ∈ D₂.bag i}) m₁)
        have e₂' := Set.insert_eq_of_mem (Set.mem_union_right
          (Sum.inl '' {i | a ∈ D₁.bag i}) m₂)
        rwa [Set.union_insert, Set.union_singleton, Set.insert_union, Set.insert_union,
          e₂', e₁'] at h
      · have : {i | f₁ a ∈ (D₂.bag i).map f₂} = ∅ := by
          ext i
          simp only [Set.mem_ofPred_eq, Finset.mem_map, Set.mem_empty_iff_false, iff_false]
          rintro ⟨b, _, hb⟩; exact hv₂ ⟨b, hb⟩
        rw [e₁, this, Set.image_empty, Set.union_empty]; exact c₁ a
    · obtain ⟨b, rfl⟩ := (hcov v).resolve_left hv₁
      have : {i | f₂ b ∈ (D₁.bag i).map f₁} = ∅ := by
        ext i
        simp only [Set.mem_ofPred_eq, Finset.mem_map, Set.mem_empty_iff_false, iff_false]
        rintro ⟨a, _, ha⟩; exact hv₁ ⟨a, ha⟩
      rw [e₂, this, Set.image_empty, Set.empty_union]; exact c₂ b
  · rcases hG x y hxy with h | h
    · obtain ⟨-, a, b, hab, rfl, rfl⟩ := h
      obtain ⟨i, hi⟩ := D₁.edge a b hab
      exact ⟨.inl i, by simpa [B] using hi⟩
    · obtain ⟨-, a, b, hab, rfl, rfl⟩ := h
      obtain ⟨i, hi⟩ := D₂.edge a b hab
      exact ⟨.inr i, by simpa [B] using hi⟩
  · rintro (i | i)
    · simpa [B] using hD₁ i
    · simpa [B] using hD₂ i

/-- Let `v` be a vertex outside a finite set `S` of vertices whose neighbours in `S` (in the graph
`G'`) lie in a set of at most `k` vertices that is a clique in a graph `G`. If `G` contains the
graph that `G'` induces on `S`, and the treewidth of `G` on `S` is at most `k`, then so is the
treewidth of `G'` on `S ∪ {v}`. -/
lemma HasWidthAtMost.eliminate {G' : SimpleGraph V} {S K : Finset V} {v : V} {k : ℕ} (hv : v ∉ S)
    (hKS : K ⊆ S) (hKk : K.card ≤ k) (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y)
    (hN : ∀ x ∈ S, G'.Adj v x → x ∈ K) (hle : ∀ x ∈ S, ∀ y ∈ S, G'.Adj x y → G.Adj x y)
    (h : HasWidthAtMost (G.induce (S : Set V)) k) :
    HasWidthAtMost (G'.induce (insert v S : Set V)) k := by
  have hsub : (K : Set V) ⊆ S := by exact_mod_cast hKS
  let f₁ : (S : Set V) ↪ (insert v S : Set V) :=
    ⟨fun x => ⟨x, Set.mem_insert_of_mem _ x.2⟩, fun x y h => Subtype.ext (congrArg (·.1) h)⟩
  let f₂ : (insert v K : Set V) ↪ (insert v S : Set V) :=
    ⟨fun x => ⟨x, Set.insert_subset_insert hsub x.2⟩, fun x y h =>
      Subtype.ext (congrArg (·.1) h)⟩
  have fin₂ : Finite (insert v K : Set V) := ((Finset.finite_toSet K).insert v).to_subtype
  have r₂ : ∀ a : (S : Set V), f₁ a ∈ Set.range f₂ → (a : V) ∈ K := by
    rintro a ⟨⟨b, hb⟩, hab⟩
    have hab' : b = a := congrArg (·.1) hab
    rcases hb with rfl | hb
    · exact absurd (hab' ▸ a.2 : b ∈ (S : Set V)) (by simpa using hv)
    · exact hab' ▸ hb
  refine HasWidthAtMost.glue (G₁ := G.induce (S : Set V)) (G₂ := ⊤) f₁ f₂ ?_ ?_ ?_ ?_ h ?_
  · rintro ⟨x, rfl | hx⟩
    · exact Or.inr ⟨⟨x, Set.mem_insert _ _⟩, rfl⟩
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' : G'.Adj x y := hxy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd hxy' (G'.irrefl)
    · exact Or.inr ⟨hxy.ne, ⟨x, Set.mem_insert _ _⟩, ⟨y, Set.mem_insert_of_mem _ (hN y hy hxy')⟩,
        fun h => hxy'.ne (congrArg (·.1) h), rfl, rfl⟩
    · exact Or.inr ⟨hxy.ne, ⟨x, Set.mem_insert_of_mem _ (hN x hx hxy'.symm)⟩,
        ⟨y, Set.mem_insert _ _⟩,
        fun h => hxy'.ne (congrArg (·.1) h), rfl, rfl⟩
    · exact Or.inl ⟨hxy.ne, ⟨x, hx⟩, ⟨y, hy⟩, hle x hx y hy hxy', rfl, rfl⟩
  · exact fun a b hab ha hb => hK a (r₂ a ha) b (r₂ b hb) fun h => hab (Subtype.ext h)
  · exact fun a b hab _ _ => hab
  · refine hasWidthAtMost_of_card _ ?_
    have : (insert v K : Set V) = ((insert v K : Finset V) : Set V) := by simp
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact (Finset.card_insert_le _ _).trans (by omega)

end NearestNeighbourProducts
