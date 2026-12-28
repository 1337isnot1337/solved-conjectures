import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Order.PiLex

/-!
# Optimal tree-decompositions for graphs of maximum degree four

Hendrey and Wood (*Optimal tree-decompositions with bags of bounded treewidth*, arXiv 2511.22196,
Problem 1) ask for a constant `c` such that every graph of maximum degree at most four has an
optimal tree-decomposition in which every bag has treewidth at most `c`. This file proves that
`c = 4` works and that no smaller constant does, following
`results/optimal-tree-decompositions-degree-four/PROOF.md`.

* `TreeDecomposition.exists_basic`, `TreeDecomposition.Basic.optimal`: basic tree-decompositions
  exist and are optimal.
* `TreeDecomposition.lemma_one_both`, `TreeDecomposition.lemma_two`: Lemmas 1 and 2.
* `TreeDecomposition.adhesion_maxDegree`: Remark 1.
* `TreeDecomposition.Basic.treewidth_bag_le_four`: the bound for every basic tree-decomposition.
* `exists_optimal_bags_treewidth_le_four`: the theorem.
* `exists_bag_K5`, `four_isLeast`: the constant four is best possible.

The written proof uses that a graph with a `K₄` minor has four vertices of degree at least three.
Here `hasTD_two` constructs the tree-decomposition of width at most two directly, by eliminating
vertices that have at most two neighbours.
-/

namespace OptimalTreeDecompositions

open SimpleGraph
open scoped Classical

universe u

/-! ## Definitions -/

/-- A tree-decomposition of a graph `G`: a finite tree with a finite bag of vertices at each node,
such that the nodes whose bags contain a given vertex induce a nonempty connected subgraph of the
tree, and both ends of every edge lie in a common bag. -/
structure TreeDecomposition {V : Type u} (G : SimpleGraph V) where
  /-- The nodes of the tree. -/
  Node : Type
  [fintypeNode : Fintype Node]
  /-- The tree. -/
  tree : SimpleGraph Node
  isTree : tree.IsTree
  /-- The bag at a node. -/
  bag : Node → Finset V
  connected : ∀ v, (tree.induce {x | v ∈ bag x}).Connected
  edge : ∀ v w, G.Adj v w → ∃ x, v ∈ bag x ∧ w ∈ bag x

attribute [instance] TreeDecomposition.fintypeNode

namespace TreeDecomposition

variable {V : Type u} {G : SimpleGraph V}

/-- The largest size of a bag. -/
def maxBag (D : TreeDecomposition G) : ℕ := Finset.univ.sup fun x => (D.bag x).card

/-- The width: the largest size of a bag minus one. It is an integer, so that a decomposition
with only empty bags has width `-1`. -/
def width (D : TreeDecomposition G) : ℤ := (D.maxBag : ℤ) - 1

/-- The number of bags of size `i`. -/
noncomputable def bagCount (D : TreeDecomposition G) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun x => (D.bag x).card = i).card

/-- The vector `(n_{|V|}(D), …, n_1(D))` of numbers of bags of each positive size, with the
lexicographic order. -/
noncomputable def sizeVector [Fintype V] (D : TreeDecomposition G) :
    Lex (Fin (Fintype.card V) → ℕ) :=
  toLex fun k => D.bagCount (Fintype.card V - k)

/-- A tree-decomposition is basic if its size vector is lexicographically minimal among all
tree-decompositions of the graph. -/
def Basic [Fintype V] (D : TreeDecomposition G) : Prop :=
  ∀ D' : TreeDecomposition G, D.sizeVector ≤ D'.sizeVector

end TreeDecomposition

/-- The treewidth of a finite graph: the smallest width of a tree-decomposition. The graph without
vertices has treewidth `-1`. An infinite graph has no tree-decomposition in the sense above, and then
the value `-1` has no meaning. -/
noncomputable def treewidth {V : Type u} (G : SimpleGraph V) : ℤ :=
  (sInf (Set.range (TreeDecomposition.maxBag (G := G))) : ℕ) - 1

/-- A tree-decomposition is optimal if its width is the treewidth of the graph. -/
def TreeDecomposition.Optimal {V : Type u} {G : SimpleGraph V} (D : TreeDecomposition G) : Prop :=
  D.width = treewidth G

/-- For an edge `xy` of the tree `T`, the nodes in the component of `T - xy` that contains `x`. -/
def side {N : Type*} (T : SimpleGraph N) (x y : N) : Set N :=
  {z | (T.deleteEdges {s(x, y)}).Reachable x z}

/-- The union `V_{x,y}` of the bags on the side of `x` of the edge `xy`. -/
def TreeDecomposition.sideUnion {V : Type u} {G : SimpleGraph V} (D : TreeDecomposition G)
    (x y : D.Node) : Set V :=
  {v | ∃ z ∈ side D.tree x y, v ∈ D.bag z}

/-! ## Trees -/

section Trees

variable {N M : Type*}

lemma connected_of_map {A : SimpleGraph N} {B : SimpleGraph M} (hA : A.Connected) (f : N → M)
    (hf : ∀ a b, A.Adj a b → B.Reachable (f a) (f b))
    (hs : ∀ b, ∃ a, B.Reachable (f a) b) : B.Connected := by
  have key : ∀ a b, B.Reachable (f a) (f b) := by
    intro a b
    obtain ⟨p⟩ := hA.preconnected a b
    induction p with
    | nil => exact Reachable.refl _
    | cons h _ ih => exact (hf _ _ h).trans ih
  have := hA.nonempty
  refine { preconnected := fun a b => ?_, nonempty := this.map f }
  obtain ⟨a', ha⟩ := hs a
  obtain ⟨b', hb⟩ := hs b
  exact (ha.symm.trans (key a' b')).trans hb

variable {T : SimpleGraph N} {x y : N}

lemma self_mem_side : x ∈ side T x y := Reachable.refl _

lemma side_step {i j : N} (h : T.Adj i j) (hi : i ∈ side T x y) (hne : s(i, j) ≠ s(x, y)) :
    j ∈ side T x y := by
  refine Reachable.trans (show (T.deleteEdges {s(x, y)}).Reachable x i from hi)
    (Adj.reachable ?_)
  simpa [deleteEdges_adj, h] using hne

lemma side_cover (hT : T.IsTree) (z : N) : z ∈ side T x y ∨ z ∈ side T y x := by
  obtain ⟨p⟩ := hT.connected.preconnected z x
  induction p with
  | nil => exact Or.inl self_mem_side
  | @cons a b c h _ ih =>
    by_cases hne : s(b, a) = s(c, y)
    · rcases Sym2.eq_iff.1 hne with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr (h2 ▸ self_mem_side)
      · exact Or.inl (h2 ▸ self_mem_side)
    · rcases ih with h' | h'
      · exact Or.inl (side_step h.symm h' hne)
      · exact Or.inr (side_step h.symm h' (by rwa [Sym2.eq_swap (a := y)]))

lemma side_disj (hT : T.IsTree) (hxy : T.Adj x y) {z : N} (h1 : z ∈ side T x y)
    (h2 : z ∈ side T y x) : False := by
  have hb := isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic hxy)
  apply hb
  have h2' : (T.deleteEdges {s(x, y)}).Reachable y z := by
    have := h2
    simp only [side, Set.mem_ofPred_eq] at this
    rwa [Sym2.eq_swap] at this
  exact Reachable.trans h1 h2'.symm

lemma side_cross (hT : T.IsTree) (hxy : T.Adj x y) {i j : N} (h : T.Adj i j)
    (hi : i ∈ side T x y) (hj : j ∈ side T y x) : i = x ∧ j = y := by
  by_cases hne : s(i, j) = s(x, y)
  · rcases Sym2.eq_iff.1 hne with h' | ⟨h1, h2⟩
    · exact h'
    · subst h1
      exact (side_disj hT hxy hi self_mem_side).elim
  · exact (side_disj hT hxy (side_step h hi hne) hj).elim

/-- A connected set of nodes that meets both sides of an edge contains both of its ends. -/
lemma mem_of_cross (hT : T.IsTree) (hxy : T.Adj x y) {S : Set N} (hS : (T.induce S).Connected)
    {i j : N} (hiS : i ∈ S) (hjS : j ∈ S) (hi : i ∈ side T x y) (hj : j ∈ side T y x) :
    x ∈ S ∧ y ∈ S := by
  obtain ⟨p⟩ := hS.preconnected ⟨i, hiS⟩ ⟨j, hjS⟩
  obtain ⟨d, _, h1, h2⟩ := p.exists_boundary_dart {a | a.1 ∈ side T x y} hi
    (fun h => side_disj hT hxy h hj)
  have hd : T.Adj d.fst.1 d.snd.1 := d.adj
  obtain ⟨h3, h4⟩ := side_cross hT hxy hd h1 ((side_cover hT _).resolve_left h2)
  exact ⟨h3 ▸ d.fst.2, h4 ▸ d.snd.2⟩

/-- The part of a connected set of nodes on one side of an edge is connected, if the set contains
the end on this side. -/
lemma connected_side (hT : T.IsTree) (hxy : T.Adj x y) {S : Set N} (hS : (T.induce S).Connected)
    (hx : x ∈ S) : (T.induce (S ∩ side T x y)).Connected := by
  refine connected_of_map hS
    (fun a => if h : a.1 ∈ side T x y then ⟨a.1, a.2, h⟩ else ⟨x, hx, self_mem_side⟩) ?_ ?_
  · intro a b hab
    have hab' : T.Adj a.1 b.1 := hab
    by_cases ha : a.1 ∈ side T x y <;> by_cases hb : b.1 ∈ side T x y <;>
      simp only [ha, hb, dite_eq_left, dite_eq_right, not_false_eq_true]
    · exact Adj.reachable hab'
    · have := (side_cross hT hxy hab' ha ((side_cover hT _).resolve_left hb)).1
      simp only [this]; exact Reachable.refl _
    · have := (side_cross hT hxy hab'.symm hb ((side_cover hT _).resolve_left ha)).1
      simp only [this]; exact Reachable.refl _
    · exact Reachable.refl _
  · rintro ⟨b, hb, hb'⟩
    refine ⟨⟨b, hb⟩, ?_⟩
    simp only [hb', dite_eq_left]; exact Reachable.refl _

/-- The sides of two edges `xy` and `xy'` away from `x` are disjoint. -/
lemma sides_disj (hT : T.IsTree) {y' : N} (hxy : T.Adj x y) (hxy' : T.Adj x y') (hne : y ≠ y')
    {z : N} (h1 : z ∈ side T y x) (h2 : z ∈ side T y' x) : False := by
  have hy' : y' ∈ side T x y := by
    refine side_step hxy' self_mem_side fun h => ?_
    rcases Sym2.eq_iff.1 h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hne h.symm
    · exact hxy.ne h
  obtain ⟨p⟩ := (show (T.deleteEdges {s(y', x)}).Reachable y' z from h2)
  obtain ⟨d, hd, h3, h4⟩ := p.exists_boundary_dart (side T x y) hy'
    (fun h => side_disj hT hxy h h1)
  have hx := (side_cross hT hxy (deleteEdges_le _ d.adj) h3
    ((side_cover hT _).resolve_left h4)).1
  have hr : d.fst ∈ side T y' x :=
    ⟨p.takeUntil d.fst (Walk.dart_fst_mem_support_of_mem_darts p hd)⟩
  rw [hx] at hr
  exact side_disj hT hxy' self_mem_side hr

/-! ### Splitting a node -/

/-- Add a new node `none` to `T`, join it to `x`, and move the edges from `x` to `J` to it. -/
def splitTree (T : SimpleGraph N) (x : N) (J : Set N) : SimpleGraph (Option N) where
  Adj
    | none, none => False
    | none, some j => j = x ∨ j ∈ J
    | some i, none => i = x ∨ i ∈ J
    | some i, some j => T.Adj i j ∧ ¬(i = x ∧ j ∈ J) ∧ ¬(j = x ∧ i ∈ J)
  symm := ⟨by
    rintro (_ | i) (_ | j) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by
    rintro (_ | i) h
    · exact h
    · exact h.1.ne rfl⟩

lemma splitTree_isTree [Finite N] (hT : T.IsTree) {J : Set N} (hJ : ∀ j ∈ J, T.Adj x j) :
    (splitTree T x J).IsTree := by
  have hzx : (splitTree T x J).Adj none (some x) := Or.inl rfl
  have hconn : (splitTree T x J).Connected := by
    refine connected_of_map hT.connected some ?_ ?_
    · intro a b hab
      by_cases h1 : a = x ∧ b ∈ J
      · rw [h1.1]
        exact hzx.symm.reachable.trans
          (Adj.reachable (show (splitTree T x J).Adj none (some b) from Or.inr h1.2))
      by_cases h2 : b = x ∧ a ∈ J
      · rw [h2.1]
        exact (hzx.symm.reachable.trans
          (Adj.reachable (show (splitTree T x J).Adj none (some a) from Or.inr h2.2))).symm
      exact Adj.reachable (⟨hab, h1, h2⟩ : (splitTree T x J).Adj (some a) (some b))
    · rintro (_ | b)
      · exact ⟨x, hzx.symm.reachable⟩
      · exact ⟨b, Reachable.refl _⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩
  have h1 := (isTree_iff_connected_and_card.1 hT).2
  rw [Finite.card_option, ← h1]
  have hsub : (splitTree T x J).edgeSet ⊆ insert s(none, some x)
      ((splitTree T x J).edgeSet \ {s(none, some x)}) := by
    intro e he
    by_cases h : e = s(none, some x)
    · exact Or.inl h
    · exact Or.inr ⟨he, h⟩
  have h2 : ((splitTree T x J).edgeSet \ {s(none, some x)}).ncard ≤ T.edgeSet.ncard := by
    refine Set.ncard_le_ncard_of_injOn (Sym2.map fun o => o.getD x) ?_ ?_ (Set.toFinite _)
    · rintro e ⟨he, hne⟩
      induction e with | _ a b
      have hx : x ∉ J := fun h => (hJ x h).ne rfl
      rcases a with _ | a <;> rcases b with _ | b
      · exact he.elim
      · rcases he with rfl | he
        · exact (hne rfl).elim
        · exact hJ b he
      · rcases he with rfl | he
        · exact (hne Sym2.eq_swap).elim
        · exact (hJ a he).symm
      · exact he.1
    · rintro e ⟨he, hne⟩ e' ⟨he', hne'⟩ h
      have hx : x ∉ J := fun h => (hJ x h).ne rfl
      induction e with | _ a b
      induction e' with | _ c d
      rw [mem_edgeSet] at he he'
      simp only [Sym2.map_mk, Set.mem_singleton_iff] at h hne hne'
      rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
        rcases d with _ | d <;>
        simp only [splitTree, Option.getD_none, Option.getD_some, Sym2.eq_iff, reduceCtorEq,
          Option.some.injEq, true_and, and_true, false_and, and_false, or_false, false_or]
          at he he' h hne hne' ⊢ <;> grind
  have h3 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  omega

/-- Connectivity in the split tree. The set `S'` contains `x`, or the new node takes its place. -/
lemma split_connected {S : Set N} (hS : (T.induce S).Connected) {J : Set N} {S' : Set (Option N)}
    (h1 : ∀ i, i ≠ x → (some i ∈ S' ↔ i ∈ S))
    (h2 : some x ∈ S' → x ∈ S) (h3 : x ∈ S → some x ∈ S' ∨ none ∈ S')
    (h4 : none ∈ S' → x ∈ S) (h5 : x ∈ S → ∀ j ∈ J, j ∈ S → none ∈ S')
    (h6 : some x ∉ S' → x ∈ S → ∀ j ∈ S, T.Adj x j → j ∈ J) :
    ((splitTree T x J).induce S').Connected := by
  have hadj : ∀ (a b : Option N) (ha : a ∈ S') (hb : b ∈ S'), (splitTree T x J).Adj a b →
      ((splitTree T x J).induce S').Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
    fun a b ha hb h => Adj.reachable h
  -- the image of `x`
  let r : Option N := if some x ∈ S' then some x else none
  have hr : x ∈ S → r ∈ S' := by
    intro hx
    by_cases h : some x ∈ S'
    · simp only [r, h, ite_true]
    · simpa only [r, h, ite_false] using (h3 hx).resolve_left h
  let f : S → S' := fun a => if h : a.1 = x then ⟨r, hr (h ▸ a.2)⟩ else ⟨some a.1, (h1 _ h).2 a.2⟩
  -- the neighbours of `x`
  have hstep : ∀ (hx : x ∈ S) (j : N) (hj : j ∈ S) (hjx : j ≠ x), T.Adj x j →
      ((splitTree T x J).induce S').Reachable ⟨r, hr hx⟩ ⟨some j, (h1 j hjx).2 hj⟩ := by
    intro hx j hj hjx hA
    by_cases hjJ : j ∈ J
    · have hn := h5 hx j hjJ hj
      have e1 := hadj none (some j) hn ((h1 j hjx).2 hj) (Or.inr hjJ)
      by_cases h : some x ∈ S'
      · have e2 := hadj (some x) none h hn (Or.inl rfl)
        simp only [r, h, ite_true]
        exact e2.trans e1
      · simp only [r, h, ite_false]
        exact e1
    · have h : some x ∈ S' := by_contra fun h => hjJ (h6 h hx j hj hA)
      simp only [r, h, ite_true]
      exact hadj _ _ _ _ ⟨hA, fun h => hjJ h.2, fun h => hjx h.1⟩
  refine connected_of_map hS f ?_ ?_
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : T.Adj a b := hab
    by_cases hax : a = x
    · subst hax
      have hbx : b ≠ a := hab'.ne'
      simp only [f, hbx, dite_eq_left, dite_eq_right, not_false_eq_true]
      exact hstep ha b hb hbx hab'
    · by_cases hbx : b = x
      · subst hbx
        simp only [f, hax, dite_eq_left, dite_eq_right, not_false_eq_true]
        exact (hstep hb a ha hax hab'.symm).symm
      · simp only [f, hax, hbx, dite_eq_right, not_false_eq_true]
        exact hadj _ _ _ _ ⟨hab', fun h => hax h.1, fun h => hbx h.1⟩
  · rintro ⟨b, hb⟩
    by_cases hbx : b = some x ∨ b = none
    · have hx : x ∈ S := by
        rcases hbx with rfl | rfl
        · exact h2 hb
        · exact h4 hb
      refine ⟨⟨x, hx⟩, ?_⟩
      simp only [f, dite_eq_left]
      by_cases h : some x ∈ S'
      · simp only [r, h, ite_true]
        rcases hbx with rfl | rfl
        · exact Reachable.refl _
        · exact hadj _ _ _ _ (Or.inl rfl)
      · simp only [r, h, ite_false]
        rcases hbx with rfl | rfl
        · exact (h hb).elim
        · exact Reachable.refl _
    · push Not at hbx
      obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.1 hbx.2
      have hcx : c ≠ x := fun h => hbx.1 (h ▸ rfl)
      refine ⟨⟨c, (h1 c hcx).1 hb⟩, ?_⟩
      simp only [f, hcx, dite_eq_right, not_false_eq_true]
      exact Reachable.refl _

end Trees

/-! ## Width, treewidth and basic tree-decompositions -/

namespace TreeDecomposition

variable {V : Type u} {G : SimpleGraph V}

lemma card_bag_le_maxBag (D : TreeDecomposition G) (x : D.Node) : (D.bag x).card ≤ D.maxBag :=
  Finset.le_sup (f := fun x => (D.bag x).card) (Finset.mem_univ x)

lemma maxBag_le_iff (D : TreeDecomposition G) (k : ℕ) :
    D.maxBag ≤ k ↔ ∀ x, (D.bag x).card ≤ k := by
  simp [maxBag, Finset.sup_le_iff]

lemma exists_card_eq_maxBag (D : TreeDecomposition G) : ∃ x, (D.bag x).card = D.maxBag := by
  have := D.isTree.connected.nonempty
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun x => (D.bag x).card
  exact ⟨x, hx.symm⟩

/-- The tree-decomposition with one bag. -/
noncomputable def single [Fintype V] (G : SimpleGraph V) : TreeDecomposition G where
  Node := Unit
  tree := ⊥
  isTree := IsTree.of_subsingleton
  bag _ := Finset.univ
  connected v :=
    { preconnected := fun a b => by
        have : a = b := Subsingleton.elim _ _
        rw [this]
      nonempty := ⟨⟨(), Finset.mem_univ v⟩⟩ }
  edge v w _ := ⟨(), Finset.mem_univ v, Finset.mem_univ w⟩

lemma treewidth_le_width (D : TreeDecomposition G) : treewidth G ≤ D.width := by
  have : sInf (Set.range (maxBag (G := G))) ≤ D.maxBag := Nat.sInf_le ⟨D, rfl⟩
  unfold treewidth width
  omega

end TreeDecomposition

/-- The treewidth is attained. -/
theorem exists_optimal {V : Type u} [Fintype V] (G : SimpleGraph V) :
    ∃ D : TreeDecomposition G, D.Optimal := by
  obtain ⟨D, hD⟩ := Nat.sInf_mem (s := Set.range (TreeDecomposition.maxBag (G := G)))
    ⟨_, TreeDecomposition.single G, rfl⟩
  exact ⟨D, by simp only [TreeDecomposition.Optimal, TreeDecomposition.width, treewidth, hD]⟩

namespace TreeDecomposition

variable {V : Type u} {G : SimpleGraph V}

/-- A tree-decomposition is optimal if and only if no tree-decomposition has smaller width. -/
theorem optimal_iff [Fintype V] (D : TreeDecomposition G) :
    D.Optimal ↔ ∀ D' : TreeDecomposition G, D.width ≤ D'.width := by
  constructor
  · intro h D'
    rw [show D.width = _ from h]
    exact D'.treewidth_le_width
  · intro h
    obtain ⟨D', hD'⟩ := exists_optimal G
    exact le_antisymm ((h D').trans_eq hD') D.treewidth_le_width

/-- Basic tree-decompositions exist. -/
theorem exists_basic [Fintype V] (G : SimpleGraph V) : ∃ D : TreeDecomposition G, D.Basic := by
  obtain ⟨v, ⟨D, rfl⟩, hv⟩ := (wellFounded_lt (α := Lex (Fin (Fintype.card V) → ℕ))).has_min
    (Set.range (sizeVector (G := G))) ⟨_, single G, rfl⟩
  exact ⟨D, fun D' => not_lt.1 (hv _ ⟨D', rfl⟩)⟩

lemma sizeVector_lt [Fintype V] {D D' : TreeDecomposition G} {m : ℕ} (hm : 1 ≤ m)
    (hmV : m ≤ Fintype.card V) (h1 : D'.bagCount m < D.bagCount m)
    (h2 : ∀ j, m < j → D'.bagCount j = D.bagCount j) : D'.sizeVector < D.sizeVector := by
  refine ⟨⟨Fintype.card V - m, by omega⟩, fun j hj => ?_, ?_⟩
  · have hj' : (j : ℕ) < Fintype.card V - m := hj
    exact h2 _ (by omega)
  · change D'.bagCount (Fintype.card V - (Fintype.card V - m)) <
      D.bagCount (Fintype.card V - (Fintype.card V - m))
    rwa [Nat.sub_sub_self hmV]

/-- If one bag is replaced by smaller bags and no larger bag changes, then the decomposition was
not basic. -/
lemma not_basic [Fintype V] {D D' : TreeDecomposition G} (g : D.Node → D'.Node)
    (hg : Function.Injective g) (x : D.Node)
    (H1 : ∀ a, (D.bag x).card ≤ (D'.bag a).card → ∃ i, g i = a ∧ (D.bag i).card = (D'.bag a).card)
    (H2 : ∀ i, (D.bag x).card < (D.bag i).card → (D'.bag (g i)).card = (D.bag i).card)
    (H3 : (D'.bag (g x)).card < (D.bag x).card) : ¬ D.Basic := by
  intro hD
  refine not_lt.2 (hD D') (sizeVector_lt (m := (D.bag x).card) (by omega)
    (Finset.card_le_univ _) ?_ ?_)
  · unfold bagCount
    rw [← Finset.card_image_of_injective (Finset.univ.filter fun i => (D.bag i).card =
      (D.bag x).card) hg]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, fun h => ?_⟩)
    · intro a ha
      obtain ⟨i, rfl, hi⟩ := H1 a (Finset.mem_filter.1 ha).2.ge
      exact Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.trans (Finset.mem_filter.1 ha).2⟩)
    · have hx : g x ∈ (Finset.univ.filter fun i => (D.bag i).card = (D.bag x).card).image g :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      rw [← h] at hx
      exact H3.ne (Finset.mem_filter.1 hx).2
  · intro j hj
    unfold bagCount
    rw [← Finset.card_image_of_injective (Finset.univ.filter fun i => (D.bag i).card = j) hg]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ha
      obtain ⟨i, rfl, hi⟩ := H1 a (by omega)
      exact ⟨i, hi.trans ha, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact (H2 i (by omega)).trans hi

/-- Every basic tree-decomposition is optimal. -/
theorem Basic.optimal [Fintype V] {D : TreeDecomposition G} (hD : D.Basic) : D.Optimal := by
  rw [optimal_iff]
  intro D'
  by_contra hlt
  have hlt' : D'.maxBag < D.maxBag := by
    unfold width at hlt
    omega
  obtain ⟨x, hx⟩ := D.exists_card_eq_maxBag
  refine not_lt.2 (hD D') (sizeVector_lt (m := D.maxBag) (by omega)
    (hx ▸ Finset.card_le_univ _) ?_ ?_)
  · have h0 : D'.bagCount D.maxBag = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a _ h => ?_)
      have := D'.card_bag_le_maxBag a
      omega
    rw [h0]
    exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
  · intro j hj
    trans 0
    · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a _ h => ?_)
      have := D'.card_bag_le_maxBag a
      omega
    · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a _ h => ?_)).symm
      have := D.card_bag_le_maxBag a
      omega

/-! ## Sides of an edge of the tree, and the two lemmas -/

lemma sideUnion_cover (D : TreeDecomposition G) (x y : D.Node) (v : V) :
    v ∈ D.sideUnion x y ∨ v ∈ D.sideUnion y x := by
  obtain ⟨z, hz⟩ := (D.connected v).nonempty
  exact (side_cover D.isTree z).imp (fun h => ⟨z, h, hz⟩) fun h => ⟨z, h, hz⟩

lemma mem_bags_of_mem_sideUnions (D : TreeDecomposition G) {x y : D.Node} (hxy : D.tree.Adj x y)
    {v : V} (h1 : v ∈ D.sideUnion x y) (h2 : v ∈ D.sideUnion y x) :
    v ∈ D.bag x ∧ v ∈ D.bag y := by
  obtain ⟨i, hi, hvi⟩ := h1
  obtain ⟨j, hj, hvj⟩ := h2
  exact mem_of_cross D.isTree hxy (D.connected v) hvi hvj hi hj

/-- `V_{x,y} ∩ V_{y,x} = B_x ∩ B_y`. -/
theorem sideUnion_inter (D : TreeDecomposition G) {x y : D.Node} (hxy : D.tree.Adj x y) :
    D.sideUnion x y ∩ D.sideUnion y x = (D.bag x : Set V) ∩ D.bag y := by
  ext v
  exact ⟨fun h => D.mem_bags_of_mem_sideUnions hxy h.1 h.2,
    fun h => ⟨⟨x, self_mem_side, h.1⟩, ⟨y, self_mem_side, h.2⟩⟩⟩

/-- No edge of the graph joins the two sides of an edge of the tree. -/
theorem not_adj_across (D : TreeDecomposition G) {x y : D.Node} (hxy : D.tree.Adj x y) {v w : V}
    (hv : v ∈ D.sideUnion x y \ D.bag y) (hw : w ∈ D.sideUnion y x \ D.bag x) : ¬ G.Adj v w := by
  intro h
  obtain ⟨z, hz1, hz2⟩ := D.edge v w h
  rcases side_cover D.isTree (x := x) (y := y) z with hz | hz
  · exact hw.2 (D.mem_bags_of_mem_sideUnions hxy ⟨z, hz, hz2⟩ hw.1).1
  · exact hv.2 (D.mem_bags_of_mem_sideUnions hxy hv.1 ⟨z, hz, hz1⟩).2

/-- Delete `u` from all bags on the side of `y` of the edge `xy`. -/
noncomputable def eraseSide (D : TreeDecomposition G) {x y : D.Node} (hxy : D.tree.Adj x y) {u : V}
    (hx : u ∈ D.bag x) (hu : ∀ w, G.Adj u w → w ∈ D.sideUnion y x → w ∈ D.bag x) :
    TreeDecomposition G where
  Node := D.Node
  tree := D.tree
  isTree := D.isTree
  bag z := if z ∈ side D.tree x y then D.bag z else (D.bag z).erase u
  connected v := by
    by_cases hv : v = u
    · subst hv
      have hS : {z | v ∈ if z ∈ side D.tree x y then D.bag z else (D.bag z).erase v} =
          {z | v ∈ D.bag z} ∩ side D.tree x y := by
        ext z
        by_cases hz : z ∈ side D.tree x y <;> simp [hz]
      rw [hS]
      exact connected_side D.isTree hxy (D.connected v) hx
    · have hS : {z | v ∈ if z ∈ side D.tree x y then D.bag z else (D.bag z).erase u} =
          {z | v ∈ D.bag z} := by
        ext z
        by_cases hz : z ∈ side D.tree x y <;> simp [hz, hv]
      rw [hS]
      exact D.connected v
  edge v w h := by
    obtain ⟨z, hz1, hz2⟩ := D.edge v w h
    by_cases hz : z ∈ side D.tree x y
    · exact ⟨z, by simpa [hz] using hz1, by simpa [hz] using hz2⟩
    · have hz' := (side_cover D.isTree z).resolve_left hz
      by_cases hv : v = u
      · subst hv
        refine ⟨x, ?_, ?_⟩
        · simpa [self_mem_side] using hx
        · simpa [self_mem_side] using hu w h ⟨z, hz', hz2⟩
      · by_cases hw : w = u
        · subst hw
          refine ⟨x, ?_, ?_⟩
          · simpa [self_mem_side] using hu v h.symm ⟨z, hz', hz1⟩
          · simpa [self_mem_side] using hx
        · exact ⟨z, by simp [hz, hz1, hv], by simp [hz, hz2, hw]⟩

/-- **Lemma 1**, for the side of `y`. -/
theorem lemma_one [Fintype V] {D : TreeDecomposition G} (hD : D.Basic) {x y : D.Node}
    (hxy : D.tree.Adj x y) {u : V} (hx : u ∈ D.bag x) (hy : u ∈ D.bag y) :
    ∃ w, G.Adj u w ∧ w ∈ D.sideUnion y x \ D.bag x := by
  by_contra hcon
  push Not at hcon
  have hu : ∀ w, G.Adj u w → w ∈ D.sideUnion y x → w ∈ D.bag x := fun w hw h =>
    by_contra fun h' => hcon w hw ⟨h, h'⟩
  -- among the bags that change, take a largest one
  let D' := D.eraseSide hxy hx hu
  let C := Finset.univ.filter fun z => z ∉ side D.tree x y ∧ u ∈ D.bag z
  have hyC : y ∈ C := Finset.mem_filter.2
    ⟨Finset.mem_univ _, fun h => side_disj D.isTree hxy h self_mem_side, hy⟩
  obtain ⟨m, hm, hmax⟩ := C.exists_max_image (fun z => (D.bag z).card) ⟨y, hyC⟩
  obtain ⟨-, hm1, hm2⟩ := Finset.mem_filter.1 hm
  have hin : ∀ z, z ∈ C → (D'.bag z).card < (D.bag z).card := by
    intro z hz
    obtain ⟨-, hz1, hz2⟩ := Finset.mem_filter.1 hz
    have : D'.bag z = (D.bag z).erase u := by simp only [D', eraseSide, hz1, ite_false]
    rw [this]
    exact Finset.card_erase_lt_of_mem hz2
  have hout : ∀ z, z ∉ C → D'.bag z = D.bag z := by
    intro z hz
    by_cases h : z ∈ side D.tree x y
    · simp only [D', eraseSide, h, ite_true]
    · have : u ∉ D.bag z := fun h' => hz (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, h'⟩)
      simp only [D', eraseSide, h, ite_false, Finset.erase_eq_of_notMem this]
  refine not_basic (D := D) (D' := D') id Function.injective_id m ?_ ?_ (hin m hm) hD
  · intro a ha
    refine ⟨a, rfl, ?_⟩
    by_cases h : a ∈ C
    · have := hin a h
      have := hmax a h
      omega
    · rw [hout a h]
  · intro i hi
    by_cases h : i ∈ C
    · have := hmax i h
      omega
    · rw [id, hout i h]

/-- **Lemma 1.** In a basic tree-decomposition, let `xy` be an edge of the tree and let `u` be in
both bags `B_x` and `B_y`. Then `u` has a neighbour in `V_{x,y} \ B_y` and a neighbour in
`V_{y,x} \ B_x`. -/
theorem lemma_one_both [Fintype V] {D : TreeDecomposition G} (hD : D.Basic) {x y : D.Node}
    (hxy : D.tree.Adj x y) {u : V} (hu : u ∈ D.bag x ∩ D.bag y) :
    (∃ w, G.Adj u w ∧ w ∈ D.sideUnion x y \ D.bag y) ∧
      ∃ w, G.Adj u w ∧ w ∈ D.sideUnion y x \ D.bag x :=
  have hu := Finset.mem_inter.1 hu
  ⟨lemma_one hD hxy.symm hu.2 hu.1, lemma_one hD hxy hu.1 hu.2⟩

/-- The right-hand side of Lemma 2: the vertex `u`, its neighbours in `B_x`, and the sets
`B_x ∩ B_y` for the neighbours `y` of `x` with `u ∈ B_y`. -/
noncomputable def lemmaTwoSet (D : TreeDecomposition G) (x : D.Node) (u : V) : Finset V :=
  (D.bag x).filter fun w => w = u ∨ G.Adj u w ∨ ∃ y, D.tree.Adj x y ∧ u ∈ D.bag y ∧ w ∈ D.bag y

/-- Split the node `x`: the old node keeps the bag `B_x \ {u}` and the new one gets the set of
Lemma 2. -/
noncomputable def splitAt (D : TreeDecomposition G) {x : D.Node} {u : V} (hx : u ∈ D.bag x) :
    TreeDecomposition G where
  Node := Option D.Node
  tree := splitTree D.tree x {y | D.tree.Adj x y ∧ u ∈ D.bag y}
  isTree := splitTree_isTree D.isTree fun _ h => h.1
  bag
    | none => D.lemmaTwoSet x u
    | some z => if z = x then (D.bag x).erase u else D.bag z
  connected v := by
    refine split_connected (D.connected v) (x := x) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp [hi]
    · intro h
      exact Finset.mem_of_mem_erase (by simpa using h)
    · intro h
      have h : v ∈ D.bag x := h
      by_cases hv : v = u
      · exact Or.inr (Finset.mem_filter.2 ⟨h, Or.inl hv⟩)
      · exact Or.inl (by simp [h, hv])
    · exact fun h => (Finset.mem_filter.1 (show v ∈ D.lemmaTwoSet x u from h)).1
    · exact fun h j hj hvj => Finset.mem_filter.2 ⟨h, Or.inr (Or.inr ⟨j, hj.1, hj.2, hvj⟩)⟩
    · intro h h' j hj hA
      have h' : v ∈ D.bag x := h'
      have hv : v = u := by
        by_contra hv
        exact h (by simp [h', hv])
      exact ⟨hA, hv ▸ hj⟩
  edge v w h := by
    obtain ⟨z, hz1, hz2⟩ := D.edge v w h
    by_cases hz : z = x
    · subst hz
      by_cases hv : v = u
      · subst hv
        exact ⟨none, Finset.mem_filter.2 ⟨hz1, Or.inl rfl⟩,
          Finset.mem_filter.2 ⟨hz2, Or.inr (Or.inl h)⟩⟩
      · by_cases hw : w = u
        · subst hw
          exact ⟨none, Finset.mem_filter.2 ⟨hz1, Or.inr (Or.inl h.symm)⟩,
            Finset.mem_filter.2 ⟨hz2, Or.inl rfl⟩⟩
        · exact ⟨some z, by simp [hz1, hv], by simp [hz2, hw]⟩
    · exact ⟨some z, by simp [hz, hz1], by simp [hz, hz2]⟩

/-- **Lemma 2.** In a basic tree-decomposition, let `u ∈ B_x`. Then every vertex of `B_x` is
`u`, or a neighbour of `u`, or lies in `B_y` for a neighbour `y` of `x` with `u ∈ B_y`. -/
theorem lemma_two_mem [Fintype V] {D : TreeDecomposition G} (hD : D.Basic) {x : D.Node} {u : V}
    (hu : u ∈ D.bag x) {w : V} (hw : w ∈ D.bag x) :
    w = u ∨ G.Adj u w ∨ ∃ y, D.tree.Adj x y ∧ u ∈ D.bag y ∧ w ∈ D.bag y := by
  by_contra hcon
  have hZ : (D.lemmaTwoSet x u).card < (D.bag x).card :=
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨w, hw, hcon⟩)
  have hE : ((D.bag x).erase u).card < (D.bag x).card := Finset.card_erase_lt_of_mem hu
  have hbx : (D.splitAt hu).bag (some x) = (D.bag x).erase u := by simp [splitAt]
  have hbi : ∀ i, i ≠ x → (D.splitAt hu).bag (some i) = D.bag i := by
    intro i hi
    simp [splitAt, hi]
  refine not_basic (D := D) (D' := D.splitAt hu) some (Option.some_injective _) x ?_ ?_ ?_ hD
  · rintro (_ | a) ha
    · exact absurd ha (not_le.2 hZ)
    · by_cases h : a = x
      · subst h
        rw [hbx] at ha
        omega
      · exact ⟨a, rfl, by rw [hbi a h]⟩
  · intro i hi
    have h : i ≠ x := by
      rintro rfl
      omega
    rw [hbi i h]
  · rw [hbx]
    exact hE

/-- **Lemma 2.** In a basic tree-decomposition, let `u ∈ B_x`. Then `B_x` is the union of `{u}`, the
set of neighbours of `u` in `B_x`, and the sets `B_x ∩ B_y` for the neighbours `y` of `x` with
`u ∈ B_y`. -/
theorem lemma_two [Fintype V] {D : TreeDecomposition G} (hD : D.Basic) {x : D.Node} {u : V}
    (hu : u ∈ D.bag x) :
    (D.bag x : Set V) = {u} ∪ (G.neighborSet u ∩ D.bag x) ∪
      ⋃ y ∈ {y | D.tree.Adj x y ∧ u ∈ D.bag y}, ((D.bag x : Set V) ∩ D.bag y) := by
  ext w
  constructor
  · intro hw
    rcases lemma_two_mem hD hu hw with h | h | ⟨y, h1, h2, h3⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h, hw⟩)
    · exact Or.inr (Set.mem_biUnion (show y ∈ {y | D.tree.Adj x y ∧ u ∈ D.bag y} from ⟨h1, h2⟩)
        ⟨hw, h3⟩)
  · rintro ((h | h) | h)
    · exact (show w = u from h) ▸ hu
    · exact h.2
    · obtain ⟨y, _, h⟩ := Set.mem_iUnion₂.1 h
      exact h.1

end TreeDecomposition

/-! ## Upper bounds for the treewidth of an induced subgraph -/

section Bounds

variable {V : Type u}

/-- `HasTD G S k`: the subgraph of `G` induced by `S` has a tree-decomposition with bags
of size at most `k + 1`. The bags are sets of vertices of `G`. -/
def HasTD (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ (N : Type) (_ : Fintype N) (T : SimpleGraph N) (B : N → Finset V), T.IsTree ∧
    (∀ v ∈ S, (T.induce {i | v ∈ B i}).Connected) ∧
    (∀ v ∈ S, ∀ w ∈ S, G.Adj v w → ∃ i, v ∈ B i ∧ w ∈ B i) ∧
    ∀ i, B i ⊆ S ∧ (B i).card ≤ k + 1

variable {G : SimpleGraph V} {S : Finset V} {k : ℕ}

lemma HasTD.treewidth_le (h : HasTD G S k) : treewidth (G.induce (S : Set V)) ≤ k := by
  obtain ⟨N, _, T, B, h1, h2, h3, h4⟩ := h
  let D : TreeDecomposition (G.induce (S : Set V)) :=
    { Node := N
      tree := T
      isTree := h1
      bag := fun i => Finset.univ.filter fun v => v.1 ∈ B i
      connected := by
        intro v
        have hS : {i | v ∈ Finset.univ.filter fun v : (S : Set V) => v.1 ∈ B i} =
            {i | v.1 ∈ B i} := by
          ext i
          simp
        rw [hS]
        exact h2 v.1 v.2
      edge := by
        intro v w h
        obtain ⟨i, hi1, hi2⟩ := h3 v.1 v.2 w.1 w.2 h
        exact ⟨i, by simpa using hi1, by simpa using hi2⟩ }
  have hD : D.maxBag ≤ k + 1 := by
    rw [D.maxBag_le_iff]
    intro i
    refine le_trans ?_ (h4 i).2
    exact Finset.card_le_card_of_injOn Subtype.val (fun v hv => (Finset.mem_filter.1 hv).2)
      Subtype.val_injective.injOn
  have := D.treewidth_le_width
  unfold TreeDecomposition.width at this
  omega

lemma HasTD.mono {l : ℕ} (h : HasTD G S k) (hkl : k ≤ l) : HasTD G S l := by
  obtain ⟨N, i, T, B, h1, h2, h3, h4⟩ := h
  exact ⟨N, i, T, B, h1, h2, h3, fun i => ⟨(h4 i).1, (h4 i).2.trans (by omega)⟩⟩

lemma hasTD_of_card_le (h : S.card ≤ k + 1) : HasTD G S k := by
  refine ⟨Unit, inferInstance, ⊥, fun _ => S, IsTree.of_subsingleton, fun v hv => ?_,
    fun v hv w hw _ => ⟨(), hv, hw⟩, fun _ => ⟨Finset.Subset.refl _, h⟩⟩
  refine { preconnected := fun a b => ?_, nonempty := ⟨⟨(), hv⟩⟩ }
  rw [Subsingleton.elim a b]

/-- Adding a vertex increases the treewidth by at most one. -/
lemma HasTD.insert (h : HasTD G S k) (a : V) : HasTD G (insert a S) (k + 1) := by
  by_cases ha : a ∈ S
  · rw [Finset.insert_eq_of_mem ha]
    exact h.mono (by omega)
  obtain ⟨N, i, T, B, h1, h2, h3, h4⟩ := h
  have hin : ∀ v ∈ S, ∃ i, v ∈ B i := fun v hv => by
    obtain ⟨i, hi⟩ := (h2 v hv).nonempty
    exact ⟨i, hi⟩
  refine ⟨N, i, T, fun i => Insert.insert a (B i), h1, ?_, ?_, ?_⟩
  · intro v hv
    by_cases hva : v = a
    · subst hva
      refine connected_of_map h1.connected (fun i => ⟨i, Finset.mem_insert_self _ _⟩) ?_ ?_
      · intro i j hij
        exact Adj.reachable hij
      · rintro ⟨i, _⟩
        exact ⟨i, Reachable.refl _⟩
    · have hS : {i | v ∈ Insert.insert a (B i)} = {i | v ∈ B i} := by
        ext i
        simp [hva]
      rw [hS]
      exact h2 v ((Finset.mem_insert.1 hv).resolve_left hva)
  · intro v hv w hw hvw
    rcases Finset.mem_insert.1 hv with rfl | hv'
    · obtain ⟨i, hi⟩ := hin w ((Finset.mem_insert.1 hw).resolve_left hvw.ne')
      exact ⟨i, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hi⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw'
      · obtain ⟨i, hi⟩ := hin v hv'
        exact ⟨i, Finset.mem_insert_of_mem hi, Finset.mem_insert_self _ _⟩
      · obtain ⟨i, hi1, hi2⟩ := h3 v hv' w hw' hvw
        exact ⟨i, Finset.mem_insert_of_mem hi1, Finset.mem_insert_of_mem hi2⟩
  · intro i
    exact ⟨Finset.insert_subset_insert _ (h4 i).1,
      (Finset.card_insert_le _ _).trans (by have := (h4 i).2; omega)⟩

lemma HasTD.union (h : HasTD G S k) (R : Finset V) : HasTD G (R ∪ S) (k + R.card) := by
  induction R using Finset.induction_on with
  | empty => simpa using h
  | insert a R ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.insert_union, ← add_assoc]
    exact ih.insert a

/-- The neighbours of `v` in `S`. -/
noncomputable def nbhd (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  S.filter (G.Adj v)

lemma mem_nbhd {S : Finset V} {v w : V} : w ∈ nbhd G S v ↔ w ∈ S ∧ G.Adj v w :=
  Finset.mem_filter

/-- Join all pairs of distinct vertices of `K`. -/
def fillIn (G : SimpleGraph V) (K : Finset V) : SimpleGraph V where
  Adj v w := G.Adj v w ∨ (v ≠ w ∧ v ∈ K ∧ w ∈ K)
  symm := ⟨fun _ _ h => h.imp (fun h => h.symm) fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) fun h => h.1 rfl⟩

/-- Eliminate a vertex with at most two neighbours: join its neighbours and add a leaf bag. -/
lemma HasTD.eliminate {v : V} (hv : v ∉ S) (hK : (nbhd G S v).card ≤ 2) (hk : 2 ≤ k)
    (h : HasTD (fillIn G (nbhd G S v)) S k) : HasTD G (Insert.insert v S) k := by
  set K := nbhd G S v with hKdef
  have hKS : K ⊆ S := fun _ h => (mem_nbhd.1 h).1
  obtain ⟨N, _, T, B, h1, h2, h3, h4⟩ := h
  have hin : ∀ w ∈ S, ∃ i, w ∈ B i := fun w hw => by
    obtain ⟨i, hi⟩ := (h2 w hw).nonempty
    exact ⟨i, hi⟩
  -- some bag contains all neighbours of `v`
  obtain ⟨x, hx⟩ : ∃ x, K ⊆ B x := by
    have hc : K.card = 0 ∨ K.card = 1 ∨ K.card = 2 := by omega
    rcases hc with hc | hc | hc
    · obtain ⟨x⟩ := h1.connected.nonempty
      exact ⟨x, by simp [Finset.card_eq_zero.1 hc]⟩
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
      obtain ⟨x, hx⟩ := hin a (hKS (by simp [ha]))
      exact ⟨x, by simpa [ha] using hx⟩
    · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 hc
      have ha : a ∈ K := by simp [he]
      have hb : b ∈ K := by simp [he]
      obtain ⟨x, hx1, hx2⟩ := h3 a (hKS ha) b (hKS hb) (Or.inr ⟨hab, ha, hb⟩)
      refine ⟨x, ?_⟩
      rw [he]
      intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact hx1
      · rwa [Finset.mem_singleton.1 hc]
  let B' : Option N → Finset V := fun o => o.elim (Insert.insert v K) B
  refine ⟨Option N, inferInstance, splitTree T x ∅, B', splitTree_isTree h1 (by simp), ?_, ?_, ?_⟩
  · intro w hw
    by_cases hwv : w = v
    · subst hwv
      have hsub : ∀ o : {o | w ∈ B' o}, o = ⟨none, Finset.mem_insert_self _ _⟩ := by
        rintro ⟨_ | i, hi⟩
        · rfl
        · exact (hv ((h4 i).1 hi)).elim
      refine { preconnected := fun a b => ?_, nonempty := ⟨⟨none, Finset.mem_insert_self _ _⟩⟩ }
      rw [hsub a, hsub b]
    · have hw' : w ∈ S := (Finset.mem_insert.1 hw).resolve_left hwv
      refine split_connected (h2 w hw') (x := x) (fun i _ => Iff.rfl) (fun h => h)
        (fun h => Or.inl h) ?_ ?_ ?_
      · intro h
        exact hx ((Finset.mem_insert.1 (show w ∈ Insert.insert v K from h)).resolve_left hwv)
      · exact fun _ j hj => hj.elim
      · exact fun h h' => (h h').elim
  · intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · refine ⟨none, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ?_⟩
      exact mem_nbhd.2 ⟨(Finset.mem_insert.1 hb).resolve_left hab.ne', hab⟩
    · rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact ⟨none, Finset.mem_insert_of_mem (mem_nbhd.2 ⟨ha', hab.symm⟩),
          Finset.mem_insert_self _ _⟩
      · obtain ⟨i, hi⟩ := h3 a ha' b hb' (Or.inl hab)
        exact ⟨some i, hi⟩
  · rintro (_ | i)
    · exact ⟨Finset.insert_subset_insert _ hKS, (Finset.card_insert_le _ _).trans (by omega)⟩
    · exact ⟨(h4 i).1.trans (Finset.subset_insert _ _), (h4 i).2⟩

/-- If the subgraph of `G` induced by a set `S` of `n` vertices has at most three vertices of degree
at least three, then it has a tree-decomposition with bags of size at most three.
This replaces the step with `K₄` minors in the written proof. -/
theorem hasTD_two (n : ℕ) : ∀ (G : SimpleGraph V) (S : Finset V), S.card = n →
    (S.filter fun v => 3 ≤ (nbhd G S v).card).card ≤ 3 → HasTD G S 2 := by
  induction n with
  | zero => exact fun G S hS _ => hasTD_of_card_le (by omega)
  | succ n ih =>
    intro G S hS h
    by_cases hS3 : S.card ≤ 3
    · exact hasTD_of_card_le hS3
    obtain ⟨v, hvS, hv⟩ : ∃ v ∈ S, (nbhd G S v).card ≤ 2 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.filter_true_of_mem fun v hv => Nat.succ_le_of_lt (hcon v hv)] at h
      exact hS3 h
    have hvS' : v ∉ S.erase v := Finset.notMem_erase _ _
    have hKeq : nbhd G (S.erase v) v = nbhd G S v := by
      ext w
      simp only [mem_nbhd, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
    rw [← Finset.insert_erase hvS]
    refine HasTD.eliminate hvS' (hKeq ▸ hv) le_rfl (ih _ _ ?_ (le_trans ?_ h))
    · rw [Finset.card_erase_of_mem hvS, hS]
      rfl
    rw [hKeq]
    set K := nbhd G S v with hK
    refine Finset.card_le_card fun w hw => ?_
    obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
    obtain ⟨hwv, hwS⟩ := Finset.mem_erase.1 hw1
    refine Finset.mem_filter.2 ⟨hwS, hw2.trans ?_⟩
    -- the degree of `w` does not increase
    by_cases hwK : w ∈ K
    · have hvw : G.Adj w v := (mem_nbhd.1 hwK).2.symm
      have hsub : nbhd (fillIn G K) (S.erase v) w ⊆
          (nbhd G S w).erase v ∪ K.erase w := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := mem_nbhd.1 hz
        obtain ⟨hz3, hz4⟩ := Finset.mem_erase.1 hz1
        rcases hz2 with hz2 | hz2
        · exact Finset.mem_union_left _
            (Finset.mem_erase.2 ⟨hz3, mem_nbhd.2 ⟨hz4, hz2⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hz2.1.symm, hz2.2.2⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_erase_add_one (mem_nbhd.2 ⟨hvS, hvw⟩ :
        v ∈ nbhd G S w)
      have h3 := Finset.card_erase_add_one hwK
      omega
    · refine Finset.card_le_card fun z hz => ?_
      obtain ⟨hz1, hz2⟩ := mem_nbhd.1 hz
      exact mem_nbhd.2 ⟨Finset.mem_of_mem_erase hz1,
        hz2.resolve_right fun h => hwK h.2.1⟩

end Bounds

/-! ## The theorem -/

namespace TreeDecomposition

variable {V : Type u} {G : SimpleGraph V}

lemma card_le_of_adj [Fintype V] [DecidableRel G.Adj] {d : ℕ} (hd : G.maxDegree ≤ d) (v : V)
    (A : Finset V) (hA : ∀ a ∈ A, G.Adj v a) : A.card ≤ d := by
  refine (Finset.card_le_card fun a ha => ?_).trans ((G.degree_le_maxDegree v).trans hd)
  exact (G.mem_neighborFinset v a).2 (hA a ha)

lemma adhesion_degree [Fintype V] [DecidableRel G.Adj] {d : ℕ} (hd : G.maxDegree ≤ d)
    {D : TreeDecomposition G} (hD : D.Basic) {x y : D.Node} (hxy : D.tree.Adj x y) {u : V}
    (hu : u ∈ D.bag x ∩ D.bag y) :
    (nbhd G (D.bag x ∩ D.bag y) u).card + 2 ≤ d := by
  obtain ⟨⟨a, ha, ha1, ha2⟩, ⟨b, hb, hb1, hb2⟩⟩ := lemma_one_both hD hxy hu
  have hab : a ≠ b := by
    rintro rfl
    exact ha2 (D.mem_bags_of_mem_sideUnions hxy ha1 hb1).2
  have hb' : b ∉ nbhd G (D.bag x ∩ D.bag y) u := fun h =>
    hb2 (Finset.mem_inter.1 (mem_nbhd.1 h).1).1
  have ha' : a ∉ insert b (nbhd G (D.bag x ∩ D.bag y) u) := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact hab h
    · exact ha2 (Finset.mem_inter.1 (mem_nbhd.1 h).1).2
  have := card_le_of_adj hd u (insert a (insert b (nbhd G (D.bag x ∩ D.bag y) u))) (by
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact ha
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hb
    · exact (mem_nbhd.1 hc).2)
  rwa [Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hb'] at this

/-- **Remark 1.** If `G` has maximum degree at most `d`, then in a basic tree-decomposition the
intersection of two adjacent bags induces a subgraph of maximum degree at most `d - 2`. -/
theorem adhesion_maxDegree [Fintype V] [DecidableRel G.Adj] {d : ℕ} (hd : G.maxDegree ≤ d)
    {D : TreeDecomposition G} (hD : D.Basic) {x y : D.Node} (hxy : D.tree.Adj x y) :
    (G.induce ((D.bag x : Set V) ∩ D.bag y)).maxDegree ≤ d - 2 := by
  refine maxDegree_le_of_forall_degree_le _ _ fun u => ?_
  have h := adhesion_degree hd hD hxy (Finset.mem_inter.2 u.2)
  refine le_trans ?_ (Nat.le_sub_of_add_le h)
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val (fun v hv => ?_) Subtype.val_injective.injOn
  exact mem_nbhd.2 ⟨Finset.mem_inter.2 v.2,
    (mem_neighborFinset (G.induce _) u v).1 hv⟩

/-- A vertex with three neighbours in a bag of size at least six lies in exactly one adjacent
bag, if the graph has maximum degree at most four and the decomposition is basic.
Moreover it has no fourth neighbour in the bag. -/
lemma unique_adjacent [Fintype V] [DecidableRel G.Adj] (hd : G.maxDegree ≤ 4)
    {D : TreeDecomposition G} (hD : D.Basic) {x : D.Node} (hX : 6 ≤ (D.bag x).card) {u : V}
    (hu : u ∈ D.bag x) (hu3 : 3 ≤ (nbhd G (D.bag x) u).card) :
    (nbhd G (D.bag x) u).card ≤ 3 ∧ ∃ y, D.tree.Adj x y ∧ u ∈ D.bag y ∧
      ∀ y', D.tree.Adj x y' → u ∈ D.bag y' → y' = y := by
  have hA : ∀ a ∈ nbhd G (D.bag x) u, G.Adj u a := fun a ha => (mem_nbhd.1 ha).2
  obtain ⟨y, hy1, hy2⟩ : ∃ y, D.tree.Adj x y ∧ u ∈ D.bag y := by
    by_contra hcon
    have hsub : D.bag x ⊆ insert u (nbhd G (D.bag x) u) := by
      intro w hw
      rcases lemma_two_mem hD hu hw with h | h | ⟨y, h1, h2, _⟩
      · exact Finset.mem_insert.2 (Or.inl h)
      · exact Finset.mem_insert_of_mem (mem_nbhd.2 ⟨hw, h⟩)
      · exact (hcon ⟨y, h1, h2⟩).elim
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have h2 := card_le_of_adj hd u _ hA
    omega
  obtain ⟨w, hw, hw1, hw2⟩ := lemma_one hD hy1 hu hy2
  have hwA : w ∉ nbhd G (D.bag x) u := fun h => hw2 (mem_nbhd.1 h).1
  have hA' : ∀ a ∈ insert w (nbhd G (D.bag x) u), G.Adj u a := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hw
    · exact hA a ha
  refine ⟨?_, y, hy1, hy2, fun y' hy1' hy2' => ?_⟩
  · have := card_le_of_adj hd u _ hA'
    rw [Finset.card_insert_of_notMem hwA] at this
    omega
  · by_contra hne
    obtain ⟨w', hw', hw1', hw2'⟩ := lemma_one hD hy1' hu hy2'
    have hww : w' ≠ w := by
      rintro rfl
      obtain ⟨i, hi, hi'⟩ := hw1
      obtain ⟨j, hj, hj'⟩ := hw1'
      have hj2 : j ∈ side D.tree y x := by
        refine (side_cover D.isTree j).resolve_left fun h => ?_
        exact hw2 (mem_of_cross D.isTree hy1 (D.connected w') hj' hi' h hi).1
      exact sides_disj D.isTree hy1 hy1' (Ne.symm hne) hj2 hj
    have hwA' : w' ∉ insert w (nbhd G (D.bag x) u) := by
      intro h
      rcases Finset.mem_insert.1 h with h | h
      · exact hww h
      · exact hw2' (mem_nbhd.1 h).1
    have := card_le_of_adj hd u (insert w' (insert w (nbhd G (D.bag x) u))) (by
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hw'
      · exact hA' a ha)
    rw [Finset.card_insert_of_notMem hwA', Finset.card_insert_of_notMem hwA] at this
    omega

/-- In a basic tree-decomposition of a graph of maximum degree at most four, every bag induces a
subgraph of treewidth at most four. -/
theorem Basic.treewidth_bag_le_four [Fintype V] [DecidableRel G.Adj] (hd : G.maxDegree ≤ 4)
    {D : TreeDecomposition G} (hD : D.Basic) (x : D.Node) :
    treewidth (G.induce (D.bag x : Set V)) ≤ 4 := by
  suffices h : HasTD G (D.bag x) 4 by exact_mod_cast h.treewidth_le
  by_cases hX : (D.bag x).card ≤ 5
  · exact hasTD_of_card_le hX
  have hX : 6 ≤ (D.bag x).card := by omega
  by_cases hex : ∃ u ∈ D.bag x, 3 ≤ (nbhd G (D.bag x) u).card
  swap
  · refine (hasTD_two _ G (D.bag x) rfl ?_).mono (by omega)
    rw [Finset.filter_false_of_mem fun u hu h => hex ⟨u, hu, h⟩]
    simp
  -- every vertex of the bag has at most three neighbours in it
  have hdeg : ∀ a ∈ D.bag x, (nbhd G (D.bag x) a).card ≤ 3 := by
    intro a ha
    by_cases h : 3 ≤ (nbhd G (D.bag x) a).card
    · exact (unique_adjacent hd hD hX ha h).1
    · omega
  obtain ⟨u, hu, hu3⟩ := hex
  obtain ⟨-, y, hy, huy, huniq⟩ := unique_adjacent hd hD hX hu hu3
  set S := D.bag x ∩ D.bag y with hS
  set R := D.bag x \ D.bag y with hR
  have hRS : R ∪ S = D.bag x := by
    ext w
    simp only [hR, hS, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hRu : R ⊆ nbhd G (D.bag x) u := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 hw
    refine mem_nbhd.2 ⟨hw1, ?_⟩
    rcases lemma_two_mem hD hu hw1 with rfl | h | ⟨y', h1, h2, h3⟩
    · exact (hw2 huy).elim
    · exact h
    · exact (hw2 (huniq y' h1 h2 ▸ h3)).elim
  have hSdeg : ∀ w ∈ S, (nbhd G S w).card ≤ 2 := by
    intro w hw
    have := adhesion_degree hd hD hy hw
    rw [← hS] at this
    omega
  have hR3 := (Finset.card_le_card hRu).trans (hdeg u hu)
  rw [← hRS]
  by_cases hR2 : R.card ≤ 2
  · refine HasTD.mono (HasTD.union (hasTD_two _ G S rfl ?_) R) (by omega)
    rw [Finset.filter_false_of_mem fun w hw h => by exact absurd (hSdeg w hw) (by omega)]
    simp
  -- now `R` is the set of all neighbours of `u` in the bag
  have hRe : R = nbhd G (D.bag x) u :=
    Finset.eq_of_subset_of_card_le hRu ((hdeg u hu).trans (by omega))
  obtain ⟨a, ha⟩ : R.Nonempty := Finset.card_pos.1 (by omega)
  have hau : G.Adj a u := (mem_nbhd.1 (hRu ha)).2.symm
  have haX : a ∈ D.bag x := (Finset.mem_sdiff.1 ha).1
  have huS : u ∈ S := Finset.mem_inter.2 ⟨hu, huy⟩
  have hSa : HasTD G (insert a S) 2 := by
    refine hasTD_two _ G _ rfl ?_
    have hsub : ((insert a S).filter fun v => 3 ≤ (nbhd G (insert a S) v).card) ⊆
        insert a ((nbhd G (D.bag x) a).erase u) := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
      rcases Finset.mem_insert.1 hw1 with rfl | hwS
      · exact Finset.mem_insert_self _ _
      refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, mem_nbhd.2
        ⟨(Finset.mem_inter.1 hwS).1, ?_⟩⟩)
      · rintro rfl
        have hsub1 : nbhd G (insert a S) w ⊆ {a} := by
          intro z hz
          obtain ⟨hz1, hz2⟩ := mem_nbhd.1 hz
          rcases Finset.mem_insert.1 hz1 with h | h
          · exact Finset.mem_singleton.2 h
          · have hzR : z ∈ R := hRe ▸ mem_nbhd.2 ⟨(Finset.mem_inter.1 h).1, hz2⟩
            exact ((Finset.mem_sdiff.1 hzR).2 (Finset.mem_inter.1 h).2).elim
        have := Finset.card_le_card hsub1
        rw [Finset.card_singleton] at this
        omega
      · by_contra hna
        have hsub1 : nbhd G (insert a S) w ⊆ nbhd G S w := by
          intro z hz
          obtain ⟨hz1, hz2⟩ := mem_nbhd.1 hz
          rcases Finset.mem_insert.1 hz1 with rfl | h
          · exact (hna hz2.symm).elim
          · exact mem_nbhd.2 ⟨h, hz2⟩
        have h1 := Finset.card_le_card hsub1
        have h2 := hSdeg w hwS
        omega
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have h2 := Finset.card_erase_add_one (mem_nbhd.2 ⟨hu, hau⟩ :
      u ∈ nbhd G (D.bag x) a)
    have h3 := hdeg a haX
    omega
  have hfin : R.erase a ∪ insert a S = R ∪ S := by
    rw [Finset.union_insert, ← Finset.insert_union, Finset.insert_erase ha]
  rw [← hfin]
  refine (hSa.union (R.erase a)).mono ?_
  rw [Finset.card_erase_of_mem ha]
  omega

end TreeDecomposition

/-- **Theorem.** Every finite graph of maximum degree at most four has an optimal
tree-decomposition in which every bag induces a subgraph of treewidth at most four. -/
theorem exists_optimal_bags_treewidth_le_four {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : G.maxDegree ≤ 4) :
    ∃ D : TreeDecomposition G, D.Optimal ∧
      ∀ x, treewidth (G.induce (D.bag x : Set V)) ≤ 4 := by
  obtain ⟨D, hD⟩ := TreeDecomposition.exists_basic G
  exact ⟨D, hD.optimal, hD.treewidth_bag_le_four hd⟩

/-! ## The constant is best possible -/

namespace TreeDecomposition

variable {V : Type u} {G : SimpleGraph V}

lemma extend_clique (D : TreeDecomposition G) {K : Finset V} {v : V}
    (hK : ∀ w ∈ K, ∃ i, w ∈ D.bag i ∧ v ∈ D.bag i) {x i : D.Node} (p : D.tree.Walk x i)
    (hp : p.IsPath) (hx : K ⊆ D.bag x) (hi : v ∈ D.bag i) : ∃ z, insert v K ⊆ D.bag z := by
  induction p with
  | nil => exact ⟨_, Finset.insert_subset hi hx⟩
  | @cons x y i h p ih =>
    by_cases hv : v ∈ D.bag x
    · exact ⟨x, Finset.insert_subset hv hx⟩
    obtain ⟨hp1, hp2⟩ := (Walk.cons_isPath_iff _ _).1 hp
    have his : i ∈ side D.tree y x := by
      by_contra his
      obtain ⟨d, hd, h1, h2⟩ := p.exists_boundary_dart (side D.tree y x) self_mem_side his
      have := (side_cross D.isTree h.symm d.adj h1
        ((side_cover D.isTree _).resolve_left h2)).2
      exact hp2 (this ▸ p.dart_snd_mem_support_of_mem_darts hd)
    refine ih hp1 (fun w hw => ?_) hi
    obtain ⟨j, hj1, hj2⟩ := hK w hw
    have hj : j ∈ side D.tree y x := (side_cover D.isTree j).resolve_left fun hj =>
      hv (mem_of_cross D.isTree h (D.connected v) hj2 hi hj his).1
    exact (mem_of_cross D.isTree h (D.connected w) (hx hw) hj1 self_mem_side hj).2

/-- Every finite clique is contained in a bag. -/
theorem exists_bag_of_clique (D : TreeDecomposition G) (K : Finset V)
    (hK : G.IsClique (K : Set V)) : ∃ x, K ⊆ D.bag x := by
  induction K using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ := D.isTree.connected.nonempty
    exact ⟨x, Finset.empty_subset _⟩
  | insert v K hv ih =>
    obtain ⟨x, hx⟩ := ih (hK.subset (by simp))
    obtain ⟨i, hi⟩ := (D.connected v).nonempty
    obtain ⟨p, hp, -⟩ := D.isTree.existsUnique_path x i
    refine D.extend_clique (fun w hw => D.edge w v ?_) p hp hx hi
    exact hK (by simp [hw]) (by simp) fun h => hv (h ▸ hw)

end TreeDecomposition

/-- The complete graph on `n` vertices has treewidth `n - 1`. -/
theorem treewidth_top (V : Type u) [Fintype V] :
    treewidth (⊤ : SimpleGraph V) = (Fintype.card V : ℤ) - 1 := by
  obtain ⟨D, hD⟩ := exists_optimal (⊤ : SimpleGraph V)
  obtain ⟨x, hx⟩ := D.exists_bag_of_clique Finset.univ fun _ _ _ _ h => h
  have h1 := (Finset.card_le_card hx).trans (D.card_bag_le_maxBag x)
  have h2 : D.maxBag ≤ Fintype.card V := (D.maxBag_le_iff _).2 fun x => Finset.card_le_univ _
  rw [Finset.card_univ] at h1
  rw [← hD, TreeDecomposition.width]
  omega

/-- Every tree-decomposition of `K₅`, optimal or not, has a bag that contains all five vertices,
so this bag induces a subgraph of treewidth four. -/
theorem exists_bag_K5 (D : TreeDecomposition (⊤ : SimpleGraph (Fin 5))) :
    ∃ x, D.bag x = Finset.univ ∧
      treewidth ((⊤ : SimpleGraph (Fin 5)).induce (D.bag x : Set (Fin 5))) = 4 := by
  obtain ⟨x, hx⟩ := D.exists_bag_of_clique Finset.univ fun _ _ _ _ h => h
  have hx : D.bag x = Finset.univ := Finset.univ_subset_iff.1 hx
  refine ⟨x, hx, ?_⟩
  have h : (⊤ : SimpleGraph (Fin 5)).induce (D.bag x : Set (Fin 5)) = ⊤ := by
    ext a b
    simp only [comap_adj, top_adj, Function.Embedding.subtype_apply, ne_eq, Subtype.ext_iff]
  rw [h, treewidth_top, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, hx,
    Finset.card_univ, Fintype.card_fin]
  rfl

/-- **Problem 1 of Hendrey and Wood, with the best constant.** The number four is the least `c`
such that every finite graph of maximum degree at most four has an optimal tree-decomposition in
which every bag has treewidth at most `c`. -/
theorem four_isLeast :
    IsLeast {c : ℤ | ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 4 → ∃ D : TreeDecomposition G, D.Optimal ∧
        ∀ x, treewidth (G.induce (D.bag x : Set V)) ≤ c} 4 := by
  refine ⟨fun V _ G _ hd => exists_optimal_bags_treewidth_le_four G hd, fun c hc => ?_⟩
  obtain ⟨D, -, hD⟩ := hc (Fin 5) ⊤ (maxDegree_le_of_forall_degree_le _ _ fun v => by
    have := (⊤ : SimpleGraph (Fin 5)).degree_lt_card_verts v
    rw [Fintype.card_fin] at this
    omega)
  obtain ⟨x, -, hx⟩ := exists_bag_K5 D
  exact hx ▸ hD x

universe v

/-- An isomorphism of finite graphs does not increase the treewidth. -/
lemma treewidth_le_of_iso {V : Type u} {W : Type v} [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : treewidth H ≤ treewidth G := by
  obtain ⟨D, hD⟩ := exists_optimal G
  let D' : TreeDecomposition H :=
    { Node := D.Node
      tree := D.tree
      isTree := D.isTree
      bag := fun x => (D.bag x).map e.toEquiv.toEmbedding
      connected := fun v => by
        have h : {x | v ∈ (D.bag x).map e.toEquiv.toEmbedding} = {x | e.symm v ∈ D.bag x} := by
          ext x
          exact Finset.mem_map_equiv
        rw [h]
        exact D.connected _
      edge := fun v w h => by
        obtain ⟨x, h1, h2⟩ := D.edge (e.symm v) (e.symm w) (e.symm.map_adj_iff.2 h)
        exact ⟨x, Finset.mem_map_equiv.2 h1, Finset.mem_map_equiv.2 h2⟩ }
  have h : D'.width = D.width := by
    simp only [TreeDecomposition.width, TreeDecomposition.maxBag, D', Finset.card_map]
  rw [← show D.width = treewidth G from hD, ← h]
  exact D'.treewidth_le_width

/-- Isomorphic finite graphs have the same treewidth, also across universes. -/
theorem treewidth_congr {V : Type u} {W : Type v} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : treewidth G = treewidth H :=
  le_antisymm (treewidth_le_of_iso e.symm) (treewidth_le_of_iso e)

/-- The constant four is best possible for the finite vertex types of every universe. -/
theorem four_isLeast_univ :
    IsLeast {c : ℤ | ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 4 → ∃ D : TreeDecomposition G, D.Optimal ∧
        ∀ x, treewidth (G.induce (D.bag x : Set V)) ≤ c} 4 := by
  refine ⟨fun V _ G _ hd => exists_optimal_bags_treewidth_le_four G hd, fun c hc => ?_⟩
  obtain ⟨D, -, hD⟩ := hc (ULift.{u} (Fin 5)) ⊤ (maxDegree_le_of_forall_degree_le _ _ fun v => by
    have := (⊤ : SimpleGraph (ULift.{u} (Fin 5))).degree_lt_card_verts v
    rw [Fintype.card_ulift, Fintype.card_fin] at this
    omega)
  obtain ⟨x, hx⟩ := D.exists_bag_of_clique Finset.univ fun _ _ _ _ h => h
  have hx : D.bag x = Finset.univ := Finset.univ_subset_iff.1 hx
  have h : (⊤ : SimpleGraph (ULift.{u} (Fin 5))).induce (D.bag x : Set _) = ⊤ := by
    ext a b
    simp only [comap_adj, top_adj, Function.Embedding.subtype_apply, ne_eq, Subtype.ext_iff]
  have h4 := hD x
  rw [h, treewidth_top, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, hx,
    Finset.card_univ, Fintype.card_ulift, Fintype.card_fin] at h4
  exact h4

/-- A graph with an edge has treewidth at least one. -/
theorem one_le_treewidth {V : Type u} [Fintype V] {G : SimpleGraph V} {v w : V} (h : G.Adj v w) :
    1 ≤ treewidth G := by
  obtain ⟨D, hD⟩ := exists_optimal G
  obtain ⟨x, h1, h2⟩ := D.edge v w h
  have h3 : ({v, w} : Finset V).card ≤ (D.bag x).card :=
    Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2))
  rw [Finset.card_pair h.ne] at h3
  have h4 := D.card_bag_le_maxBag x
  rw [← show D.width = treewidth G from hD, TreeDecomposition.width]
  omega

end OptimalTreeDecompositions
