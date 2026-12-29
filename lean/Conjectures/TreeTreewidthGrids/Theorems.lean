import Conjectures.TreeTreewidthGrids.Planes
import Conjectures.TreeTreewidthGrids.Realization
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Theorems 1 and 2, and the upper bound

* `exists_vertex_set`: Theorem 2.
* `IsTriangulation`: the triangulations of a Cartesian product of three graphs.
* `le_treeTreewidth`: Theorem 1.
* `treeTreewidth_le_of_grid`: the upper bound `4 n - 1`.
* `not_bounded_grids`: the answer to Open Problem 4.30.
* `le_treeTreewidth_of_bramble`: the bound in Corollary 3.
-/

namespace TreeTreewidthGrids

open SimpleGraph
open NearestNeighbourProducts (TreeDecomposition HasWidthAtMost treewidth treewidth_le_iff)
open scoped Classical

universe u

/-! ## Theorem 2 -/

section Two

variable {V : Type*} [Fintype V]

omit [Fintype V] in
lemma ofComplex_sup (K L : PreAbstractSimplicialComplex V) :
    ofComplex (K ⊔ L) = (ofComplex K).union (ofComplex L) := by
  ext x <;> exact Iff.rfl

/-- **Theorem 2.** Let `𝒵` be a family of simplicial complexes whose edges are edges of `G`, such that the
union of any three members, which need not be distinct, is simply connected. Then a set of at most
`2 tree-tw(G) + 2` vertices contains a vertex of every member.

In the written theorem the members are subcomplexes of one complex of dimension at most two. This is not
needed: only the vertices, edges and triangles of the members are used. -/
theorem exists_vertex_set (G : SimpleGraph V) (𝒵 : Set (PreAbstractSimplicialComplex V))
    (hG : ∀ Z ∈ 𝒵, ∀ u v, u ≠ v → {u, v} ∈ Z.faces → G.Adj u v)
    (hZ : ∀ Z₁ ∈ 𝒵, ∀ Z₂ ∈ 𝒵, ∀ Z₃ ∈ 𝒵, SimplyConnectedSpace (realization (Z₁ ⊔ Z₂ ⊔ Z₃))) :
    ∃ W : Finset V, W.card ≤ 2 * treeTreewidth G + 2 ∧ ∀ Z ∈ 𝒵, ∃ v ∈ W, {v} ∈ Z.faces := by
  obtain ⟨W, hW, h⟩ := exists_hitting_set (treeTreewidth_le_iff.1 le_rfl)
    (fun Z : 𝒵 => ofComplex Z.1)
    (fun Z e he => or_iff_not_imp_left.2 fun hne => hG _ Z.2 _ _ hne he) (fun Z₁ Z₂ Z₃ => by
      rw [← ofComplex_sup, ← ofComplex_sup]
      exact good_of_simplyConnected (hZ _ Z₁.2 _ Z₂.2 _ Z₃.2))
  exact ⟨W, hW, fun Z hZ => h ⟨Z, hZ⟩⟩

/-- **The bound in Corollary 3.** Let `X j i` be complexes whose edges are edges of `G`, such that for each
`j` the complexes `X j i` with different `i` have no common vertex. If all unions
`X 0 i₀ ∪ X 1 i₁ ∪ X 2 i₂` belong to a bramble, that is a family of simply connected complexes that is
closed under unions, then `n / 2 - 1 ≤ tree-tw(G)`. -/
theorem le_treeTreewidth_of_bramble (G : SimpleGraph V) {n : ℕ}
    (X : Fin 3 → Fin n → PreAbstractSimplicialComplex V)
    (hG : ∀ j i u v, u ≠ v → {u, v} ∈ (X j i).faces → G.Adj u v)
    (hdisj : ∀ j i i' v, {v} ∈ (X j i).faces → {v} ∈ (X j i').faces → i = i')
    (𝓑 : Set (PreAbstractSimplicialComplex V)) (hsc : ∀ Z ∈ 𝓑, SimplyConnectedSpace (realization Z))
    (hsup : ∀ Z ∈ 𝓑, ∀ Z' ∈ 𝓑, Z ⊔ Z' ∈ 𝓑) (hX : ∀ i₀ i₁ i₂, X 0 i₀ ⊔ X 1 i₁ ⊔ X 2 i₂ ∈ 𝓑) :
    (n : ℝ) / 2 - 1 ≤ treeTreewidth G := by
  obtain ⟨W, hW, hit⟩ := exists_vertex_set G {Z | ∃ i₀ i₁ i₂, Z = X 0 i₀ ⊔ X 1 i₁ ⊔ X 2 i₂}
    (by
      rintro _ ⟨i₀, i₁, i₂, rfl⟩ u v huv ((h | h) | h)
      exacts [hG _ _ u v huv h, hG _ _ u v huv h, hG _ _ u v huv h])
    (by
      rintro _ ⟨a, b, c, rfl⟩ _ ⟨a', b', c', rfl⟩ _ ⟨a'', b'', c'', rfl⟩
      exact hsc _ (hsup _ (hsup _ (hX _ _ _) _ (hX _ _ _)) _ (hX _ _ _)))
  obtain ⟨j, hj⟩ : ∃ j, ∀ i, ∃ v ∈ W, {v} ∈ (X j i).faces := by
    by_contra hcon
    push Not at hcon
    choose i hi using hcon
    obtain ⟨v, hv, (h | h) | h⟩ := hit _ ⟨i 0, i 1, i 2, rfl⟩
    exacts [hi 0 v hv h, hi 1 v hv h, hi 2 v hv h]
  choose f hf hf' using hj
  have h1 : n ≤ W.card := by
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n))) (t := W) f
      (fun i _ => hf i) (fun i _ i' _ h => hdisj j i i' (f i) (hf' i) (h ▸ hf' i'))
    simpa using this
  have h2 : (n : ℝ) ≤ 2 * treeTreewidth G + 2 := by exact_mod_cast h1.trans hW
  linarith

end Two

/-! ## Theorem 1 -/

/-- Tree-treewidth does not increase when passing to a contained graph. -/
lemma HasTreeTreewidthAtMost.of_embedding {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} (h : HasTreeTreewidthAtMost H k) (f : V → W) (hf : Function.Injective f)
    (hadj : ∀ x y, G.Adj x y → H.Adj (f x) (f y)) : HasTreeTreewidthAtMost G k := by
  obtain ⟨ι, hι, D, hD⟩ := h
  refine ⟨ι, hι, ⟨D.tree, D.isTree, fun i => (D.bag i).preimage f hf.injOn, fun v => ?_,
    fun x y hxy => ?_⟩, fun i => ?_⟩
  · have : {i | v ∈ (D.bag i).preimage f hf.injOn} = {i | f v ∈ D.bag i} := by
      ext i; simp
    rw [this]; exact D.connected (f v)
  · simpa using D.edge _ _ (hadj x y hxy)
  · exact treewidth_le_iff.2 ((treewidth_le_iff.1 (hD i)).of_embedding
      (fun x => ⟨f x.1, by simpa using x.2⟩)
      (fun x y h => Subtype.ext (hf (congrArg Subtype.val h))) fun x y h => hadj _ _ h)

section One

variable {V₁ V₂ V₃ : Type u}

/-- `G` is a triangulation of the Cartesian product `H₁ □ H₂ □ H₃`: it is obtained from the product by
adding exactly one of the two diagonals of every `4`-cycle that is given by an edge in two of the
factors and a vertex in the third one. -/
structure IsTriangulation (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (H₃ : SimpleGraph V₃)
    (G : SimpleGraph ((V₁ × V₂) × V₃)) : Prop where
  /-- The edges of the product are edges of `G`. -/
  box : H₁ □ H₂ □ H₃ ≤ G
  face₁₂ : ∀ a a' b b' c, H₁.Adj a a' → H₂.Adj b b' →
    Xor (G.Adj ((a, b), c) ((a', b'), c)) (G.Adj ((a, b'), c) ((a', b), c))
  face₁₃ : ∀ a a' b c c', H₁.Adj a a' → H₃.Adj c c' →
    Xor (G.Adj ((a, b), c) ((a', b), c')) (G.Adj ((a, b), c') ((a', b), c))
  face₂₃ : ∀ a b b' c c', H₂.Adj b b' → H₃.Adj c c' →
    Xor (G.Adj ((a, b), c) ((a, b'), c')) (G.Adj ((a, b), c') ((a, b'), c))
  /-- All other edges of `G` are diagonals of these cycles. -/
  edge : ∀ p q, G.Adj p q → (H₁ □ H₂ □ H₃).Adj p q ∨
    (H₁.Adj p.1.1 q.1.1 ∧ H₂.Adj p.1.2 q.1.2 ∧ p.2 = q.2) ∨
    (H₁.Adj p.1.1 q.1.1 ∧ p.1.2 = q.1.2 ∧ H₃.Adj p.2 q.2) ∨
    (p.1.1 = q.1.1 ∧ H₂.Adj p.1.2 q.1.2 ∧ H₃.Adj p.2 q.2)

/-- The three factors as a family. -/
def Fam (V₁ V₂ V₃ : Type u) : Fin 3 → Type u
  | 0 => V₁
  | 1 => V₂
  | 2 => V₃

/-- The three graphs as a family. -/
def fam (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (H₃ : SimpleGraph V₃) :
    ∀ i, SimpleGraph (Fam V₁ V₂ V₃ i)
  | 0 => H₁
  | 1 => H₂
  | 2 => H₃

/-- A point of the product, given by its three coordinates. -/
def toTriple (p : ∀ i, Fam V₁ V₂ V₃ i) : (V₁ × V₂) × V₃ := ((p 0, p 1), p 2)

lemma toTriple_injective : Function.Injective (toTriple (V₁ := V₁) (V₂ := V₂) (V₃ := V₃)) := by
  intro p q h
  have h0 := congrArg (fun x => x.1.1) h
  have h1 := congrArg (fun x => x.1.2) h
  have h2 := congrArg (fun x => x.2) h
  ext i
  fin_cases i
  exacts [h0, h1, h2]

lemma IsTriangulation.contains {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} {H₃ : SimpleGraph V₃}
    {G : SimpleGraph ((V₁ × V₂) × V₃)} (h : IsTriangulation H₁ H₂ H₃ G) :
    ContainsTriangulation (fam H₁ H₂ H₃) (G.comap toTriple) := by
  constructor
  · intro p i x hx
    refine h.box ?_
    fin_cases i
    · exact Or.inl ⟨Or.inl ⟨hx, rfl⟩, rfl⟩
    · exact Or.inl ⟨Or.inr ⟨hx, rfl⟩, rfl⟩
    · exact Or.inr ⟨hx, rfl⟩
  · intro p i j x y hij hx hy
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact (h.face₁₂ _ _ _ _ (p 2) hx hy).or.imp id fun h => h.symm
    · exact (h.face₁₃ _ _ (p 1) _ _ hx hy).or.imp id fun h => h.symm
    · exact (h.face₁₂ _ _ _ _ (p 2) hy hx).or
    · exact absurd rfl hij
    · exact (h.face₂₃ (p 0) _ _ _ _ hx hy).or.imp id fun h => h.symm
    · exact (h.face₁₃ _ _ (p 1) _ _ hy hx).or
    · exact (h.face₂₃ (p 0) _ _ _ _ hy hx).or
    · exact absurd rfl hij

/-- **Theorem 1.** Let `H₁`, `H₂`, `H₃` be connected graphs with at least `n` vertices each. Every
triangulation `G` of `H₁ □ H₂ □ H₃` satisfies `tree-tw(G) ≥ n / 2 - 1`. -/
theorem le_treeTreewidth [Finite V₁] [Finite V₂] [Finite V₃] {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} {H₃ : SimpleGraph V₃} (h₁ : H₁.Connected) (h₂ : H₂.Connected)
    (h₃ : H₃.Connected) {n : ℕ} (n₁ : n ≤ Nat.card V₁) (n₂ : n ≤ Nat.card V₂) (n₃ : n ≤ Nat.card V₃)
    {G : SimpleGraph ((V₁ × V₂) × V₃)} (hG : IsTriangulation H₁ H₂ H₃ G) :
    (n : ℝ) / 2 - 1 ≤ treeTreewidth G := by
  have hfin : ∀ i, Finite (Fam V₁ V₂ V₃ i) := fun i => by
    fin_cases i
    exacts [‹Finite V₁›, ‹Finite V₂›, ‹Finite V₃›]
  have h := le_of_hasTreeTreewidthAtMost (n := n) (H := fam H₁ H₂ H₃) (fun i => by
    fin_cases i
    exacts [h₁, h₂, h₃]) hG.contains (fun i => by
    fin_cases i
    exacts [n₁, n₂, n₃]) ((treeTreewidth_le_iff.1 le_rfl).of_embedding toTriple toTriple_injective
      fun _ _ h => h)
  have h2 : (n : ℝ) ≤ 2 * treeTreewidth G + 2 := by exact_mod_cast h
  linarith

end One

/-! ## The upper bound -/

/-- Layers give a tree-decomposition whose tree is a path. -/
lemma exists_layers {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ} (hn : 0 < n) (f : V → Fin n)
    (hf : ∀ x y, G.Adj x y → (f x).val ≤ (f y).val + 1) :
    ∃ D : TreeDecomposition G (Fin n), ∀ i, ∀ x ∈ D.bag i, (f x).val = i ∨ (f x).val = i + 1 := by
  refine ⟨⟨pathGraph n, isTree_pathGraph.2 hn.ne',
    fun i => Finset.univ.filter fun x => (f x).val = i ∨ (f x).val = i + 1, fun v => ?_, ?_⟩,
    fun i x hx => (Finset.mem_filter.1 hx).2⟩
  · have hv : f v ∈ {i : Fin n | v ∈ Finset.univ.filter fun x => (f x).val = i ∨ (f x).val = i + 1} :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩
    have : Nonempty {i : Fin n | v ∈ Finset.univ.filter fun x => (f x).val = i ∨ (f x).val = i + 1} :=
      ⟨⟨_, hv⟩⟩
    have h : ∀ i : {i : Fin n | v ∈ Finset.univ.filter fun x => (f x).val = i ∨ (f x).val = i + 1},
        ((pathGraph n).induce _).Reachable i ⟨_, hv⟩ := by
      intro i
      rcases (Finset.mem_filter.1 i.2).2 with h | h
      · rw [show i = ⟨_, hv⟩ from Subtype.ext (Fin.ext h.symm)]
      · exact Adj.reachable (pathGraph_adj.2 (Or.inl h.symm))
    exact ⟨fun a b => (h a).trans (h b).symm⟩
  · intro x y h
    have h1 := hf x y h
    have h2 := hf y x h.symm
    by_cases h3 : (f x).val ≤ (f y).val
    · exact ⟨f x, by simp, by simp; omega⟩
    · exact ⟨f y, by simp; omega, by simp⟩

/-- **The upper bound.** If the coordinates of adjacent points of `[n]³` differ by at most one, then the
tree-treewidth is at most `4 n - 1`. In particular all diagonals of the unit cubes may be edges. -/
theorem treeTreewidth_le_of_grid {n : ℕ} (hn : 0 < n) (G : SimpleGraph ((Fin n × Fin n) × Fin n))
    (hG : ∀ p q, G.Adj p q → p.1.1.val ≤ q.1.1.val + 1 ∧ p.1.2.val ≤ q.1.2.val + 1 ∧
      p.2.val ≤ q.2.val + 1) : treeTreewidth G ≤ 4 * n - 1 := by
  obtain ⟨D, hD⟩ := exists_layers G hn (fun p => p.2) fun p q h => (hG p q h).2.2
  refine treeTreewidth_le_iff.2 ⟨Fin n, inferInstance, D, fun i => treewidth_le_iff.2 ?_⟩
  obtain ⟨D', hD'⟩ := exists_layers (G.induce {v | v ∈ D.bag i}) hn (fun p => p.1.1.1)
    fun p q h => (hG p.1 q.1 h).1
  refine ⟨Fin n, inferInstance, D', fun j => ?_⟩
  have h := Finset.card_le_card_of_injOn (s := D'.bag j)
    (t := (Finset.univ : Finset ((Bool × Bool) × Fin n)))
    (fun p => ((decide (p.1.1.1.val = j), decide (p.1.2.val = i)), p.1.1.2)) (fun _ _ => Finset.mem_univ _)
    (by
      rintro ⟨⟨⟨a, b⟩, c⟩, hp⟩ hp' ⟨⟨⟨a', b'⟩, c'⟩, hq⟩ hq' h
      have h1 := hD i _ hp
      have h2 := hD i _ hq
      have h3 := hD' j _ hp'
      have h4 := hD' j _ hq'
      simp only [Prod.mk.injEq, decide_eq_decide] at h h1 h2 h3 h4
      obtain ⟨⟨h5, h6⟩, h7⟩ := h
      refine Subtype.ext (Prod.ext (Prod.ext (Fin.ext ?_) h7) (Fin.ext ?_)) <;> dsimp only <;> omega)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  omega

/-- The two bounds for triangulated grids. -/
theorem triangulated_grid_bounds {n : ℕ} (hn : 0 < n) {G : SimpleGraph ((Fin n × Fin n) × Fin n)}
    (hG : IsTriangulation (pathGraph n) (pathGraph n) (pathGraph n) G) :
    (n : ℝ) / 2 - 1 ≤ treeTreewidth G ∧ treeTreewidth G ≤ 4 * n - 1 := by
  have hc : (pathGraph n).Connected := connected_pathGraph.2 hn.ne'
  refine ⟨le_treeTreewidth hc hc hc (by simp) (by simp) (by simp) hG,
    treeTreewidth_le_of_grid hn G fun p q h => ?_⟩
  have := hG.edge p q h
  simp only [boxProd_adj, pathGraph_adj, Prod.ext_iff, Fin.ext_iff] at this
  omega

/-- Every coordinate of `q` is that of `p` or larger by one. -/
def Up {n : ℕ} (p q : (Fin n × Fin n) × Fin n) : Prop :=
  (p.1.1.val ≤ q.1.1.val ∧ q.1.1.val ≤ p.1.1.val + 1) ∧
    (p.1.2.val ≤ q.1.2.val ∧ q.1.2.val ≤ p.1.2.val + 1) ∧ (p.2.val ≤ q.2.val ∧ q.2.val ≤ p.2.val + 1)

/-- The triangulated grid in which every diagonal joins a point to a point with larger coordinates. -/
def standardGrid (n : ℕ) : SimpleGraph ((Fin n × Fin n) × Fin n) where
  Adj p q := p ≠ q ∧ (p.1.1.val = q.1.1.val ∨ p.1.2.val = q.1.2.val ∨ p.2.val = q.2.val) ∧
    (Up p q ∨ Up q p)
  symm := ⟨fun _ _ ⟨h, h', h''⟩ => ⟨h.symm, h'.imp Eq.symm (Or.imp Eq.symm Eq.symm), h''.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma isTriangulation_standardGrid (n : ℕ) :
    IsTriangulation (pathGraph n) (pathGraph n) (pathGraph n) (standardGrid n) := by
  constructor
  · rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ h
    simp only [boxProd_adj, pathGraph_adj, Prod.ext_iff, Fin.ext_iff] at h
    simp only [standardGrid, Up, ne_eq, Prod.ext_iff, Fin.ext_iff]
    omega
  · intro a a' b b' c h h'
    simp only [pathGraph_adj] at h h'
    simp only [xor_def, standardGrid, Up, ne_eq, Prod.ext_iff, Fin.ext_iff, and_true, true_and, or_true]
    rcases h with h | h <;> rcases h' with h' | h' <;> omega
  · intro a a' b c c' h h'
    simp only [pathGraph_adj] at h h'
    simp only [xor_def, standardGrid, Up, ne_eq, Prod.ext_iff, Fin.ext_iff, and_true, true_and, or_true,
      true_or]
    rcases h with h | h <;> rcases h' with h' | h' <;> omega
  · intro a b b' c c' h h'
    simp only [pathGraph_adj] at h h'
    simp only [xor_def, standardGrid, Up, ne_eq, Prod.ext_iff, Fin.ext_iff, true_and, true_or]
    rcases h with h | h <;> rcases h' with h' | h' <;> omega
  · rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ ⟨h, h', h''⟩
    simp only [Up, ne_eq, Prod.ext_iff, Fin.ext_iff] at h h' h''
    simp only [boxProd_adj, pathGraph_adj, Prod.ext_iff, Fin.ext_iff]
    rcases h'' with h'' | h'' <;> rcases h' with h' | h' | h' <;> omega

/-- **The answer to Open Problem 4.30 is no.** For every bound `C` and every `n ≥ 2 C + 3` there is a
triangulated `n × n × n` grid, and all of them have tree-treewidth greater than `C`. -/
theorem not_bounded_grids (C n : ℕ) (hn : 2 * C + 3 ≤ n) :
    (∃ G, IsTriangulation (pathGraph n) (pathGraph n) (pathGraph n) G) ∧
      ∀ G, IsTriangulation (pathGraph n) (pathGraph n) (pathGraph n) G → C < treeTreewidth G := by
  refine ⟨⟨_, isTriangulation_standardGrid n⟩, fun G hG => ?_⟩
  have h := (triangulated_grid_bounds (by omega) hG).1
  have h2 : (2 * C + 3 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (C : ℝ) < treeTreewidth G := by linarith
  exact_mod_cast h3

end TreeTreewidthGrids

namespace TreeTreewidthGrids

open SimpleGraph
open NearestNeighbourProducts (TreeDecomposition HasWidthAtMost treewidth treewidth_le_iff)
open scoped Classical

/-- The tree-treewidth of a finite graph is at most its treewidth. -/
theorem treeTreewidth_le_treewidth {V : Type*} [Finite V] (G : SimpleGraph V) :
    treeTreewidth G ≤ treewidth G := by
  obtain ⟨ι, hι, D, hD⟩ := treewidth_le_iff.1 (le_refl (treewidth G))
  refine treeTreewidth_le_iff.2 ⟨ι, hι, D, fun t => treewidth_le_iff.2 ?_⟩
  refine NearestNeighbourProducts.hasWidthAtMost_of_card _ ?_
  have h : Nat.card {v | v ∈ D.bag t} = (D.bag t).card := by simp
  exact h.le.trans (hD t)

/-- A clique has at most `tree-tw(G) + 1` vertices. -/
theorem card_clique_le {V : Type*} [Finite V] {G : SimpleGraph V} {K : Finset V}
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) : K.card ≤ treeTreewidth G + 1 := by
  obtain ⟨ι, hι, D, hD⟩ := treeTreewidth_le_iff.1 (le_refl (treeTreewidth G))
  obtain ⟨t, ht⟩ := D.exists_bag_clique K.finite_toSet hK
  obtain ⟨κ, hκ, D', hD'⟩ := treewidth_le_iff.1 (hD t)
  obtain ⟨a, ha⟩ := D'.exists_bag_clique (K := {x | x.1 ∈ K}) (Set.toFinite _)
    fun x hx y hy h => hK _ hx _ hy fun h' => h (Subtype.ext h')
  refine le_trans ?_ (hD' a)
  refine Finset.card_le_card_of_surjOn (fun x => x.1) fun x hx => ?_
  exact ⟨⟨x, ht x hx⟩, ha _ hx, rfl⟩

/-- The complete graph with `m + 1` vertices has tree-treewidth `m`. -/
theorem treeTreewidth_top (m : ℕ) : treeTreewidth (⊤ : SimpleGraph (Fin (m + 1))) = m := by
  apply le_antisymm
  · refine (treeTreewidth_le_treewidth _).trans (treewidth_le_iff.2 ?_)
    exact NearestNeighbourProducts.hasWidthAtMost_of_card _ (by simp)
  · have h := card_clique_le (G := (⊤ : SimpleGraph (Fin (m + 1)))) (K := Finset.univ)
      fun x _ y _ h => h
    simpa using h

end TreeTreewidthGrids
