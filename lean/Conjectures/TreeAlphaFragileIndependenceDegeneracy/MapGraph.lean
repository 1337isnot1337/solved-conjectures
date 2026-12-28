import Conjectures.TreeAlphaFragileIndependenceDegeneracy.Counting
import Conjectures.TreeAlphaFragileIndependenceDegeneracy.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The clique cover degeneracy of map graphs

* `IsMapGraph`: map graphs of Euler genus at most `g`.
* `IsMapGraph.cliqueCoverDegeneracy_le`: the upper bound in Proposition 3.
-/

namespace TreeAlphaFragileIndependenceDegeneracy

open SimpleGraph
open scoped Classical

universe u

variable {V : Type u} {G : SimpleGraph V} {g : ℕ}

/-- `G` is a `g`-map graph: there is a bipartite graph `A` of Euler genus at most `g` with parts `V` and
`Y` (a finite set) such that two vertices of `G` are adjacent if and only if they have a common neighbour
in `A`. -/
def IsMapGraph (g : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (A : SimpleGraph (V ⊕ Fin m)),
    (∀ u v, ¬ A.Adj (.inl u) (.inl v)) ∧ (∀ y z, ¬ A.Adj (.inr y) (.inr z)) ∧
    EulerGenusAtMost A g ∧
    ∀ u v, G.Adj u v ↔ u ≠ v ∧ ∃ y, A.Adj (.inl u) (.inr y) ∧ A.Adj (.inl v) (.inr y)

/-- A graph that is isomorphic to an induced subgraph of a `g`-map graph is a `g`-map graph. -/
theorem IsMapGraph.of_embedding {V' : Type*} {G' : SimpleGraph V'} (hG : IsMapGraph g G)
    (f : G' ↪g G) : IsMapGraph g G' := by
  obtain ⟨m, A, h1, h2, h3, h4⟩ := hG
  refine ⟨m, A.comap (Sum.map f id), fun u v => h1 (f u) (f v), fun y z => h2 y z, h3.mono ?_,
    fun u v => ?_⟩
  · exact ⟨⟨⟨Sum.map f id, fun h => h⟩, f.injective.sumMap Function.injective_id⟩⟩
  · rw [← f.map_adj_iff]
    refine (h4 (f u) (f v)).trans (and_congr_left fun _ => ?_)
    exact not_congr f.injective.eq_iff

/-- Induced subgraphs of `g`-map graphs are `g`-map graphs. -/
theorem IsMapGraph.induce (hG : IsMapGraph g G) (X : Set V) : IsMapGraph g (G.induce X) :=
  hG.of_embedding (Embedding.induce X)

lemma cliqueCoverNum_le {W : Type u} {H : SimpleGraph W} (𝒦 : Finset (Set W))
    (h1 : ∀ K ∈ 𝒦, H.IsClique K) (h2 : ∀ v, ∃ K ∈ 𝒦, v ∈ K) : cliqueCoverNum H ≤ 𝒦.card :=
  Nat.sInf_le ⟨𝒦, rfl, h1, h2⟩

lemma cliqueCoverNum_le_card {W : Type u} [Finite W] (H : SimpleGraph W) :
    cliqueCoverNum H ≤ Nat.card W := by
  have := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card]
  refine (cliqueCoverNum_le (Finset.univ.image fun w : W => ({w} : Set W)) ?_ fun v => ?_).trans
    Finset.card_image_le
  · intro K hK
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hK
    simp
  · exact ⟨{v}, Finset.mem_image.2 ⟨v, Finset.mem_univ _, rfl⟩, rfl⟩

/-- A neighbourhood in an induced subgraph that is covered by cliques of `G`. -/
lemma cliqueCoverNum_neighborSet_le {X : Set V} (x : X) (𝒦 : Finset (Set V))
    (h1 : ∀ K ∈ 𝒦, G.IsClique K) (h2 : ∀ v ∈ X, G.Adj x v → ∃ K ∈ 𝒦, v ∈ K) :
    cliqueCoverNum ((G.induce X).induce ((G.induce X).neighborSet x)) ≤ 𝒦.card := by
  let f : (G.induce X).neighborSet x → V := fun v => v.1.1
  refine (cliqueCoverNum_le (𝒦.image fun K => f ⁻¹' K) ?_ fun v => ?_).trans Finset.card_image_le
  · intro K hK
    obtain ⟨K', hK', rfl⟩ := Finset.mem_image.1 hK
    intro a ha b hb hab
    exact h1 K' hK' ha hb fun h => hab (Subtype.ext (Subtype.ext h))
  · obtain ⟨K, hK, hv⟩ := h2 v.1.1 v.1.2 v.2
    exact ⟨_, Finset.mem_image.2 ⟨K, hK, rfl⟩, hv⟩

/-- In every nonempty set `X₀` of vertices of a `g`-map graph there is a vertex `x` whose neighbourhood in
`X₀` is covered by at most `8 + 8 g / |X₀|` cliques. -/
theorem IsMapGraph.exists_vertex [Finite V] (hG : IsMapGraph g G) {X₀ : Finset V}
    (hne : X₀.Nonempty) :
    ∃ x ∈ X₀, ∃ 𝒦 : Finset (Set V), X₀.card * 𝒦.card ≤ 8 * X₀.card + 8 * g ∧
      (∀ K ∈ 𝒦, G.IsClique K) ∧ ∀ v ∈ X₀, G.Adj x v → ∃ K ∈ 𝒦, v ∈ K := by
  obtain ⟨m, A, -, -, hA, hadj⟩ := hG
  obtain ⟨Y₁, h1, h2⟩ := exists_irredundant A X₀
  obtain ⟨x, hx, h3⟩ := h1.exists_small hA hne
  refine ⟨x, hx, (nbrY A Y₁ x).image fun y => {v | A.Adj (.inl v) (.inr y)}, ?_, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left _ Finset.card_image_le).trans h3
  · intro K hK
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hK
    exact fun a ha b hb hab => (hadj a b).2 ⟨hab, y, ha, hb⟩
  · intro v hv h
    obtain ⟨h4, h5⟩ := (hadj x v).1 h
    obtain ⟨y, hy, h6, h7⟩ := h2 x hx v hv h4 h5
    exact ⟨_, Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy, h6⟩, rfl⟩, h7⟩

/-- **Proposition 3, upper bound.** Every `g`-map graph has clique cover degeneracy at most
`8 + √(8g)`. -/
theorem IsMapGraph.cliqueCoverDegeneracy_le [Finite V] (hG : IsMapGraph g G) :
    (cliqueCoverDegeneracy G : ℝ) ≤ 8 + √(8 * g) := by
  have := Fintype.ofFinite V
  have h0 : (0 : ℝ) ≤ 8 + √(8 * g) := by positivity
  suffices cliqueCoverDegeneracy G ≤ ⌊8 + √(8 * g)⌋₊ from
    (Nat.cast_le.2 this).trans (Nat.floor_le h0)
  refine csSup_le' ?_
  rintro d ⟨X, hX, hd⟩
  refine Nat.le_floor ?_
  have hne : X.toFinset.Nonempty := Set.toFinset_nonempty.2 hX
  set n := X.toFinset.card with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hne.card_pos
  have hsq : √(8 * (g : ℝ)) * √(8 * g) = 8 * g := Real.mul_self_sqrt (by positivity)
  by_cases hng : √(8 * (g : ℝ)) < n
  · obtain ⟨x, hx, 𝒦, h1, h2, h3⟩ := hG.exists_vertex hne
    have hxX := Set.mem_toFinset.1 hx
    have h4 := (hd ⟨x, hxX⟩).trans (cliqueCoverNum_neighborSet_le ⟨x, hxX⟩ 𝒦 h2
      fun v hv => h3 v (Set.mem_toFinset.2 hv))
    have h5 : (n : ℝ) * d ≤ 8 * n + 8 * g := by
      exact_mod_cast (Nat.mul_le_mul_left n h4).trans h1
    refine le_of_mul_le_mul_left ?_ hn0
    have h6 : √(8 * (g : ℝ)) * √(8 * g) ≤ n * √(8 * g) :=
      mul_le_mul_of_nonneg_right hng.le (Real.sqrt_nonneg _)
    linarith
  · push Not at hng
    obtain ⟨x, hx⟩ := hX
    have h1 := (hd ⟨x, hx⟩).trans (cliqueCoverNum_le_card _)
    have h2 : Nat.card ((G.induce X).neighborSet ⟨x, hx⟩) ≤ n := by
      rw [hn, ← Nat.card_eq_finsetCard]
      exact Nat.card_le_card_of_injective
        (fun v => (⟨v.1.1, Set.mem_toFinset.2 v.1.2⟩ : X.toFinset)) fun a b h =>
          Subtype.ext (Subtype.ext (congrArg (fun w : X.toFinset => (w : V)) h))
    have h3 : (d : ℝ) ≤ n := by exact_mod_cast h1.trans h2
    linarith

lemma HasDenseSubgraph.le_cliqueCoverDegeneracy [Finite V] {d : ℕ}
    (h : HasDenseSubgraph (fun {_} H => cliqueCoverNum H) G d) : d ≤ cliqueCoverDegeneracy G := by
  refine le_csSup ⟨Nat.card V, ?_⟩ h
  rintro d ⟨X, ⟨x, hx⟩, h⟩
  refine (h ⟨x, hx⟩).trans ((cliqueCoverNum_le_card _).trans ?_)
  exact Nat.card_le_card_of_injective (fun y => (y.1.1 : V)) fun a b h =>
    Subtype.ext (Subtype.ext h)

end TreeAlphaFragileIndependenceDegeneracy
