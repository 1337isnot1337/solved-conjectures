import Conjectures.Erdos1033Orders

/-!
# The upper construction for Erdős 1033

Use the four parts of Wouter CvB's construction, with the integer rounding
and additive correction in the written proof. Relabeling by an arbitrary
bijection puts the example on Fin n.
-/
namespace Erdos1033
open scoped Classical
open Finset SimpleGraph
noncomputable section

private lemma edges_of_total {n : ℕ} (G : SimpleGraph (Fin n))
    (ht : (n : ℝ)^2 / 2 < ∑ u, (G.degree u : ℝ)) :
    (n : ℝ)^2 / 4 < (G.edgeFinset.card : ℝ) := by
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat] at ht
  linarith

private theorem put_on_fin {n : ℕ} {V : Type} [Fintype V] (G : SimpleGraph V)
    (e : Fin n ≃ V)
    (ht : (n : ℝ)^2 / 2 < ∑ u, (G.degree u : ℝ))
    (hc : ∀ u v z, G.Adj u v → G.Adj v z → G.Adj z u →
      (G.degree u : ℝ) + G.degree v + G.degree z ≤ yConst * n + 300) :
    ∃ F : SimpleGraph (Fin n), (n : ℝ)^2 / 4 < (F.edgeFinset.card : ℝ) ∧
      ∀ a b c, IsTriangle F a b c →
        (triangleDegreeSum F a b c : ℝ) ≤ yConst * n + 300 := by
  refine ⟨G.comap e, edges_of_total _ ?_, ?_⟩
  · refine ht.trans_eq ?_
    symm
    exact Fintype.sum_equiv e _ _ fun u ↦ congrArg Nat.cast (degree_pull G e u)
  · intro a b c h
    unfold triangleDegreeSum
    rw [Nat.cast_add, Nat.cast_add]
    have he := hc (e a) (e b) (e c) h.1 h.2.1 h.2.2
    rw [← degree_pull G e a, ← degree_pull G e b, ← degree_pull G e c] at he
    exact he

/-- A butterfly at every order n ≥ 1,000 with strict edge surplus. -/
theorem upper_bound (n : ℕ) (hn : 1000 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      (n : ℝ)^2 / 4 < (G.edgeFinset.card : ℝ) ∧
      ∀ a b c, IsTriangle G a b c →
        (triangleDegreeSum G a b c : ℝ) ≤ yConst * n + 300 := by
  obtain ⟨a, p, x, w, k, d, H⟩ := rounded_exists n hn
  have card : Fintype.card (Blocks a p x w) = n := by
    simpa [Blocks, add_assoc] using H.count
  exact put_on_fin (butterfly a p x w k d) (Fintype.equivFinOfCardEq card).symm
    (H.total (by omega)) H.triangle

theorem upper_bound_eventually :
    ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
      (n : ℝ)^2 / 4 < (G.edgeFinset.card : ℝ) ∧
      ∀ a b c : Fin n, IsTriangle G a b c →
        (triangleDegreeSum G a b c : ℝ) ≤ yConst * n + 300 :=
  ⟨1000, upper_bound⟩

end
end Erdos1033
