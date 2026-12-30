import Conjectures.FaithfulUniversalGraphs.Basic
import Conjectures.PathwidthFourBlowups.Separator

/-!
# A balanced separation

`exists_separation`: a graph with `n` vertices and without a `K_t` minor is the union of two induced subgraphs with at
most `(t + 1)² √n` common vertices, such that at most `2 n / 3` vertices are in only one of them, for each of them.
It follows from the separator theorem of Alon, Seymour and Thomas.
-/

namespace FaithfulUniversalGraphs

open Finset SimpleGraph
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t : ℕ}

/-- If all components of `G - S` have at most half of the vertices, then they can be put into two groups with at
most two thirds of the vertices each. -/
lemma exists_groups {S : Finset V}
    (hS : ∀ K ⊆ univ \ S, Conn G (K : Set V) → 2 * K.card ≤ Fintype.card V) :
    ∃ X ⊆ univ \ S, (∀ x ∈ X, ∀ y ∈ univ \ S, G.Adj x y → y ∈ X) ∧ 3 * X.card ≤ 2 * Fintype.card V ∧
      3 * ((univ \ S) \ X).card ≤ 2 * Fintype.card V := by
  let 𝓧 := (univ \ S).powerset.filter fun X =>
    (∀ x ∈ X, ∀ y ∈ univ \ S, G.Adj x y → y ∈ X) ∧ 3 * X.card ≤ 2 * Fintype.card V
  have hmem : ∀ {X}, X ∈ 𝓧 ↔ X ⊆ univ \ S ∧ (∀ x ∈ X, ∀ y ∈ univ \ S, G.Adj x y → y ∈ X) ∧
      3 * X.card ≤ 2 * Fintype.card V := by simp [𝓧]
  obtain ⟨X, hX, hmax⟩ := exists_max_image 𝓧 card ⟨∅, hmem.2 (by simp)⟩
  obtain ⟨h1, h2, h3⟩ := hmem.1 hX
  refine ⟨X, h1, h2, h3, ?_⟩
  by_contra! hY
  obtain ⟨y, hy⟩ : ((univ \ S) \ X).Nonempty := card_pos.1 (by omega)
  obtain ⟨hyS, hyX⟩ := mem_sdiff.1 hy
  obtain ⟨K, hK1, hK2, hK3, hK4⟩ := exists_compF (G := G) (S := univ \ S) (K := {y})
    (by rw [coe_singleton]; exact conn_singleton y) (singleton_subset_iff.2 hyS)
  have hyK := hK1 (mem_singleton_self y)
  have h4 := hS K hK2 hK3
  have h5 : X.card + ((univ \ S) \ X).card ≤ Fintype.card V := by
    rw [← card_union_of_disjoint disjoint_sdiff]; exact card_le_univ _
  -- the component is a member of the family, and so is its union with `X`, if it is small
  have h6 := hmax K (hmem.2 ⟨hK2, hK4, by omega⟩)
  by_cases h7 : 3 * (X ∪ K).card ≤ 2 * Fintype.card V
  · have h8 := hmax (X ∪ K) (hmem.2 ⟨union_subset h1 hK2, fun x hx z hz hxz => ?_, h7⟩)
    · have h9 : X ⊂ X ∪ K := ssubset_iff_subset_not_subset.2
        ⟨subset_union_left, fun h => hyX (h (mem_union_right _ hyK))⟩
      exact absurd (card_lt_card h9) (not_lt.2 h8)
    · rcases mem_union.1 hx with h | h
      exacts [mem_union_left _ (h2 x h z hz hxz), mem_union_right _ (hK4 x h z hz hxz)]
  · have := card_union_le X K
    omega

/-- **A balanced separation.** -/
theorem exists_separation (hG : NoMinor t G) (h0 : 0 < Fintype.card V) :
    ∃ A B : Finset V, A ∪ B = univ ∧ (∀ x ∈ A, x ∉ B → ∀ y ∈ B, y ∉ A → ¬ G.Adj x y) ∧
      ((A ∩ B).card : ℝ) ≤ (t + 1) ^ 2 * √(Fintype.card V) ∧
      3 * (A \ B).card ≤ 2 * Fintype.card V ∧ 3 * (B \ A).card ≤ 2 * Fintype.card V := by
  have h1 : (0 : ℝ) < √(Fintype.card V) := Real.sqrt_pos.2 (by exact_mod_cast h0)
  obtain ⟨S, -, hS, hK⟩ := exists_separator_half hG (ω := fun _ => (√(Fintype.card V))⁻¹)
    (fun _ => (inv_pos.2 h1).le) univ univ (by
      rw [sum_const, card_univ, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact mul_inv_le_one)
  rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ h1] at hS
  obtain ⟨X, hX1, hX2, hX3, hX4⟩ := exists_groups (G := G) (S := S) fun K h h' => by
    simpa using hK K h h'
  have hXS : ∀ x ∈ X, x ∉ S := fun x hx => (mem_sdiff.1 (hX1 hx)).2
  have e1 : (X ∪ S) ∩ ((univ \ S) \ X ∪ S) = S := by
    ext x; simp only [mem_inter, mem_union, mem_sdiff, mem_univ, true_and]; tauto
  have e2 : (X ∪ S) \ ((univ \ S) \ X ∪ S) ⊆ X := fun x hx => by
    simp only [mem_union, mem_sdiff, mem_univ, true_and] at hx; tauto
  have e3 : ((univ \ S) \ X ∪ S) \ (X ∪ S) ⊆ (univ \ S) \ X := fun x hx => by
    simp only [mem_union, mem_sdiff, mem_univ, true_and] at hx ⊢; tauto
  refine ⟨X ∪ S, (univ \ S) \ X ∪ S, ?_, ?_, by rwa [e1], ?_, ?_⟩
  · ext x; simp only [mem_union, mem_sdiff, mem_univ, true_and, iff_true]; tauto
  · intro x hx hx' y hy hy' hxy
    have h2 := e2 (mem_sdiff.2 ⟨hx, hx'⟩)
    have h3 := mem_sdiff.1 (e3 (mem_sdiff.2 ⟨hy, hy'⟩))
    exact h3.2 (hX2 x h2 y h3.1 hxy)
  · exact (Nat.mul_le_mul_left 3 (card_le_card e2)).trans hX3
  · exact (Nat.mul_le_mul_left 3 (card_le_card e3)).trans hX4

end FaithfulUniversalGraphs
