import Mathlib

open scoped Classical

theorem Prove2MePermutationExpander.linear_symmetric_set (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ G : Subgroup (Equiv.Perm (Fin n)),
      ∃ S : Finset G, S.Nonempty ∧ S.card ≤ C * n ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
        ∀ f : G → ℝ, (∑ x, f x) = 0 →
          (∑ x : G, ((∑ s ∈ S, f (x * s)) / S.card)^2) ≤ ε^2 * ∑ x, (f x)^2 := by sorry
