import Definitions.Def_Prove2MeSeparatedRealZeros

open Prove2MeSeparatedRealZeros

theorem Prove2MeSeparatedRealZeros.separated_divergence (n : ℕ) (hn : 2 ≤ n) :
    ∃ (F : (Fin n → ℂ) → ℂ) (E : Set (Fin n → ℝ)) (j : Fin n),
      DifferentiableOn ℂ F (tube n) ∧ (∀ z ∈ tube n, ‖F z‖ ≤ 1) ∧
      (∃ z ∈ tube n, F z ≠ 0) ∧
      (∀ x : Fin n → ℝ, (∀ i, 0 < x i) → (F (embed x)).im = 0) ∧
      (∀ x ∈ E, (∀ i, 0 < x i) ∧ (∀ i k, x i < 2 * x k) ∧
        (∀ i, i ≠ j → ∃ a : ℤ, x i = a) ∧ F (embed x) = 0) ∧
      (∀ x ∈ E, ∀ y ∈ E, x ≠ y → 1 ≤ dist x y) ∧
      ¬ Summable (fun x : E => (‖x.val‖ ^ n)⁻¹) := by sorry
