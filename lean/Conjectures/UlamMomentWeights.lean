import Conjectures.PCFProb
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {Y X I Ω : Type} {S U : Finset Y} {P : Y → (I → X) → Prop}
  {f : Y → I → X} {c C : ℝ}

variable [Fintype I] [Fintype X]

/-- A single total square bound controls the mass of all forbidden rows. -/
theorem selected_sq (B : I → Finset X) (W : I → X → ℝ) {d : ℕ}
    (size : ∀ i, (B i).card ≤ d) :
    (∑ i, ∑ u ∈ B i, W i u)^2 ≤ (Fintype.card I:ℝ) * d * ∑ i, ∑ u, W i u ^ 2 := by
  have c (i : I) : (∑ u ∈ B i, W i u)^2 ≤ (d:ℝ) * ∑ u, W i u ^ 2 := by
    have a := sum_mul_sq_le_sq_mul_sq (B i) (fun _ => (1:ℝ)) (W i)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at a
    exact a.trans (mul_le_mul (Nat.cast_le.mpr (size i))
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  have b := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun i => ∑ u ∈ B i, W i u)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ] at b
  rw [mul_assoc,Finset.mul_sum]
  exact b.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => c i) (Nat.cast_nonneg _))

theorem rejection (h : 0 < c) (B : I → Finset X) (W : I → X → ℝ) {d : ℕ}
    (size : ∀ i, (B i).card ≤ d) {t : ℝ} (low : t ≤ ∑ i, ∑ u ∈ B i, W i u) :
    4*c*t ≤ c^2 + 4*Fintype.card I*d * ∑ i, ∑ u, W i u ^ 2 := by
  have b := selected_sq B W size
  linarith only [b,mul_le_mul_of_nonneg_left low h.le,
    sq_nonneg (c-2*(∑ i, ∑ u ∈ B i, W i u))]
end
end Ulam.Moment
