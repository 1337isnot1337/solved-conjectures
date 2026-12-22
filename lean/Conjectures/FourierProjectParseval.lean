import Conjectures.FourierProjectSpace

/-! Second moment of a single restricted coefficient, over all answers. -/

namespace FourierDim.Project
open Finset
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype (Input G)]

theorem term_orthogonal (f : G → ℝ) {a b : G} (h : a ≠ b) :
    ∑ x : Input G, twist f x a * twist f x b = 0 := by
  have term (x) : twist f x a * twist f x b = f a * f b * (sign x a * sign x b) :=
    mul_mul_mul_comm _ _ _ _
  simp only [term,← mul_sum,orthogonal h,mul_zero]

theorem parseval (f : G → ℝ) (T : Finset G) :
    ∑ x : Input G, (∑ a ∈ T, twist f x a)^2 =
      (Fintype.card (Input G):ℝ) * ∑ a ∈ T, (f a)^2 := by
  have row (a : G) (ha : a ∈ T) :
      (∑ x, twist f x a * ∑ b ∈ T, twist f x b) =
        (Fintype.card (Input G):ℝ) * (f a)^2 := by
    simp only [mul_sum]
    rw [sum_comm,sum_eq_single_of_mem a ha]
    · simp [← sq,twist_square]
    · intro b _ hba
      exact term_orthogonal f hba.symm
  rw [mul_sum]
  simp only [sq (∑ _ ∈ T, _),sum_mul]
  rw [sum_comm]
  exact sum_congr rfl row

end
end FourierDim.Project
