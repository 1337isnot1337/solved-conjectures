import Conjectures.FourierSignBasic
import Conjectures.FourierProjectLaw

/-! Normalized Walsh coefficients, their inversion and uniqueness. -/

namespace FourierDim.Project
open Finset
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [Fintype (Input G)]

def coeff (F : Input G → ℝ) (a : G) :=
  (∑ x, F x * sign x a) / Fintype.card (Input G)

theorem inversion (F : Input G → ℝ) : eval (coeff F) = F := by
  classical
  funext y
  have expand (a : G) :
      coeff F a * sign y a =
      (∑ x, F x * (sign x a * sign y a)) / Fintype.card (Input G) := by
    rw [coeff,div_mul_eq_mul_div,sum_mul]
    simp only [mul_assoc]
  simp only [eval,expand,div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,sum_comm]
  simp only [← mul_sum]
  rw [sum_eq_single_of_mem y (mem_univ _)]
  · simp only [sign_mul,sum_const,card_univ,nsmul_eq_mul,mul_one,input_card]
    exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  intro x _ h
  rw [dual_orthogonal h,mul_zero]

theorem recover (f : G → ℝ) : coeff (eval f) = f := by
  classical
  funext b
  simp only [coeff,eval,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_eq_single_of_mem b (mem_univ _)]
  · simp only [sign_mul,sum_const,card_univ,nsmul_eq_mul,mul_one,input_card]
    exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  intro a _ h
  rw [orthogonal h,mul_zero]

end
end FourierDim.Project
