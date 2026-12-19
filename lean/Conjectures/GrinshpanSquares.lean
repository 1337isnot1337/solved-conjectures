import Conjectures.GrinshpanEnergy

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

/-- The weighted sum-of-squares condition at one index. A common positive
factor such as the central binomial coefficient can be absorbed into both
series. The terms in the sum are ordered by i+j=m. -/
def Squares (f : PowerSeries ℂ) (F : PowerSeries ℝ) (m : ℕ) :=
  ∃ r : ℕ → ℂ, (∀ j, 0 ≤ coeff j F) ∧
    (∀ j, coeff j f = (coeff (R:=ℝ) j F : ℂ) * r j) ∧
    0 ≤ ∑ ij ∈ antidiagonal m,
      (ij.1+1 : ℝ) * coeff ij.2 F * (1 - ‖r ij.2‖^2)

theorem Squares.linear (h : Squares f F m) :
    0 ≤ coeff m (kernel * (F-moduli f)) := by
  obtain ⟨r,hF,hf,hr⟩ := h
  rw [coeff_mul]
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 2)
  rw [mul_sum]
  refine hr.trans (sum_le_sum fun ij _ => ?_)
  rw [kernel_coeff,map_sub,moduli,coeff_mk,hf,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (hF _)]
  have hv := mul_nonneg (show (0:ℝ) ≤ ij.1+1 by positivity) (hF ij.2)
  nlinarith [mul_nonneg hv (sq_nonneg (1-‖r ij.2‖))]

theorem energy (h : ∀ m, Squares f F m) : Energy f F :=
  fun m => (h m).linear

theorem single_term (hu : Major u kernel) (h : ∀ i ≤ m, Squares f F i) :
    Local (u * f) (kernel * F) m := by
  intro i hi
  refine ((hu.mul (moduli_nn f)) i).trans ?_
  have ht := (h i hi).linear
  rwa [mul_sub,map_sub,sub_nonneg] at ht

end
end Grinshpan
