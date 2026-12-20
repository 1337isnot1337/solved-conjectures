import Conjectures.UlamMomentProduct

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {S X I : Type} [Fintype S] [Fintype X] [Fintype I]

omit [Fintype S] [Fintype I] in
theorem overlap_eq (h : S → I → X → ℝ) (s t : S) (i : I) :
    overlap h s t i = (∑ x, h s i x) * ∑ y, h t i y := by
  rw [overlap, Finset.sum_mul]
  exact sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm

theorem total_sq (a : S → ℝ) (h : S → I → X → ℝ) :
    (Total a h)^2 = ∑ s, ∑ t, (a s * a t) * ∏ i, overlap h s t i := by
  rw [Total, sq, Finset.sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [overlap_eq, prod_mul_distrib]
  ring

variable [DecidableEq I]

theorem marginal_sq (a : S → ℝ) (h : S → I → X → ℝ) (i : I) :
    ∑ x, (Marginal a h i x)^2 =
      ∑ s, ∑ t, (a s * a t) * (∏ j ∈ univ.erase i, overlap h s t j) * diagonal h s t i := by
  simp only [Marginal, sq, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [diagonal, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [overlap_eq, prod_mul_distrib]
  ring

end
end Ulam.Moment
