import Conjectures.GrinshpanEnergy

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

def diff (F : PowerSeries ℝ) := F-F*X

theorem first_diff (F : PowerSeries ℝ) : coeff 0 (diff F) = coeff 0 F := by
  rw [diff,map_sub,coeff_zero_mul_X,sub_zero]

theorem next_diff (F : PowerSeries ℝ) (m : ℕ) :
    coeff (m+1) (diff F) = coeff (m+1) F - coeff m F := by
  rw [diff,map_sub,coeff_succ_mul_X]

theorem convex_of_bounds (h0 : 0 ≤ coeff 0 F) (h1 : 2 * coeff 0 F ≤ coeff 1 F)
    (h : ∀ m, 2 * coeff (m+1) F ≤ coeff (m+2) F + coeff m F) :
    Convex F := by
  refine ⟨diff (diff F),?_,?_⟩
  · intro n
    obtain _|(_|m) := n
    · rwa [first_diff,first_diff]
    · rw [next_diff,first_diff,next_diff]
      linarith
    rw [next_diff,next_diff,next_diff]
    linarith [h m]
  have he : diff (diff F) = (1-X)^2 * F := by unfold diff; ring
  rw [he,kernel,← mul_assoc,← mul_pow,mk_one_mul_one_sub_eq_one,one_pow,one_mul]

end
end Grinshpan
