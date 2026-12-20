import Conjectures.FourierVariationPinsker
import Conjectures.FourierInfoIdentity

/-! A pair of independent inputs to the same observation channel.
The mean square distance between the observation laws is bounded by
four times the mutual information. -/

namespace FourierDim.Info
open Finset
noncomputable section

variable {X O : Type} [Fintype X] [Fintype O] {p : X → ℝ} {v : X → O → ℝ}

theorem tv_mi (hp : Law p) (hv : ∀ i, Law (v i)) :
    ∑ i, p i * (tv (v i) (mix p v))^2 ≤ mi p v := by
  apply sum_le_sum
  intro i _
  rcases (hp.nn i).eq_or_lt with e | pos
  · simp [← e]
  exact mul_le_mul_of_nonneg_left
    (pinsker (hv i) (hp.mix_law hv) (fun _ => mix_pos hp hv pos)) pos.le

private theorem dissipation (hp : Law p) (f : X → ℝ) :
    ∑ i, p i * ∑ j, p j * (2*f i + 2*f j) = 4 * ∑ i, p i * f i := by
  simp only [mul_add,sum_add_distrib,← sum_mul,hp.mass,one_mul,
    mul_left_comm (p _) (2:ℝ),← mul_sum]
  ring

theorem independent_tv_sq (hp : Law p) (hv : ∀ i, Law (v i)) :
    ∑ i, p i * ∑ j, p j * (tv (v i) (v j))^2 ≤ 4 * mi p v := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tv_mi hp hv) (show (0:ℝ) ≤ 4 by norm_num))
  rw [← dissipation hp (fun i => (tv (v i) (mix p v))^2)]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp.nn j)) (hp.nn i)
  have h := tv_triangle (v i) (mix p v) (v j)
  rw [tv_symm (mix p v)] at h
  exact (pow_le_pow_left₀ (tv_nonneg _ _) h 2).trans (by
    nlinarith only [sq_nonneg (tv (v i) (mix p v) - tv (v j) (mix p v))])

end
end FourierDim.Info
