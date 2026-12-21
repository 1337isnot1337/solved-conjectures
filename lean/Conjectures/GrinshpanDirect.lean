import Conjectures.GrinshpanGrouped

namespace Grinshpan.Flow
open Finset
noncomputable section

variable {a : Parameters} {r z v : ℕ → ℂ} {t : ℕ → ℝ} {l : ℂ} {m : ℕ}

variable {p j : ℕ} {B A : ℂ} {c e : PowerSeries ℂ} {u : ℕ → ℂ}

theorem tail_nn (hp : 3 ≤ p) (j : ℕ) : 0 ≤ (Scalar.tailBound p j : ℝ) := by
  have h3 : (3:ℚ) ≤ p := by exact_mod_cast hp
  have h0 : 0 < 2*(p:ℚ)-3 := by linarith
  have h1 : 0 < 2*(j:ℚ)+2*p-3 := by linarith [show 0 ≤ (j:ℚ) by positivity]
  unfold Scalar.tailBound
  positivity

theorem common_nn (hp : 3 ≤ p) (j : ℕ) : 0 ≤ commonWeight p j := by
  have h3 : (3:ℚ) ≤ p := by exact_mod_cast hp
  have h0 : 0 < 2*(p:ℚ)-3 := by linarith
  unfold commonWeight Scalar.zeroBound
  split <;> positivity

theorem cauchy_pair {x w T E : ℝ} (hT : 0 ≤ T) (hE : 0 ≤ E) (hw : w^2 ≤ T*E) :
    (x+w)^2 ≤ (1+T/3)*(x^2+3*E) := by
  rcases hT.eq_or_lt with h|h
  · subst T
    have : w = 0 := by nlinarith
    subst w
    nlinarith
  apply le_of_mul_le_mul_left _ h
  nlinarith only [sq_nonneg (T*x-3*w),mul_nonneg (show 0 ≤ T+3 by linarith)
    (sub_nonneg.mpr hw)]

theorem pair_loss (hp : 3 ≤ p) (hs : Source p l B A) (hA : ‖A‖ ≤ 1)
    {w : ℝ} (hw : w^2 ≤ (Scalar.tailBound p j : ℝ) * (1 - ‖A‖^2)) :
    (‖B‖ * (‖l-A‖+w))^2 ≤ lossWeight p j * deficit B := by
  have ht := tail_nn hp j
  have he : 0 ≤ 1 - ‖A‖ ^ 2 := by nlinarith [norm_nonneg A]
  have hx := cauchy_pair (x:=‖l-A‖) ht he hw
  have hu := mul_le_mul_of_nonneg_left hs.2 (by positivity :
    0 ≤ 1+(Scalar.tailBound p j : ℝ)/3)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans ?_
  rw [mul_left_comm,lossWeight,mul_assoc (1+_)]
  exact hu

end
end Grinshpan.Flow
