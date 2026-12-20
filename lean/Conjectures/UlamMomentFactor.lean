import Conjectures.UlamMomentSum

namespace Ulam.Moment
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n r K : ℕ} {U V W β D : ℝ}

/-- For every nonempty pattern, either a copied edge saves a row
probability, or at least one other factor can be enlarged. -/
theorem reduce_pattern (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : 0 ≤ W)
    (big : 1 ≤ D) (rare : β*D ≤ 1) (p : Pattern r) :
    D*((if 0 < copies p ∧ crosses p = 0 then β else 1)*weight U V W p) ≤
      weight U (D*V) (D*W) p + (if p = blank r then D else 0) := by
  by_cases z : p = blank r
  · subst p
    have q : copies (blank r) = 0 := by simp [copies, show copied (blank r) = fun _ => False by funext; simp [copied,blank]]
    have a : singles (blank r) = 0 := by simp [singles, show single (blank r) = fun _ => False by funext; simp [single,blank]]
    have b : crosses (blank r) = 0 := by simp [crosses, show crossed (blank r) = fun _ => False by funext; simp [crossed,blank]]
    simp [weight,q,a,b]
  rw [magnify,ite_eq_right z,add_zero,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (weight_nn hu hv hw p)
  split
  · rw [mul_comm]
    exact rare.trans (one_le_pow₀ big)
  next e =>
    rw [mul_one]
    have a := nonblank p z
    exact le_self_pow₀ big (by omega)

theorem control (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : 0 ≤ W)
    (big : 1 ≤ D) (rare : β*D ≤ 1)
    (low : 2*r*(D*V) + (r:ℝ)^2*(D*W) ≤ 1) (high : (2+r*U)^r ≤ D) :
    H₀ r U V W ≤ D ∧ H₁ r U V W β ≤ 4 := by
  have dp : 0 < D := zero_lt_one.trans_le big
  have b : H₀ r U (D*V) (D*W) ≤ D := by
    refine (all_patterns _ hu (by positivity) (by positivity)).trans (le_trans ?_ high)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  constructor
  · refine le_trans ?_ b
    unfold H₀
    refine sum_le_sum fun p _ => ?_
    rw [magnify]
    exact le_mul_of_one_le_left (weight_nn hu hv hw p) (one_le_pow₀ big)
  apply le_of_mul_le_mul_left _ dp
  let S := univ.filter (Proper (r:=r))
  calc
    _ ≤ ∑ p ∈ S, (weight U (D*V) (D*W) p + (if p = blank r then D else 0)) := by
      unfold H₁
      rw [mul_sum]
      exact sum_le_sum fun p _ => reduce_pattern hu hv hw big rare p
    _ ≤ H₀ r U (D*V) (D*W) + D := by
      rw [sum_add_distrib]
      refine add_le_add le_rfl ?_
      rw [sum_ite_eq']
      split <;> linarith
    _ ≤ _ := by linarith

end
end Ulam.Moment
