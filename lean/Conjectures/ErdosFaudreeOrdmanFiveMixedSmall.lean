import Conjectures.ErdosFaudreeOrdmanFiveMixedProfile

/-! For a low penalty below 1/6, the part of the low score paid by
the negative edge costs less than 1.53 times that edge. Inequality
(7), after clearing the positive denominator, pays the remainder. -/

namespace ErdosFaudreeOrdmanRectangle.Five.Mixed
noncomputable section

theorem small_bound {h k p n e U V D : ℝ} (hh : 1/6 ≤ h) (hk : 0 ≤ k)
    (hp : 0 ≤ p) (hn : 0 ≤ n) (he : 0 ≤ e) (hu : 0 ≤ U) (hu' : U ≤ 2)
    (hv : 0 ≤ V) (hd : 0 ≤ D) (pp : p^2 ≤ h*k) (low : p ≤ n + Real.sqrt (k*e))
    (budget : U * ((42:ℝ)/1000)^2 * e ≤ D^2 * V * h * (3/10 - (42/1000)^2)) :
    Real.sqrt U * Real.sqrt ((42/1000)^2*p^2/(3/10*h)) ≤
      153/100*n + D*(Real.sqrt V * Real.sqrt (k - (42/1000)^2*p^2/(3/10*h))) := by
  have hh' : 0 < h := by linarith only [hh]
  let t := Real.sqrt (U * (42/1000)^2 / (3/10*h))
  have th : t ≤ 153/100 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,(div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith only [hh,hu']
  have te : Real.sqrt U * Real.sqrt ((42/1000)^2*p^2/(3/10*h)) = t*p := by
    dsimp only [t]
    rw [← Real.sqrt_mul hu,show U*((42/1000)^2*p^2/(3/10*h)) =
      U*(42/1000)^2/(3/10*h)*p^2 by ring,Real.sqrt_mul (by positivity),Real.sqrt_sq hp]
  have kl : 0 ≤ k - (42/1000)^2*p^2/(3/10*h) := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith only [pp,mul_nonneg hh'.le hk]
  have cost : t * Real.sqrt (k*e) ≤ D*(Real.sqrt V *
      Real.sqrt (k - (42/1000)^2*p^2/(3/10*h))) := by
    apply le_of_sq_le_sq _ (by positivity)
    dsimp only [t]
    rw [mul_pow,mul_pow,mul_pow (Real.sqrt V),Real.sq_sqrt (by positivity),
      Real.sq_sqrt (mul_nonneg hk he),Real.sq_sqrt hv,Real.sq_sqrt kl]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right budget hk,
      mul_le_mul_of_nonneg_left pp (show 0 ≤ D^2*V by positivity)]
  rw [te]
  calc
    _ ≤ t*(n + Real.sqrt (k*e)) := mul_le_mul_of_nonneg_left low (Real.sqrt_nonneg _)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right th hn) cost

end
end ErdosFaudreeOrdmanRectangle.Five.Mixed
