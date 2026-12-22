import Conjectures.CliqueFreePackingSharpGrowth

/-! Convert the exponential growth estimate to a uniform weight cap.
Each resource has survival at least 1/U through the stopping time. -/

namespace CliqueFreePacking.Sharp
open Real Drift Iteration
noncomputable section

namespace Level
variable {C η α d r X U μ θ p w n : ℝ} {B k T t : ℕ}
    (s : Level C η α B d r X U μ θ k)
include s

theorem one : 1 ≤ U := s.log_one.trans s.multiplier

theorem log_bound : log U ≤ η*r := by
  have hu := zero_lt_one.trans_le s.one
  have h := log_le_log s.scale.weight s.cap_le
  rw [s.weight,log_rpow s.degree,s.log_eq,log_zpow] at h
  push_cast at h
  linarith only [h,log_nonneg s.one]

theorem k_bound : d ≤ (k:ℝ)*U := by
  have h := (div_le_iff₀ s.log_positive).mp s.order_lo
  exact (le_mul_of_one_le_left s.degree.le s.main.le).trans
    (h.trans (mul_le_mul_of_nonneg_left s.multiplier (Nat.cast_nonneg k)))

theorem log_k : r ≤ log k + log U := by
  have hm := log_le_log s.degree s.k_bound
  rwa [s.log_eq,log_mul s.order_pos.ne' (zero_lt_one.trans_le s.one).ne'] at hm

theorem room_for_weight :
    exp ((1-4*η)*r) ≤ k*(U⁻¹*U⁻¹*μ) := by
  have hu := zero_lt_one.trans_le s.one
  have hk := s.order_pos
  have hm := s.scale.weight
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,
    log_mul hk.ne' (by positivity),log_mul (by positivity) hm.ne',
    log_mul (by positivity) (by positivity),log_inv,s.weight,log_rpow s.degree,s.log_eq]
  linarith only [s.log_k,s.log_bound]

theorem size_room : 1 ≤ k*μ := by
  have hk := s.order_pos
  have hm := s.scale.weight
  rw [← log_le_log_iff zero_lt_one (by positivity),Real.log_one,log_mul hk.ne' hm.ne',
    s.weight,log_rpow s.degree,s.log_eq]
  linarith only [s.log_k,s.log_bound,s.log_positive,
    mul_le_mul_of_nonneg_right s.small s.log_positive.le]

theorem survival_lower (c : Clock X r θ T) (ht : t ≤ T) :
    U⁻¹ ≤ survival θ t := by
  have h2 : 2 ≤ r := by linarith only [s.log_pos]
  have hB : 5 ≤ B := by have := s.toConstants.exponent;omega
  have hl : r^4*2 ≤ U :=
    (mul_le_mul_of_nonneg_left h2 (pow_nonneg s.log_positive.le 4)).trans
      (by rw [s.top,← pow_succ];exact pow_le_pow_right₀ s.log_one hB)
  have hp := s.log_positive
  rw [← one_div]
  refine (one_div_le_one_div_of_le (by positivity) hl).trans ?_
  rw [show (1:ℝ)/(r^4*2) = 1/r^4/2 by ring]
  exact c.bounds.1.trans (pow_le_pow_of_le_one (by linarith only [s.rate_bound])
    (sub_le_self _ s.rate.le) ht)

theorem weight_bound (c : Clock X r θ T)
    (h : Controlled k p U η ((1+η)*(d/k)) w n) (hp : 0 ≤ p)
    (hn : n+1 ≤ (design d r X η α θ k).K) :
    w ≤ U⁻¹*U⁻¹*μ := by
  have hn' := mul_le_mul_of_nonneg_right
    (show n ≤ (design d r X η α θ k).K-1 by linarith) (log_nonneg s.one)
  have hc : 0 ≤ cost η ((1+η)*(d/k)) :=
    mul_nonneg (div_nonneg (add_nonneg zero_le_one s.pos.le) s.toConstants.rem.le)
      s.load_positive.le
  have h1 := mul_le_of_le_one_right hc (sub_le_self _ hp)
  apply le_of_mul_le_mul_left _ s.order_pos
  refine h.trans ((exp_le_exp.mpr ?_).trans s.room_for_weight)
  unfold cost at *
  linarith only [hn',s.counter_cost c,h1,s.growth]

theorem normalized (c : Clock X r θ T) {x y z : ℝ}
    (h : Controlled k p U η ((1+η)*(d/k)) (y*z*x) n) (hp : 0 ≤ p)
    (hn : n+1 ≤ (design d r X η α θ k).K) (hy : U⁻¹ ≤ y) (hz : U⁻¹ ≤ z) :
    x ≤ μ := by
  have hu := inv_pos.mpr (zero_lt_one.trans_le s.one)
  apply le_of_mul_le_mul_left _ (mul_pos (hu.trans_le hy) (hu.trans_le hz))
  exact (s.weight_bound c h hp hn).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hy hz hu.le (hu.le.trans hy)) s.scale.weight.le)

end Level
end
end CliqueFreePacking.Sharp
