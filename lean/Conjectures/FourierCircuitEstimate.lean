import Conjectures.FourierCircuitSize

namespace FourierDim.Circuits
open Filter Real Finset
open scoped Classical

/-- The sampling exponent is 0.06 − 7 ⋅ 0.008 = 0.004. -/
theorem sample_small : ∀ᶠ s : ℝ in atTop,
    s^(0.50725:ℝ)*exp (-(s^(0.06:ℝ)*(s^(-0.008:ℝ))^7)) ≤ 1/2 := by
  have lim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0.50725/0.004) 1
    (by norm_num)).comp (tendsto_rpow_atTop (show (0:ℝ) < 0.004 by norm_num))
  filter_upwards [eventually_gt_atTop 0,lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with s pos small
  simp only [Function.comp,neg_mul,one_mul] at small
  rw [← rpow_mul pos.le,show (0.004:ℝ)*(0.50725/0.004) = 0.50725 by norm_num] at small
  rw [← rpow_mul_natCast pos.le,← rpow_add pos,
    show (0.06:ℝ)+(-0.008)*(7:ℕ) = 0.004 by norm_num]
  exact small.le

theorem rare_four {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G]
    {s : ℝ} {L : Finset G} (rare : Rare L (s^(0.06:ℝ))) (nz : 0 ∉ L)
    (size : (L.card:ℝ) ≤ s^(0.50725:ℝ)) (one : 1 ≤ s)
    (big : (7:ℝ)^7 ≤ s^(0.06825:ℝ)) :
    (((L.powersetCard 4).filter (BadFour L)).card:ℝ) ≤ s^(1.95:ℝ) := by
  have pos : 0 < s := zero_lt_one.trans_le one
  refine (rare.bad_bound nz (one_le_rpow one (by norm_num))).trans ?_
  calc
    _ ≤ (s^(0.50725:ℝ))^3 * ((7*s^(0.06:ℝ))^6 * 7) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) size _) (by positivity)
    _ = (s^(0.50725:ℝ))^3 * (s^(0.06:ℝ))^6 * 7^7 := by ring
    _ ≤ (s^(0.50725:ℝ))^3 * (s^(0.06:ℝ))^6 * s^(0.06825:ℝ) :=
      mul_le_mul_of_nonneg_left big (by positivity)
    _ = s^(1.95:ℝ) := by
      rw [← rpow_mul_natCast pos.le,← rpow_mul_natCast pos.le,← rpow_add pos,← rpow_add pos]
      norm_num

end FourierDim.Circuits
