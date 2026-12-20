import Conjectures.FourierListBasic

namespace FourierDim.Hidden
open Real Filter
noncomputable section

structure Scale (s C : ℝ) : Prop where
  one : 1 ≤ s
  log_lo : 8000 ≤ log s
  absorb : max 2 C ≤ s^(0.00025:ℝ)

theorem eventually_scale (C : ℝ) : ∀ᶠ n : ℕ in atTop, Scale n C := by
  have e := (tendsto_rpow_atTop (show (0:ℝ) < 0.00025 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 8000,
    e.eventually_ge_atTop (max 2 C)] with n hn hl hc
  exact ⟨by exact_mod_cast hn,hl,hc⟩

variable {s C q p x : ℝ}

theorem Scale.pos (h : Scale s C) : 0 < s := zero_lt_one.trans_le h.one

theorem Scale.reduce (h : Scale s C) (hq : s^(0.495:ℝ) ≤ q)
    (hp : p ≤ C*s^(-0.506:ℝ)) : s*p/q ≤ s^(-0.00075:ℝ) := by
  have hs := h.pos
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hcp := mul_le_mul_of_nonneg_right ((le_max_right 2 C).trans h.absorb)
    (show 0 ≤ s^(-0.506:ℝ) by positivity)
  refine (div_le_iff₀ hq').mpr ((mul_le_mul_of_nonneg_left (hp.trans hcp) hs.le).trans ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_left hq (by positivity))
  rw [← rpow_add hs,← rpow_add hs]
  conv_lhs => lhs; rw [← rpow_one s]
  rw [← rpow_add hs]
  norm_num

theorem Scale.twice (h : Scale s C) : 2*s^(-0.0005:ℝ) ≤ s^(-0.00025:ℝ) := by
  have hs := h.pos
  refine (mul_le_mul_of_nonneg_right ((le_max_left 2 C).trans h.absorb)
    (show 0 ≤ s^(-0.0005:ℝ) by positivity)).trans ?_
  rw [← rpow_add hs]
  norm_num

end
end FourierDim.Hidden
