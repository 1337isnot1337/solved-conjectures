import Conjectures.EightCyclePlanePowers

/-! Both dimensions fit simultaneously for every large enough host
and every edge count under the prescribed upper bound. -/

namespace EightCycle.Plane
open Finset Filter
open scoped Classical
noncomputable section

open Real

structure Chosen (C α : ℝ) (n k j : ℕ) : Prop where
  large : 1 ≤ (n:ℝ)
  live : 0 < k
  fits : j ≤ k
  space : 4*(3^k)^4 ≤ n*3^j
  order : (3:ℝ)^k ≤ 3*(scale C*(n:ℝ)^α)
  fibers : (3:ℝ)^j ≤ 3*(factor C*(n:ℝ)^gap α)
  edges : ∀ m : ℕ, (m:ℝ) ≤ C*n*(n:ℝ)^α → 8*m ≤ n*3^k

theorem choose {C α : ℝ} (hc : 0 < C) (ha : 0 < α) (ht : α < 1/3) :
    ∀ᶠ n : ℕ in atTop, ∃ k j : ℕ, Chosen C α n k j := by
  have g0 : 0 ≤ gap α := le_max_left _ _
  filter_upwards [eventually_ge_atTop 1,Power.eventually_power
    (sub_pos.mpr (gap_lt ha ht)) (3*factor C)] with n hn cost
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  obtain ⟨k,hk,ks,kt⟩ := round (one_le_mul_of_one_le_of_one_le (scale_ge hc)
    (one_le_rpow hn' ha.le))
  obtain ⟨j,_,js,jt⟩ := round (one_le_mul_of_one_le_of_one_le (factor_ge C)
    (one_le_rpow hn' g0))
  have order : (3:ℝ)^j ≤ (3:ℝ)^k := by
    refine jt.trans (le_trans ?_ ks)
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right cost (by positivity)).trans ?_
    rw [← rpow_add pos,sub_add_cancel]
    exact le_mul_of_one_le_left (by positivity) (scale_ge hc)
  refine ⟨k,j,hn',hk,(pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 3)).mp order,
    by exact_mod_cast volume hn' kt js,kt,jt,?_⟩
  intro m hm
  have b : 8*(m:ℝ) ≤ n*(3:ℝ)^k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ks pos.le)
    unfold scale
    linarith only [hm,show 0 ≤ (n:ℝ)*(n:ℝ)^α by positivity]
  exact_mod_cast b

end
end EightCycle.Plane
