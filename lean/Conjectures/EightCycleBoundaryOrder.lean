import Conjectures.EightCycleRatio

/-! Choose the largest fitting integral scale, including any
prescribed lower threshold on the scale. -/

namespace EightCycle.Boundary
open Finset Filter
open scoped Classical
noncomputable section

open Real

theorem choose_order (T : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ t : ℕ,
    T ≤ t ∧ 0 < t ∧ 4*t^192 ≤ n ∧ n ≤ 4*(2*t)^192 := by
  filter_upwards [eventually_ge_atTop (4*(T+1)^192)] with n hn
  have ex : ∃ u : ℕ, n < 4*u^192 := by
    have h : n+1 ≤ (n+1)^192 := Nat.le_self_pow (by decide) _
    exact ⟨n+1,by omega⟩
  have high := Nat.find_spec ex
  have large : T+1 < Nat.find ex := by
    by_contra! low
    exact (high.trans_le ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left low 192)).trans hn)).false
  obtain ⟨t,h⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by omega)
  rw [h] at high large
  have low := Nat.find_min ex (show t < Nat.find ex by omega)
  exact ⟨t,by omega,by omega,le_of_not_gt low,high.le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩

theorem cube_root_pow (n : ℕ) : ((n:ℝ)^((1:ℝ)/3))^3 = n := by
  rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem order_fit {t n : ℕ} (lo : 4*t^192 ≤ n) (hi : n ≤ 4*(2*t)^192) :
    (t:ℝ)^64 ≤ (n:ℝ)^((1:ℝ)/3) ∧ (n:ℝ)^((1:ℝ)/3) ≤ 4*2^64*(t:ℝ)^64 := by
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
    rw [cube_root_pow,← pow_mul]
    exact_mod_cast (show t^(64*3) ≤ n by change t^192 ≤ n; omega)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  rw [cube_root_pow,mul_assoc,← mul_pow,mul_pow,← pow_mul]
  exact_mod_cast hi.trans (Nat.mul_le_mul_right _ (show 4 ≤ 4^3 by decide))

end
end EightCycle.Boundary
