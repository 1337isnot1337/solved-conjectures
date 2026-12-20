import Conjectures.EightCyclePlanePowers

/-! A small positive exponent absorbs both polynomial costs in the
logarithm of the field order. -/

namespace EightCycle.Plane
open Finset Filter
open scoped Classical
noncomputable section

open Real

theorem log_cost {C α : ℝ} (hc : 0 < C) (ht : α < 1/3) (hp : 0 < gap α) :
    ∃ K : ℝ, 0 < K ∧ ∀ {k : ℕ} {n : ℝ}, 1 ≤ n → (3:ℝ)^k ≤ 3*(scale C*n^α) →
      16*(80*(k:ℝ))^2 + (80*(k:ℝ))^4 ≤ K*n^gap α := by
  let a := (3:ℝ)^(gap α/4)
  have ha : 1 < a := one_lt_rpow (by norm_num) (by positivity : 0 < gap α/4)
  have hs := zero_lt_one.trans_le (scale_ge hc)
  let B := (3*scale C)^gap α / (a-1)^4
  have hB : 0 < B := by unfold B; positivity
  refine ⟨16*80^2*(1+B)+80^4*B,by positivity,?_⟩
  intro k n hn upper
  have pn : 0 < n := zero_lt_one.trans_le hn
  have fit : (3:ℝ)^k ≤ 3*scale C*n := by
    rw [mul_assoc]
    apply upper.trans
    have h := rpow_le_rpow_of_exponent_le hn (show α ≤ 1 by linarith)
    rw [rpow_one] at h
    gcongr
  have power : (a^k)^4 = ((3:ℝ)^k)^gap α := by
    unfold a
    rw [← rpow_mul_natCast (show 0 ≤ (3:ℝ) by norm_num),← rpow_mul_natCast (by norm_num),
      ← rpow_natCast_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have P : (k:ℝ)^4 ≤ B*n^gap α := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.cast_le_pow_div_sub ha k) 4).trans ?_
    rw [div_pow,power]
    refine (div_le_div_of_nonneg_right (rpow_le_rpow (by positivity) fit hp.le)
      (by positivity)).trans_eq ?_
    rw [mul_rpow (by positivity) pn.le]
    unfold B
    ring
  have sq : (k:ℝ)^2 ≤ 1+(k:ℝ)^4 := by nlinarith [sq_nonneg ((k:ℝ)^2-1)]
  have h := one_le_rpow hn hp.le
  linarith only [sq,P,h]

end
end EightCycle.Plane
