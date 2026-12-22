import Conjectures.UlamOddPivot
import Conjectures.UlamPotential

/-! Normalize both the edge count and the potential by the same scale ratio x. The sixth root u is the variable used by the partition potential. -/

namespace Ulam.Odd
open Finset Filter
open scoped Classical
noncomputable section

open Real

variable {n m d : ℕ}

theorem scaled (hn : 1 < (n:ℝ)) (hm : 0 < m) (d : ℕ) :
    ∃ x u : ℝ, 0 < x ∧ 0 < u ∧ u^6 = x^(d+1) ∧
      need m (pivot d n) (rate d n) =
        scale d n m*log n * (x^d*max u u⁻¹) ∧
      (m:ℝ)^2/(n:ℝ)^(arity d) = scale d n m*log n * x^(arity d) ∧
      n*log n/scale d n m^(arity d) = (x⁻¹)^(arity d) := by
  have nn : 0 < n := by exact_mod_cast (zero_lt_one.trans hn)
  have hl := log_pos hn
  have pt := scale_pos nn hm d
  have pr := root_pos hn d
  obtain ⟨pm,pf⟩ := amounts hn d
  let x := scale d n m / root d n
  let u := ((m:ℝ)/pivot d n)^(1/6:ℝ)
  have px : 0 < x := by unfold x; positivity
  have pu : 0 < u := by unfold u; positivity
  have t : x*root d n = scale d n m := div_mul_cancel₀ _ pr.ne'
  have p : x^(d+1) * pivot d n = (m:ℝ) := by
    rw [pivot,mul_left_comm,← mul_pow,t,scale_pow nn]
  have power : scale d n m^(arity d) = x^(arity d)*(n*log n) := by
    rw [← t,mul_pow,root_pow hn]
  refine ⟨x,u,px,pu,?_,?_,?_,?_⟩
  · rw [← eq_div_iff pm.ne'] at p
    rw [p]
    unfold u
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  · have id : (m:ℝ)/rate d n = scale d n m*log n*x^d := by
      rw [div_eq_iff pf.ne',← t]
      rw [pivot_rate hn,pow_succ] at p
      linarith only [p]
    change (m:ℝ)/rate d n*max u u⁻¹ = _
    rw [id,mul_assoc]
  · rw [random_value nn,power]
    field_simp
  rw [power,inv_pow]
  field_simp

theorem down {x u : ℝ} (hd : 2 ≤ d) (px : 0 < x) (pu : 0 < u)
    (six : u^6 = x^(d+1)) (low : x ≤ 1) :
    x^d * max u u⁻¹ ≤ x := by
  have le : u ≤ 1 := by
    by_contra! big
    have a := one_lt_pow₀ big (show 6 ≠ 0 by decide)
    exact a.not_ge (six.trans_le (pow_le_one₀ px.le low))
  rw [max_eq_right (le.trans ((one_le_inv₀ pu).mpr le)),← div_eq_mul_inv,
    div_le_iff₀ pu]
  by_contra! contra
  have lt := pow_lt_pow_left₀ contra (by positivity) (show 6 ≠ 0 by decide)
  rw [mul_pow,six,← pow_add,← pow_mul] at lt
  exact lt.not_ge (pow_le_pow_of_le_one px.le low (by omega))

theorem up {x u : ℝ} (pu : 0 < u) (six : u^6 = x^(d+1)) (high : 1 ≤ x) :
    x^d * max u u⁻¹ ≤ x^(arity d) := by
  have le : 1 ≤ u := by
    by_contra! small
    have a := pow_lt_one₀ pu.le small (show 6 ≠ 0 by decide)
    exact a.not_ge (six.trans_ge (one_le_pow₀ high))
  rw [max_eq_left ((inv_le_one_of_one_le₀ le).trans le)]
  calc
    _ ≤ x^d*u^6 := mul_le_mul_of_nonneg_left (le_self_pow₀ le (by decide))
        (pow_nonneg (zero_le_one.trans high) _)
    _ = _ := by rw [six,← pow_add,show d+(d+1) = arity d by unfold arity; omega]

end
end Ulam.Odd
