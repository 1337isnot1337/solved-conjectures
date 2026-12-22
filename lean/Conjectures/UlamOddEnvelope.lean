import Conjectures.UlamOddTarget
import Conjectures.UlamOddSplit

/-! At an edge count comparable to the transition, examples with bounded common pieces require the claimed number of parts. -/

namespace Ulam.Odd
open Finset Filter
open scoped Classical
noncomputable section

open Real

variable {d n m : ℕ}

theorem rate_cap (hn : 1 < (n:ℝ)) (hl : 1 ≤ log n)
    (hm : 0 < m) (hi : (m:ℝ) ≤ pivot d n) :
    twoRate d n m ≤ 3*(root d n * log n) := by
  have pn : 0 < n := by exact_mod_cast zero_lt_one.trans hn
  have pl := log_pos hn
  have pt := scale_pos pn hm d
  have pr := root_pos hn d
  have tx : scale d n m ≤ root d n := by
    by_contra! big
    have h := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ big pr.le (Nat.succ_ne_zero d))
      (by positivity : 0 < (n:ℝ)^d)
    rw [scale_pow pn] at h
    exact hi.not_gt h
  have tpow : scale d n m^(arity d) ≤ n*log n :=
    (pow_le_pow_left₀ pt.le tx _).trans_eq (root_pow hn d)
  have one := one_le_mul_of_one_le_of_one_le (root_one hn hl d) hl
  have den := denom_one d n (scale d n m)
  have logterm : scale d n m*log n/denom d n (scale d n m) ≤ root d n*log n :=
    (div_le_self (by positivity) den).trans (mul_le_mul_of_nonneg_right tx pl.le)
  have rand : (m:ℝ)^2/(n:ℝ)^(arity d) ≤ root d n*log n := by
    rw [random_value pn,div_le_iff₀ (by positivity)]
    exact (mul_le_mul tx tpow (by positivity) pr.le).trans_eq (by ring)
  unfold twoRate
  linarith only [one,logterm,rand]

theorem required (hd : 2 ≤ d) (ex : Examples d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (m : ℕ) (H : Fin 2 → System (Fin n)), Inputs d H m ∧
        ∀ r, Split H r → c * rate d n ≤ r := by
  obtain ⟨C,hC,test⟩ := ex
  refine ⟨1/(6*C),by positivity,?_⟩
  filter_upwards [test,targets hd] with n large tr
  obtain ⟨hn,hl,m,hm,top,lo,hi⟩ := tr
  obtain ⟨H,h,all⟩ := large m hm top
  have pc := (amounts hn d).2
  refine ⟨m,H,h,fun r s => example_cost s h (by positivity) ?_ hm⟩
  intro F p
  have limit := (all F p).trans (mul_le_mul_of_nonneg_left (rate_cap hn hl hm hi) hC.le)
  calc
    _ ≤ 1 / (6*C) * rate d n * (C * (3 * (root d n * log n))) :=
      mul_le_mul_of_nonneg_left limit (by positivity)
    _ = pivot d n / 2 := by rw [pivot_rate hn]; field_simp; ring
    _ ≤ _ := lo

end
end Ulam.Odd
