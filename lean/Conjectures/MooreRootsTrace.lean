import Conjectures.MooreRootsPower

/-! The normalized recurrence moments from the short walk traces.
The full trace includes one principal copy, which is subtracted here. -/

namespace MooreGap.Roots
open Real
noncomputable section

variable {d k h : ℕ} {R : Multiset ℝ}

theorem radius_one (hd : 2 ≤ d) : 1 ≤ sqrt ((d:ℝ)-1) := by
  have one : 1 ≤ (d:ℝ)-1 := by linarith [show (2:ℝ) ≤ d by exact_mod_cast hd]
  exact (sqrt_one.symm.trans_le (sqrt_le_sqrt one))

theorem card_one (hd : 2 ≤ d) (size : (d-1)^(k-1) ≤ R.card) : 1 ≤ (R.card:ℝ) := by
  exact_mod_cast (one_le_pow₀ (by omega : 1 ≤ d-1) (n:=k-1)).trans size

theorem moment_zero (hd : 2 ≤ d) (size : (d-1)^(k-1) ≤ R.card) :
    (R.map (fun x => p 0 (x / sqrt ((d:ℝ)-1)))).sum / (R.card:ℝ) = 1 := by
  have pos := zero_lt_one.trans_le (card_one hd size)
  simp only [p_zero,Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul,mul_one]
  exact div_self pos.ne'

theorem estimate (hd : 2 ≤ d) (size : (d-1)^(k-1) ≤ R.card)
    (hh : 1 ≤ h) (hk : h < k)
    (tr : (R.map (P ((d:ℝ)-1) h)).sum + P ((d:ℝ)-1) h d =
      ((R.card:ℝ)+1)*(if Even h then 1 else 0)) :
    |(R.map (fun x => p h (x / sqrt ((d:ℝ)-1)))).sum / (R.card:ℝ)| ≤
      ((h:ℝ)+3)/sqrt ((d:ℝ)-1) := by
  let t := sqrt ((d:ℝ)-1)
  let m := (R.card:ℝ)
  let a := (R.map (fun x => p h (x/t))).sum
  have tm : 1 ≤ m := card_one hd size
  have tt : 1 ≤ t := radius_one hd
  have mp := zero_lt_one.trans_le tm
  have tp := zero_lt_one.trans_le tt
  have eq := trace_scale tp h R
  rw [show t^2 = (d:ℝ)-1 from sq_sqrt (by linarith [show (2:ℝ) ≤ d by exact_mod_cast hd])] at eq
  have eq' : t^h*a = (m+1)*(if Even h then 1 else 0) - P ((d:ℝ)-1) h d := by
    exact eq.symm.trans (eq_sub_iff_add_eq.mpr tr)
  have bound : |(m+1)*(if Even h then (1:ℝ) else 0)| ≤ m+1 := by
    have p : 0 < m+1 := by positivity
    split
    · simp [abs_of_pos p]
    simpa using p.le
  have le : t^h*|a| ≤ ((h:ℝ)+3)*m := by
    rw [← abs_of_pos (pow_pos tp h),← abs_mul,eq']
    apply (abs_sub _ _).trans
    have main : |P ((d:ℝ)-1) h d| ≤ ((h:ℝ)+1)*m := principal hd hk size
    linarith only [bound,main,tm]
  have low : t ≤ t^h := by simpa using pow_le_pow_right₀ tt hh
  change |a/m| ≤ ((h:ℝ)+3)/t
  rw [abs_div,abs_of_pos mp,div_le_div_iff₀ mp tp,mul_comm |a|]
  exact (mul_le_mul_of_nonneg_right low (abs_nonneg _)).trans le

end
end MooreGap.Roots
