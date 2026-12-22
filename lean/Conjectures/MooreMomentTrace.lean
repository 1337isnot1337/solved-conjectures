import Conjectures.MooreRootsTrace

/-! Trace bounds after removal of the two principal eigenvalues in the bipartite case. -/

namespace MooreGap.Moment
open Roots Real

theorem parity (z x : ℝ) (n : ℕ) : P z n (-x) = (-1:ℝ)^n * P z n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P_zero]
  | one => simp [P_one]
  | more n ih jh =>
    rw [P_step,P_step,jh,ih]
    simp only [pow_succ]
    ring

theorem estimate {d k h : ℕ} {R : Multiset ℝ} (hd : 2 ≤ d) (size : (d-1)^(k-1) ≤ R.card)
    (hh : 1 ≤ h) (hk : h < k)
    (tr : (R.map (P ((d:ℝ)-1) h)).sum + P ((d:ℝ)-1) h d + P ((d:ℝ)-1) h (-(d:ℝ)) =
      ((R.card:ℝ)+2)*(if Even h then 1 else 0)) :
    |(R.map (fun x => p h (x / sqrt ((d:ℝ)-1)))).sum / (R.card:ℝ)| ≤
      (2*(h:ℝ)+5)/sqrt ((d:ℝ)-1) := by
  let t := sqrt ((d:ℝ)-1)
  let m := (R.card:ℝ)
  let a := (R.map (fun x => p h (x/t))).sum
  have tm : 1 ≤ m := card_one hd size
  have tt : 1 ≤ t := radius_one hd
  have mp := zero_lt_one.trans_le tm
  have tp := zero_lt_one.trans_le tt
  have eq := trace_scale tp h R
  rw [show t^2 = (d:ℝ)-1 from sq_sqrt (by linarith [show (2:ℝ) ≤ d by exact_mod_cast hd])] at eq
  have eq' : t^h*a = (m+2)*(if Even h then 1 else 0) -
      (P ((d:ℝ)-1) h d + P ((d:ℝ)-1) h (-(d:ℝ))) := by
    rw [add_assoc] at tr
    exact eq.symm.trans (eq_sub_iff_add_eq.mpr tr)
  have bound : |(m+2)*(if Even h then (1:ℝ) else 0)| ≤ m+2 := by
    have pos : 0 < m+2 := by positivity
    split
    · simp [abs_of_pos pos]
    simpa using pos.le
  have le : t^h*|a| ≤ (2*(h:ℝ)+5)*m := by
    rw [← abs_of_pos (pow_pos tp h),← abs_mul,eq']
    apply (abs_sub _ _).trans
    apply (add_le_add_right (abs_add_le _ _) _).trans
    rw [parity,abs_mul ((-1:ℝ)^h),abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have main : |P ((d:ℝ)-1) h d| ≤ ((h:ℝ)+1)*m := principal hd hk size
    linarith only [bound,main,tm]
  have low : t ≤ t^h := by simpa using pow_le_pow_right₀ tt hh
  change |a/m| ≤ (2*(h:ℝ)+5)/t
  rw [abs_div,abs_of_pos mp,div_le_div_iff₀ mp tp,mul_comm |a|]
  exact (mul_le_mul_of_nonneg_right low (abs_nonneg _)).trans le

end MooreGap.Moment
