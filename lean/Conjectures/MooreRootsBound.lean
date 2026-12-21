import Conjectures.MooreRootsStep

/-! Elementary uniform bounds on a fixed interval containing all clusters. -/

namespace MooreGap.Roots
open Real
noncomputable section

theorem abs_alpha {k : ℕ} (i : Fin k) : |alpha i| ≤ 2 := by
  rw [alpha,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _)

private theorem combine {a b c x u v : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ u)
    (hc : |c| ≤ v) (hx : |x| ≤ 4) : |a+x*b-c| ≤ 5*u+v := by
  have e := (abs_sub _ c).trans (add_le_add_left (abs_add_le a (x*b)) _)
  rw [abs_mul] at e
  linarith [mul_le_mul hx hb (abs_nonneg _) (by norm_num)]

theorem p_bound {x : ℝ} (hx : |x| ≤ 4) (n : ℕ) : |p n x| ≤ 8^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [p_zero]
  | one => rw [p_one,pow_one]; linarith
  | more n ih jh =>
    rw [p_step,← zero_add (x*_)]
    have hz : |(0:ℝ)| ≤ 8^(n+1) := by rw [abs_zero]; positivity
    refine (combine hz jh ih hx).trans ?_
    rw [pow_succ,pow_succ,pow_succ]
    linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 8) n]

theorem slope_bound {x y : ℝ} (hx : |x| ≤ 4) (hy : |y| ≤ 4) (n : ℕ) :
    |slope n x y| ≤ 8^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [slope]
  | one => norm_num [slope]
  | more n ih jh =>
    rw [slope_step]
    refine (combine (p_bound hy _) jh ih hx).trans ?_
    rw [pow_succ,pow_succ,pow_succ]
    linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 8) n]

theorem p_close {x y : ℝ} (hx : |x| ≤ 4) (hy : |y| ≤ 4) (n : ℕ) :
    |p n x - p n y| ≤ 8^n * |x-y| := by
  rw [delta,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (slope_bound hx hy n) (abs_nonneg _)

theorem slope_close {x y z : ℝ} (hx : |x| ≤ 4) (hy : |y| ≤ 4) (hz : |z| ≤ 4) (n : ℕ) :
    |slope n x y - slope n z z| ≤ 8^n * (|x-z|+|y-z|) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [slope,sub_self,abs_zero]; positivity
  | one => simp only [slope,sub_self,abs_zero]; positivity
  | more n ih jh =>
    let a := p (n+1) y - p (n+1) z + slope (n+1) z z * (x-z)
    have ha : |a| ≤ 8^(n+1)*(|x-z|+|y-z|) := by
      rw [add_comm |x-z|,mul_add]
      refine (abs_add_le _ _).trans (add_le_add (p_close hy hz _) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (slope_bound hz hz _) (abs_nonneg _)
    rw [slope_step,slope_step,show (p (n+1) y + x*slope (n+1) x y - slope n x y) - (p (n+1) z + z*slope (n+1) z z - slope n z z) =
        a + x*(slope (n+1) x y - slope (n+1) z z) - (slope n x y - slope n z z) from
          (by dsimp [a]; ring)]
    refine (combine ha jh ih hx).trans ?_
    rw [pow_succ,pow_succ,pow_succ]
    linarith [show 0 ≤ (8:ℝ)^n*(|x-z|+|y-z|) by positivity]

end
end MooreGap.Roots
