import Conjectures.MooreLimitRank
import Conjectures.MooreRootsFinal

/-! Comparing logarithmic distances at the scale t = √(d−1). A common
factor K absorbs the constants in both distance estimates. -/

namespace MooreGap.Limit
open Finset Filter Real Topology Roots
noncomputable section

variable {k : ℕ} {S : Finset ℝ} {b : ℝ → Fin k} {t K : ℝ}

theorem mass (hk : 0 < k) : ∑ i : Fin k, weight i = 1 := by
  simpa only [p_zero,mul_one,ite_true] using moment hk

theorem shift_bound (i : Fin k) (x : ℝ)
    (hx : |x - (t * alpha i - weight i)| ≤ 1) : |x - t * alpha i| ≤ 2 := by
  have m : weight i ≤ 1 :=
    (single_le_sum (s:=univ) (f:=weight) (fun _ _ => (weight_pos _).le)
      (mem_univ i)).trans_eq (mass i.pos)
  rw [abs_le] at hx ⊢
  constructor <;> linarith only [hx,m,weight_pos i]

theorem far_bound (x y : ℝ) (i j : Fin k) (ht : 1 ≤ t)
    (hx : |x - t * alpha i| ≤ 2) (hy : |y - t * alpha j| ≤ 2) : |x-y| ≤ 8*t := by
  have bound (u : Fin k) : |t*alpha u| ≤ 2*t := by
    rw [alpha,abs_mul,abs_mul,abs_of_nonneg (zero_le_one.trans ht),abs_of_pos
      (show (0:ℝ) < 2 by norm_num),mul_comm 2 t]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_cos_le_one (theta u)])
      (zero_le_one.trans ht)
  have a := abs_le.mp (bound i)
  have d := abs_le.mp (bound j)
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith only [a,d,hx,hy,ht]

theorem clustered (hk : 1 ≤ k) (ht : 1 < t) (hK : 8 ≤ K)
    (far : ∀ x ∈ S, |x - t * alpha (b x)| ≤ 2)
    (near : ∀ x ∈ S, ∀ y ∈ S, b x = b y → |x-y| ≤ K/t^(k-1)) :
    Clustered S b (log t) (log K / log t) := by
  have tp : 0 < t := zero_lt_one.trans ht
  have kp : 0 < K := by linarith
  have lp := log_pos ht
  refine ⟨lp,div_nonneg (log_nonneg (by linarith)) lp.le,?_,?_⟩
  · intro x hx y hy ne
    have f := (far_bound x y _ _ ht.le (far x hx) (far y hy)).trans
      (mul_le_mul_of_nonneg_right hK tp.le)
    refine (log_le_log (abs_pos.mpr (sub_ne_zero.mpr ne)) f).trans_eq ?_
    rw [log_mul kp.ne' tp.ne',add_mul,div_mul_cancel₀ _ lp.ne']
    ring
  · intro x hx y hy ne eq
    refine (log_le_log (abs_pos.mpr (sub_ne_zero.mpr ne)) (near x hx y hy eq)).trans_eq ?_
    rw [log_div kp.ne' (by positivity),log_pow,Nat.cast_sub hk,Nat.cast_one,
      sub_mul,sub_mul,add_mul,div_mul_cancel₀ _ lp.ne']
    ring

end
end MooreGap.Limit
