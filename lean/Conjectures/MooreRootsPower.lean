import Conjectures.MooreRootsTerms

/-! The principal value is a geometric sum. In particular it is of
order at most z^h for z ≥ 1. -/

namespace MooreGap.Roots
noncomputable section

theorem principal_step (z : ℝ) (n : ℕ) :
    P z (n+1) (z+1) = z*P z n (z+1) + 1 := by
  induction n with
  | zero => rw [P_one,P_zero,mul_one]
  | succ n ih =>
    rw [P_step,ih]
    ring

theorem principal_bound {z : ℝ} (one : 1 ≤ z) (n : ℕ) :
    |P z n (z+1)| ≤ ((n:ℝ)+1)*z^n := by
  have pos := zero_lt_one.trans_le one
  induction n with
  | zero => simp [P_zero]
  | succ n ih =>
    rw [principal_step]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_one,abs_of_pos pos,Nat.cast_succ,pow_succ]
    have b : 1 ≤ z^n*z := by rw [← pow_succ]; exact one_le_pow₀ one
    linarith only [b,mul_le_mul_of_nonneg_left ih pos.le]

theorem principal {d k h m : ℕ} (hd : 2 ≤ d) (hh : h < k) (size : (d-1)^(k-1) ≤ m) :
    |P ((d:ℝ)-1) h d| ≤ ((h:ℝ)+1)*m := by
  have one : 1 ≤ (d:ℝ)-1 := by linarith [show (2:ℝ) ≤ d by exact_mod_cast hd]
  have bound := principal_bound one h
  rw [sub_add_cancel] at bound
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (pow_le_pow_right₀ one (show h ≤ k-1 by omega)).trans ?_
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (show 1 ≤ d by omega)]
  exact_mod_cast size

theorem trace_scale {t : ℝ} (pos : 0 < t) (h : ℕ) (R : Multiset ℝ) :
    (R.map (P (t^2) h)).sum =
      t^h * (R.map (fun x => p h (x/t))).sum := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons x R ih =>
    have eq := scale t (x/t) h
    rw [mul_div_cancel₀ _ pos.ne'] at eq
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,ih,eq,mul_add]

end
end MooreGap.Roots
