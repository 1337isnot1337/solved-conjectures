import Conjectures.Erdos176Complexity

/-!
# The step cutoff forces enough positions

When m is short compared with the block at level j, the allowed
exponential bound lies below that level's first step.
-/
namespace E176.Level
open Real
noncomputable section

lemma log_two : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

variable {M j m : ℕ}

lemma small_root (hM : 16 ≤ M) (hm : 2 ≤ m) (h : m < M * b M j) :
    R m ≤ 2 * M * (2:ℝ)^j := by
  have h₁ : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h₂ : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hl : (1:ℝ)/2 ≤ log m :=
    log_two.trans (log_le_log (by norm_num) h₂)
  have hp : 0 < log m := by linarith
  have h₃ : 1 ≤ (M:ℝ)^2 := one_le_pow₀ h₁
  rw [R,Real.sqrt_le_iff,div_le_iff₀ hp]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,← pow_mul,mul_comm j 2,pow_mul,show (2:ℝ)^2 = 4 by norm_num,mul_pow]
  by_cases hz : 4^j ≤ m
  · have hh : (4:ℝ)^j ≤ m := by exact_mod_cast hz
    have h₄ := log_le_log (by positivity) hh
    rw [log_pow,show (4:ℝ) = 2^2 by norm_num,log_pow] at h₄
    have hj : (j:ℝ) ≤ log m := by
      norm_num at h₄
      linarith [mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg j)]
    have h₅ : (m:ℝ) ≤ M * ((M:ℝ) * j * 4^j) := by exact_mod_cast h.le
    linarith [mul_le_mul_of_nonneg_left hj (show (0:ℝ) ≤ (M:ℝ)^2 * 4^j by positivity),
      show (0:ℝ) ≤ (M:ℝ)^2 * 4^j * log m by positivity]
  have h₅ : (m:ℝ) ≤ (4:ℝ)^j := by exact_mod_cast (not_le.mp hz).le
  have h₆ : 1 ≤ (2:ℝ)^2 * (M:ℝ)^2 * log m := by
    linarith [mul_le_mul_of_nonneg_right h₃ hp.le]
  exact h₅.trans (by linarith [mul_le_mul_of_nonneg_right h₆ (show (0:ℝ) ≤ 4^j by positivity)])

def rate (M : ℕ) : ℝ := 1 / (8 * (M:ℝ)^3)

lemma below (hM : 16 ≤ M) (hj : 0 < j) (hm : 2 ≤ m) (h : m < M * b M j) :
    exp (rate M * m * R m) < (cutoff j:ℝ) := by
  have hs := small_root hM hm h
  have hp : 0 < M := by omega
  have h₁ : (m:ℝ) ≤ M * ((M:ℝ) * j * 4^j) := by exact_mod_cast h.le
  have h₂ : (m:ℝ)*R m ≤ 2 * (M:ℝ)^3 * (power j:ℝ) := by
    refine (mul_le_mul h₁ hs (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_)
    unfold power
    push_cast
    rw [show (8:ℝ) = 4*2 by norm_num,mul_pow]
    ring
  have h₃ : rate M * m * R m ≤ (power j:ℝ)/4 := by
    rw [rate,mul_assoc,one_div,inv_mul_le_iff₀ (by positivity)]
    linarith
  have hj' : 0 < power j := Nat.mul_pos hj (by positivity)
  have h₄ : (0:ℝ) < power j := by exact_mod_cast hj'
  apply (Real.lt_log_iff_exp_lt (by unfold cutoff; positivity)).mp
  rw [cutoff,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  linarith [mul_le_mul_of_nonneg_left log_two h₄.le]

theorem enough {J i d : ℕ} (hM : 16 ≤ M) (hJ : M ≤ J)
    (hm : 2 ≤ m) (h₀ : M*b M J ≤ m)
    (hs : (family hM hJ).Step i d) (hd : (d:ℝ) ≤ exp (rate M * m * R m)) :
    M * (family hM hJ).B i ≤ m := by
  cases i with
  | zero => exact h₀
  | succ i =>
    by_contra! h
    have e := below hM (by omega : 0 < J+i+1) hm h
    exact not_lt_of_ge (show (cutoff (J+i+1):ℝ) ≤ d by
      exact_mod_cast (show cutoff (J+i+1) ≤ d from hs.1)) (hd.trans_lt e)

end
end E176.Level
