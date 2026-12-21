import Conjectures.EightCycleBoundaryEdges

namespace EightCycle.Boundary.Random
open Finset PCF Real
noncomputable section

variable {t k m x y : ℕ}

theorem endpoint_cost (ht : 400 ≤ t) (hm : t^64 ≤ m) :
    (↑(t^192 : ℕ):ℝ) * ((↑(t^192 : ℕ):ℝ) * (1/2:ℝ)^m) ≤ 1/32 := by
  have a : t^2 ≤ t^64 := Nat.pow_le_pow_right (by omega) (by decide)
  have e : t*(192+192)+5 ≤ m := by nlinarith
  have h : (t:ℝ) ≤ 2^t := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  rw [Nat.cast_pow,← mul_assoc,← pow_add,div_pow,one_pow,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  calc
    _ ≤ ((2:ℝ)^t)^(192+192)*32 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (by norm_num)
    _ = (2:ℝ)^(t*(192+192)+5) := by rw [pow_add (2:ℝ) _ 5,pow_mul]; norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) e

theorem set_cost (ht : 400 ≤ t) (e : 192*(x+y)+400 ≤ k*m) :
    (↑((t^192)^x : ℕ):ℝ) * ((↑((t^192)^y : ℕ):ℝ) * (1/(t:ℝ)^k)^m) ≤
      (1/(t:ℝ))^400 := by
  have h : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hp : (0:ℝ) < t := by linarith
  simp only [Nat.cast_pow,← mul_assoc,← pow_add,← pow_mul,div_pow,one_pow]
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_add]
  exact pow_le_pow_right₀ h (by simpa only [mul_add] using e)

theorem sizes_cost (ht : 400 ≤ t) :
    (↑(t^192+1:ℕ):ℝ) * ((↑(t^192+1:ℕ):ℝ) * (1/(t:ℝ))^400) ≤ 1/32 := by
  have h : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hp : (0:ℝ) < t := by linarith
  have h' : (32:ℝ) ≤ t := by exact_mod_cast (by omega : 32 ≤ t)
  have a : (↑(t^192+1:ℕ):ℝ) ≤ (t:ℝ)^193 := by
    push_cast
    rw [show 193 = 192+1 by rfl,pow_succ _ 192]
    nlinarith [one_le_pow₀ h (n:=192)]
  rw [← mul_assoc,div_pow,one_pow,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  refine le_trans (mul_le_mul (mul_le_mul a a (by positivity) (by positivity)) h'
    (by norm_num) (by positivity)) ?_
  rw [← pow_add,← pow_succ]
  exact pow_le_pow_right₀ h (by decide)

end
end EightCycle.Boundary.Random
