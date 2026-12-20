import Conjectures.PathPairDefs
import Conjectures.PathPairPortCap
import Mathlib.Data.Nat.Choose.Bounds

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

namespace Reserve
open Filter Real PCF
variable {n M k r h a J : ℕ} {X : Type}

theorem choose_scaled (n M a : ℕ) (_ha : 0 < a) (_hm : 0 < M) :
    (n.choose a : ℝ) * ((a:ℝ) / M)^a ≤ (3*n/(M:ℝ))^a := by
  have hf : (0:ℝ) < a.factorial := by positivity
  have h : exp (a:ℝ) ≤ (3:ℝ)^a := by
    simpa only [mul_one] using
      (exp_nat_mul 1 a).le.trans (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le a)
  have lim := (pow_div_factorial_le_exp (a:ℝ) (by positivity) a).trans h
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div a n) (by positivity)) ?_
  calc
    _ = ((a:ℝ)^a/a.factorial)*((n:ℝ)/M)^a := by rw [div_pow,div_pow]; ring
    _ ≤ (3:ℝ)^a*((n:ℝ)/M)^a := mul_le_mul_of_nonneg_right lim (by positivity)
    _ = _ := by rw [← mul_pow,mul_div_assoc]

theorem danger (ha : 0 < a) (half : 2*a ≤ M) (wide : 72*n ≤ h*M) :
    (n.choose a:ℝ) * ((M.choose a:ℝ) * (((a:ℝ)/M)^(h+2))^a) ≤ ((1:ℝ)/8)^a := by
  have m : 0 < M := by omega
  have z : (0:ℝ) < M := by positivity
  have c : (a:ℝ)/M ≤ 1/2 := by
    rw [div_le_div_iff₀ z (by norm_num),one_mul]
    simpa only [mul_comm] using (show 2*(a:ℝ) ≤ M by exact_mod_cast half)
  have w : 72*(n:ℝ) ≤ h*M := by exact_mod_cast wide
  have t : (h:ℝ) ≤ (2:ℝ)^h := by exact_mod_cast (Nat.lt_two_pow_self (n:=h)).le
  have thin : (3*n/(M:ℝ))*(3*M/(M:ℝ))*((a:ℝ)/M)^h ≤ 1/8 := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c h)
      (by positivity : 0 ≤ (3*n/(M:ℝ))*(3*M/(M:ℝ)))) ?_
    rw [one_div,inv_pow,show 3*(M:ℝ)/M = 3 by field_simp]
    field_simp
    linarith only [w,mul_le_mul_of_nonneg_right t z.le]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) thin a)
  rw [mul_pow,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul (choose_scaled n M a ha m)
    (choose_scaled M M a ha m) (by positivity) (by positivity)) (by positivity))
  rw [pow_add,sq,mul_pow,mul_pow]
  exact le_of_eq (by ring)

end Reserve

end
end PathPair
