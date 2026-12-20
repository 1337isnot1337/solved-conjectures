import Conjectures.DukeErdosRodlTenCycles

/-! Polynomial bounds for the three union bounds. C also bounds the
exponents in the cardinalities of the point and line spaces. -/

namespace DukeErdosRodlTenCycles.Sample
open Finset
open scoped Classical
noncomputable section

open Real

def cutoff (C : ℕ) := 16 * (2*C+1).factorial + C + 4

variable {r C : ℕ} {x : ℝ}

theorem exp_small (hr : cutoff C ≤ r) (hx : 0 ≤ x) (h : x ≤ (r:ℝ)^C) :
    (2+x+x^2) * exp (-(r:ℝ)) ≤ 1/4 := by
  have large : 16 * (((2*C+1).factorial:ℕ):ℝ) ≤ r := by
    exact_mod_cast (show 16*(2*C+1).factorial ≤ r by unfold cutoff at hr; omega)
  have h1 : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by unfold cutoff at hr; omega)
  have h2 : 1 ≤ (r:ℝ)^C := one_le_pow₀ h1
  have h3 : x^2 ≤ ((r:ℝ)^C)^2 := pow_le_pow_left₀ hx h 2
  have h4 : 2+x+x^2 ≤ 4*(r:ℝ)^(2*C) := by
    rw [Nat.mul_comm,pow_mul]
    nlinarith
  rw [exp_neg,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<4)).mpr
  rw [one_mul]
  refine le_trans ?_ (Real.pow_div_factorial_le_exp (r:ℝ) (by positivity) (2*C+1))
  apply (le_div_iff₀ (by positivity)).mpr
  rw [pow_succ]
  calc
    _ ≤ 4*(r:ℝ)^(2*C) * 4 * (2*C+1).factorial :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (by norm_num)) (by positivity)
    _ = (r:ℝ)^(2*C)*(16*(2*C+1).factorial) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left large (by positivity)

theorem power_small (hr : 4 ≤ r) (hx : 0 ≤ x) (h : x ≤ (r:ℝ)^C)
    (a b u : ℕ) (e : C*a + b*u + 1 ≤ 20*u) :
    x^a * ((r:ℝ)^b * (1/(r:ℝ)^20))^u ≤ 1/4 := by
  have h1 : 4 ≤ (r:ℝ) := by exact_mod_cast hr
  have h2 : 1 ≤ (r:ℝ) := by linarith
  have h3 := pow_le_pow_left₀ hx h a
  rw [← pow_mul] at h3
  rw [← div_eq_mul_one_div,div_pow,← pow_mul,← pow_mul,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<4)).mpr
  rw [one_mul]
  refine le_trans ?_ (pow_le_pow_right₀ h2 e)
  rw [pow_succ,pow_add]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h3 (by positivity)) h1 (by norm_num)
    (by positivity)

theorem small (hc : 1 ≤ C) (hr : cutoff C ≤ r)
    {X Y : ℕ} (x : X ≤ r^C) (y : Y ≤ r^C) :
    (2 + (X:ℝ) + (X:ℝ)^2) * exp (-(r:ℝ)) +
      (Y:ℝ)^2 * ((r:ℝ)^2*(1/(r:ℝ)^20))^C +
      (Y:ℝ)^(r^3) * ((r:ℝ)^8*(1/(r:ℝ)^20))^(r^4) < 1 := by
  have h4 : 4 ≤ r := by unfold cutoff at hr; omega
  have h : (Y:ℝ) ≤ (r:ℝ)^C := by exact_mod_cast y
  have p := exp_small hr (Nat.cast_nonneg X) (by exact_mod_cast x)
  have q := power_small h4 (Nat.cast_nonneg Y) h 2 2 C (by omega)
  have e : C*r^3 + 8*r^4 + 1 ≤ 20*r^4 := by
    have hC : C ≤ r := by unfold cutoff at hr; omega
    have hcr : C*r^3 ≤ r^4 := by rw [pow_succ' r 3]; exact Nat.mul_le_mul_right _ hC
    have : 0 < r^4 := by positivity
    omega
  have s := power_small h4 (Nat.cast_nonneg Y) h (r^3) 8 (r^4) e
  linarith only [p,q,s]

end
end DukeErdosRodlTenCycles.Sample
