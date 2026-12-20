import Conjectures.UlamChoose

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem hit_count {B : ℕ} (hu : 0 < u) (h : u ≤ m) (hM : 0 < M) (hm : 2*m ≤ M)
    (space : (B:ℝ) < exp u) (mean : 9*(S:ℝ)*(2*(m:ℝ)/M)^k ≤ u) :
    B * (S.choose u * ((M-u).choose (m-u))^k) < (M.choose m)^k := by
  have z : (0:ℝ) < u := by positivity
  have j : (0:ℝ) < M.choose m := by exact_mod_cast Nat.choose_pos (show m ≤ M by omega)
  have r : 3*(S:ℝ)/u * (2*(m:ℝ)/M)^k ≤ 1/3 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ z (by norm_num)]
    linarith only [mean]
  have c : exp u ≤ (3:ℝ)^u := by
    simpa only [mul_one] using
      (exp_nat_mul 1 u).le.trans (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le u)
  have t : (S.choose u:ℝ) * ((M-u).choose (m-u):ℝ)^k ≤
      (1/3:ℝ)^u * (M.choose m:ℝ)^k := by
    refine (mul_le_mul (volume hu) (pow_le_pow_left₀ (by positivity) (ratio h hM hm) k)
      (by positivity) (by positivity)).trans ?_
    rw [mul_pow,mul_comm ((M.choose m:ℝ)^k),← mul_assoc,pow_right_comm,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) r u) (by positivity)
  have v := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (space.trans_le c) t
    (Nat.cast_nonneg B) (by positivity)
  rw [← mul_assoc ((3:ℝ)^u),← mul_pow,show (3:ℝ)*(1/3) = 1 by norm_num,one_pow,one_mul] at v
  exact_mod_cast v

end Examples
end
end Ulam
