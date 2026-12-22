import Conjectures.UlamDefs
import Conjectures.PathPairBinomial

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem ratio (hu : u ≤ m) (hM : 0 < M) (hm : 2*m ≤ M) :
    (((M-u).choose (m-u):ℕ):ℝ) ≤ (M.choose m:ℝ) * (2*(m:ℝ)/M)^u := by
  have pos : (0:ℝ) < M := by positivity
  have h : (0:ℝ) < M.choose u := by
    exact_mod_cast (Nat.choose_pos (show u ≤ M by omega))
  have lo : (M:ℝ)/2 ≤ ((M+1-u : ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show M ≤ (M+1-u)*2 by omega)
  have l : ((M:ℝ)/2)^u / u.factorial ≤ (M.choose u:ℝ) :=
    le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) lo u)
      (by positivity)) (Nat.pow_le_choose _ _)
  have bound : (m.choose u:ℝ) ≤ M.choose u * (2*(m:ℝ)/M)^u := by
    refine (Nat.choose_le_pow_div _ _).trans ?_
    calc
      _ = ((M:ℝ)/2)^u / u.factorial * (2*(m:ℝ)/M)^u := by
        rw [div_mul_eq_mul_div,← mul_pow,show (M:ℝ)/2 * (2*m/M) = m by field_simp]
      _ ≤ _ := mul_le_mul_of_nonneg_right l (by positivity)
  have eq : (M.choose m:ℝ) * m.choose u = M.choose u * ((M-u).choose (m-u):ℝ) := by
    exact_mod_cast (Nat.choose_mul (n := M) hu)
  apply le_of_mul_le_mul_left _ h
  rw [← eq, mul_left_comm (M.choose u:ℝ)]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

theorem volume (hu : 0 < u) : (S.choose u:ℝ) ≤ (3*(S:ℝ)/u)^u := by
  have h := PathPair.Reserve.choose_scaled S u u hu hu
  rw [div_self (show (u:ℝ) ≠ 0 by positivity),one_pow,mul_one] at h
  exact h

end Examples
end
end Ulam
