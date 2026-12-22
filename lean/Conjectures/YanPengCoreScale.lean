import Conjectures.YanPengCoreLocal

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {r q : ℕ}

theorem level_mul (hr : 1 ≤ r) (hq : 1 ≤ q) :
    (r:ℝ)*level r q = ((q-1).choose (r-1):ℝ)*(1/(q:ℝ))^(r-1) := by
  have h := Nat.add_one_mul_choose_eq (q-1) (r-1)
  rw [Nat.sub_add_cancel hq,Nat.sub_add_cancel hr] at h
  have eq : (q:ℝ)*((q-1).choose (r-1):ℝ) = (q.choose r:ℝ)*r := by exact_mod_cast h
  have pw : (q:ℝ)^r = q*(q:ℝ)^(r-1) := by
    calc
      _ = (q:ℝ)^(r-1+1) := by rw [Nat.sub_add_cancel hr]
      _ = _ := pow_succ' _ _
  have a : 0 < (q:ℝ) := by exact_mod_cast hq
  have b : 0 < (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
  rw [level,dval,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,pw,div_pow,one_pow]
  field_simp
  linarith

theorem gap_choose (hr : 3 ≤ r) (hq : 2*r ≤ q) :
    16 * q^(r-2) ≤ K r * (q-2).choose (r-2) := by
  have h := Nat.pow_sub_le_descFactorial (q-2) (r-2)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have e : q^(r-2) ≤ 2^r * (r.factorial*(q-2).choose (r-2)) := by
    calc
      _ ≤ (2*(q-2+1-(r-2)))^(r-2) := Nat.pow_le_pow_left (by omega) _
      _ = _ := mul_pow _ _ _
      _ ≤ 2^r * (r.factorial*(q-2).choose (r-2)) := by
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (h.trans (Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))))
  unfold K
  simpa only [mul_assoc] using Nat.mul_le_mul_left 16 e

theorem gap_level (hr : 3 ≤ r) (hq : 2*r ≤ q) :
    4/((K r:ℝ)*q) + ((q-2).choose (r-1):ℝ)*(1/(q:ℝ))^(r-1) < (r:ℝ)*level r q := by
  have a : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have b : 0 < (K r:ℝ) := by exact_mod_cast K_pos r
  have c : 0 < (q:ℝ)^(r-2) := by positivity
  have d : 16 * (q:ℝ)^(r-2) ≤ (K r:ℝ) * ((q-2).choose (r-2):ℝ) := by
    exact_mod_cast gap_choose hr hq
  rw [level_mul (by omega) (by omega),Nat.choose_eq_choose_pred_add
    (by omega : 0 < q-1) (by omega : 0 < r-1),Nat.sub_sub,Nat.sub_sub,Nat.cast_add,
    add_mul,add_lt_add_iff_right,div_pow,one_pow,show r-1 = r-2+1 by omega,pow_succ]
  field_simp
  linarith

end
end YanPengSparsePerfection.Turan
