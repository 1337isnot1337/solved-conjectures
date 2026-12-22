import Conjectures.GrinshpanCore

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

def cat : PowerSeries ℝ := PowerSeries.map (Nat.castRingHom ℝ) catalanSeries

theorem cat_eq : cat ^ 2 * X + 1 = cat := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℝ)) catalanSeries_sq_mul_X_add_one
  simpa only [map_add,map_mul,map_pow,map_X,map_one,cat] using h

theorem cat_const : constantCoeff cat = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,cat,coeff_map,catalanSeries_coeff,catalan_zero,map_one]

theorem cat_step (m r : ℕ) :
    coeff (m+1) (cat^(r+1)) = coeff (m+1) (cat^r) + coeff m (cat^(r+2)) := by
  have h : cat^(r+1) = cat^r + cat^(r+2) * X := by
    rw [pow_succ,pow_add,mul_assoc,add_comm,← mul_add_one,cat_eq]
  rw [h,map_add,coeff_succ_mul_X]

def ballot (m r : ℕ) : ℝ :=
  r * ((2*m+r-1).factorial : ℝ) / (m.factorial * ((m+r).factorial : ℝ))

theorem factorial_pos (m : ℕ) : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m

theorem ballot_zero (r : ℕ) : ballot 0 (r+1) = 1 := by
  have h := factorial_pos r
  simp only [ballot,mul_zero,zero_add,Nat.add_sub_cancel,Nat.factorial_zero,Nat.cast_one,
    one_mul,Nat.factorial_succ,Nat.cast_mul]
  exact div_self (by positivity)

theorem ballot_step (m r : ℕ) :
    ballot (m+1) (r+1) = ballot (m+1) r + ballot m (r+2) := by
  unfold ballot
  rw [show 2*(m+1)+(r+1)-1=2*m+r+1+1 by omega,
    show 2*(m+1)+r-1=2*m+r+1 by omega,
    show 2*m+(r+2)-1=2*m+r+1 by omega,
    show m+1+(r+1)=m+r+1+1 by omega,show m+1+r=m+r+1 by omega,
    show m+(r+2)=m+r+1+1 by omega,Nat.factorial_succ (2*m+r+1),
    Nat.factorial_succ (m+r+1),Nat.factorial_succ m]
  have h := factorial_pos m
  have h' := factorial_pos (m+r+1)
  push_cast
  field_simp
  ring

theorem catalan_power (m r : ℕ) (h : 0 < m+r) : coeff m (cat^r) = ballot m r := by
  induction m generalizing r with
  | zero =>
    obtain _|r := r
    · omega
    rw [coeff_zero_eq_constantCoeff_apply,map_pow,cat_const,one_pow,ballot_zero]
  | succ m ih =>
    induction r with
    | zero =>
      rw [pow_zero,coeff_one,ite_eq_right (by omega),ballot,Nat.cast_zero,zero_mul,zero_div]
    | succ r ihr =>
      rw [cat_step,ihr (by omega),ih (r+2) (by omega),ballot_step]

end
end Grinshpan
