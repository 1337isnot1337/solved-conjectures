import Conjectures.CageMassBasic

namespace MooreGap.Cage.Mass
open Finset Roots Real
noncomputable section

variable {m : ℕ} {D : ℝ}

theorem denom (hd : 2 < D) (i : Fin 256) : 0 < D+alpha i :=
  by linarith [(abs_lt.mp (interior i)).1]

theorem step_pos (hm : 257 ∣ m+1) : 1 ≤ m := by
  have h := Nat.le_of_dvd (Nat.succ_pos m) hm
  omega

theorem prev_abs (hm : 257 ∣ m+1) (i : Fin 256) :
    |p (m-1) (alpha i)| = 1 := by
  have e := invariant (alpha i) (m-1)
  rw [Nat.sub_add_cancel (step_pos hm),grid hm] at e
  nlinarith [sq_abs (p (m-1) (alpha i)),abs_nonneg (p (m-1) (alpha i))]

theorem cross (hm : 257 ∣ m+1) (i : Fin 256) (x : ℝ) :
    (x - alpha i)*K m (alpha i) x = p (m-1) (alpha i)*p m x := by
  have h := kernel (alpha i) x (m-1)
  rw [Nat.sub_add_cancel (step_pos hm),grid hm,zero_mul,sub_zero] at h
  have e := delta m (alpha i) x
  rw [grid hm] at e
  rw [K,h]
  linear_combination p (m-1) (alpha i) * e

theorem at_center (hm : 257 ∣ m+1) (i : Fin 256) :
    w i * K m (alpha i) (alpha i) = (m:ℝ)+1 := by
  have e := square (alpha i) (m-1)
  rw [Nat.sub_add_cancel (step_pos hm),grid hm,← w_eq,Nat.cast_sub (step_pos hm),
    Nat.cast_one] at e
  have q := prev_abs hm i
  have h : p (m-1) (alpha i)^2 = 1 := by rw [← sq_abs,q,one_pow]
  linarith only [e,h]

theorem split (hd : 2 < D) (hm : 257 ∣ m+1) (i : Fin 256) (x : ℝ) :
    test D m i x = w i * K m (alpha i) x +
      w i * p (m-1) (alpha i)/(D+alpha i) * p m x := by
  unfold test
  have z := (denom hd i).ne'
  field_simp
  linear_combination w i * cross hm i x

theorem hit (hd : 2 < D) (hm : 257 ∣ m+1) (i : Fin 256) :
    test D m i (alpha i) = (m:ℝ)+1 := by
  rw [split hd hm,grid hm,mul_zero,add_zero,at_center hm]

end
end MooreGap.Cage.Mass
