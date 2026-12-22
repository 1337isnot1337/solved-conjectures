import Conjectures.GrinshpanRatio
import Conjectures.GrinshpanPolynomial

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

def row {R : Type} [CommRing R] (f g : PowerSeries R) (p : ℕ) : PowerSeries R :=
  if p = 0 then 1 else mk fun m => coeff (m+p+1) (remainder f g p 1)

theorem row_coeff {R : Type} [CommRing R] (f g : PowerSeries R) (hp : 0 < p) (m : ℕ) :
    coeff m (row f g p) = coeff (m+p+1) (remainder f g p 1) := by
  rw [row,ite_eq_right hp.ne',coeff_mk]

abbrev target := row koebe inverse

theorem target_coeff (hp : 0 < p) (m : ℕ) : coeff m (target p) = w p m := by
  rw [target,row_coeff _ _ hp,explicit Nat.zero_lt_one hp,ite_eq_left (by omega),w]

theorem target_convex (hp : 2 ≤ p) : Convex (target p) := by
  have hp' : 0 < p := by omega
  refine convex_of_bounds ?_ ?_ ?_
  · rw [target_coeff hp']
    exact (w_pos hp' _).le
  · rw [target_coeff hp',target_coeff hp',w_step hp' 0,mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (w_pos hp' _).le
    have he : (p:ℝ) = (p-2:ℕ)+2 := by exact_mod_cast (Nat.sub_add_cancel hp).symm
    rw [he,Nat.cast_zero]
    exact ratio_two (by positivity)
  intro m
  simp only [target_coeff hp']
  rw [w_step hp' (m+1),w_step hp' m]
  have he : (p:ℝ) = (p-2:ℕ)+2 := by exact_mod_cast (Nat.sub_add_cancel hp).symm
  push_cast
  have h := ratio_convex (p:=((p-2:ℕ):ℝ)) (m:=(m:ℝ)) (by positivity) (by positivity)
  rw [← he] at h
  nlinarith only [mul_le_mul_of_nonneg_left h (w_pos hp' m).le]

theorem first_of_rows (h : ∀ p, 0 < p → p ≤ P → Major (row f g p) (target p))
    (hinv : ∀ n, coeff n (initial f g n) = coeff n X) (hf : constantCoeff f = 0) :
    First f g koebe inverse P := by
  intro p hp hP n
  by_cases hn : n ≤ p
  · have he : coeff n (initial f (g^1) p) = coeff n X := by
      rw [pow_one,initial_low hf hn,hinv]
    have ht := coordinate f g p 1 n
    rw [he,coeff_X] at ht
    have hz : (-1:ℂ)^(p-1) * coeff n (remainder f g p 1) = 0 :=
      add_left_cancel (ht.symm.trans (add_zero _).symm)
    have h0 := (mul_eq_zero.mp hz).resolve_left (by simp)
    rw [h0,norm_zero,explicit Nat.zero_lt_one hp,ite_eq_right (not_lt_of_ge hn)]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show p+1 ≤ n by omega)
  have h' := h p hp hP m
  rw [target,row_coeff _ _ hp,row_coeff _ _ hp,show m+p+1=n by omega] at h'
  exact h'

end
end Grinshpan
