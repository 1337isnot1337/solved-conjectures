import Conjectures.SumCurveCore
import Conjectures.RohrbachTriangle

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

variable {R : ℕ}

def fine (R : ℕ) (w : ℕ → ℝ) (i : ℕ) := flat R w i / Real.sqrt R

theorem Profile.finer (h : Profile n w) (hr : 0 < R) : Profile (n*R) (fine R w) := by
  refine ⟨fun i => div_nonneg (h.pos _) (Real.sqrt_nonneg _),fun i hi => ?_⟩
  rw [fine,flat,h.stop _ ((Nat.le_div_iff_mul_le hr).mpr hi),zero_div]

theorem total_fine (hr : 0 < R) (n : ℕ) (w : ℕ → ℝ) :
    total (n*R) (fine R w) = total n w * Real.sqrt R := by
  unfold fine
  rw [total_div,total_flat]
  apply (div_eq_iff (by positivity : Real.sqrt R ≠ 0)).mpr
  rw [mul_assoc,← sq,Real.sq_sqrt (by positivity),mul_comm]

theorem Profile.last (h : Profile n w) (hi : 2*n ≤ i+1) : Rohrbach.square w i = 0 := by
  refine sum_eq_zero fun j hj => ?_
  by_cases ht : n ≤ j
  · rw [h.stop _ ht,zero_mul]
  rw [h.stop (i-j) (by omega),mul_zero]

theorem Profile.prev_total (h : Profile n w) :
    ∑ i ∈ range (2*n), min 1 (prev w i / 2) = score n w := by
  have hs : (∑ i ∈ range (2*n+1), min 1 (prev w i / 2)) = score n w := by
    rw [sum_range_succ',score]
    simp [prev,capped,Rohrbach.square]
  rw [sum_range_succ] at hs
  by_cases hn : n = 0
  · subst n;simp [score]
  have hx := h.last (show 2*n ≤ 2*n-1+1 by omega)
  rw [Rohrbach.square,show 2*n-1+1=2*n by omega] at hx
  have hp : prev w (2*n) = 0 := hx
  simpa [hp] using hs

theorem smooth_cap (hr : r < R) (w : ℕ → ℝ) (i : ℕ) :
    ((r+1:ℕ):ℝ)*capped w i + ((R-(r+1):ℕ):ℝ)*min 1 (prev w i / 2)
      ≤ (R:ℝ)*capped (fine R w) (i*R+r) := by
  have hp : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  rw [capped,capped]
  unfold fine
  rw [square_div,Real.sq_sqrt hp.le,triangle w i hr]
  rw [mul_min_of_nonneg _ _ hp.le]
  apply le_min
  · apply (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))).trans
    rw [Nat.cast_sub (show r+1 ≤ R from hr)]
    linarith
  apply (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))).trans
  exact le_of_eq (by field_simp)

end
end SumCurve
