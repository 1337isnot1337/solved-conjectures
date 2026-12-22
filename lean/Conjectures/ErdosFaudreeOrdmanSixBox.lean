import Conjectures.ErdosFaudreeOrdmanSixMean

namespace ErdosFaudreeOrdmanRectangle.Allocation.Six.Design
open Finset Lift Packing
noncomputable section

variable {i j k : Mask} {s t : ℝ}

theorem estimate (h : Bounds i j) (f : Bounds i k) (ne : j ≠ k)
    (hm : meet (masks 6) j k) (hs : 0 < s) (ht : 0 < t) (hu : s ≤ 1) (hv : t ≤ 1) :
    large 1 (demand (G i j) (B i j) s) s (1+(s+t)/2) *
      large 1 (demand (G i k) (B i k) t) t (1+(s+t)/2) ≤
        (adjusted v H j k * ((s+t)/2))^2 := by
  let m := (s+t)/2
  have b := demand_nn (G i k) t f.denom
  have a' : 0 ≤ amp s m := Real.sqrt_nonneg _
  have b' : 0 ≤ amp t m := Real.sqrt_nonneg _
  have x := r_nn i j
  have y := r_nn i k
  rw [large,large,one_mul,one_mul,mul_pow]
  calc
    _ ≤ R i j*s*amp s m * (R i k*t*amp t m) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (h.linear hs.le hu) a')
        (mul_le_mul_of_nonneg_right (f.linear ht.le hv) b')
        (mul_nonneg b b') (by positivity)
    _ = (R i j * R i k)*(s*t*amp s m*amp t m) := by ring
    _ ≤ (R i j * R i k)*(17/8*m^2) :=
      mul_le_mul_of_nonneg_left (amp_pair hs ht) (mul_nonneg x y)
    _ = (17/8 * R i j * R i k) * m^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (separation i ne hm) (sq_nonneg m)

theorem boxes (h : Bounds i j) (f : Bounds i k) (ne : j ≠ k)
    (hm : meet (masks 6) j k) (hs : 0 < s) (ht : 0 < t) (hu : s ≤ 1) (hv : t ≤ 1) :
    Box 1 1 (demand (G i j) (B i j) s) (demand (G i k) (B i k) t) s t
      (adjusted v H j k) 0 := by
  have a := demand_nn (G i j) s h.denom
  have b := demand_nn (G i k) t f.denom
  have x := small_le hs ht hu a (h.square hs.le hu)
  have y := small_le ht hs hv b (f.square ht.le hv)
  rw [add_comm t s] at y
  have p := estimate h f ne hm hs ht hu hv
  have pa : 0 ≤ adjusted v H j k := (sq_nonneg _).trans (bounds ne hm).cost
  refine ⟨?_,?_,?_,?_⟩
  · refine le_trans (mul_le_mul x y ?_ ?_) p
    · unfold small; positivity
    unfold large; positivity
  · exact (mul_le_mul_of_nonneg_right x (by unfold large; positivity)).trans p
  · exact (mul_le_mul_of_nonneg_left y (by unfold large; positivity)).trans p
  rw [zero_mul,add_zero]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,p⟩

end
end ErdosFaudreeOrdmanRectangle.Allocation.Six.Design
