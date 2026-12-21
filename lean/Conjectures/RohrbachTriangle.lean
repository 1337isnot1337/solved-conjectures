import Conjectures.RohrbachCells

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


variable {R : ℕ}

theorem cell (w : ℕ → ℝ) (hi : i < j) (hr : r < R) :
    (∑ t ∈ range R, flat R w (i*R+t) * flat R w (j*R+r-(i*R+t))) =
    ↑(r+1:ℕ) * (w i * w (j-i)) + ↑(R-(r+1):ℕ) * (w i * w (j-1-i)) := by
  conv_lhs =>
    enter [1]
    rw [← Nat.add_sub_of_le (show r+1 ≤ R from hr)]
  rw [sum_range_add]
  congr 1
  · rw [sum_congr (s₂:=range (r+1)) (g:=fun _ => w i * w (j-i)) rfl
      (fun t ht => by
        have := mem_range.mp ht
        rw [flat_at w i (show t < R by omega),no_carry w hi.le hr (by omega)]),
        sum_const,card_range,nsmul_eq_mul]
  rw [sum_congr (s₂:=range (R-(r+1))) (g:=fun _ => w i * w (j-1-i)) rfl
    (fun t ht => by
      have := mem_range.mp ht
      rw [flat_at w i (show r+1+t < R by omega),carry w hi hr this]),
      sum_const,card_range,nsmul_eq_mul]

/-- The two possible carries give linear interpolation between
neighboring convolution coefficients. -/
theorem triangle (w : ℕ → ℝ) (j : ℕ) (hr : r < R) :
    square (flat R w) (j*R+r) =
    ↑(r+1:ℕ) * square w j + ↑(R-(r+1):ℕ) * prev w j := by
  rw [square,add_assoc _ r 1,sum_range_add,split_sum]
  have he : (∑ t ∈ range (r+1), flat R w (j*R+t) * flat R w (j*R+r-(j*R+t))) =
      ↑(r+1:ℕ) * (w j * w (j-j)) := by
    rw [sum_congr (s₂:=range (r+1)) (g:=fun _ => w j * w (j-j)) rfl
      (fun t ht => by
        have := mem_range.mp ht
        rw [flat_at w j (show t < R by omega),no_carry w le_rfl hr (by omega)]),
        sum_const,card_range,nsmul_eq_mul]
  rw [he,sum_congr (s₂:=range j) rfl (fun i hi => cell w (mem_range.mp hi) hr),
    sum_add_distrib,← mul_sum,← mul_sum,square,sum_range_succ,prev]
  ring

end
end Rohrbach
