import Conjectures.SumCurveCurve

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

theorem Profile.shift_mass (h : Profile n w) (hi : n+i ≤ m) :
    total m (translate i w) = total n w := by
  rw [← h.total_eq (show n ≤ m-i by omega),total,total]
  conv_lhs => rw [← Nat.add_sub_of_le (by omega : i ≤ m),sum_range_add]
  have hz : (∑ j ∈ range i, translate i w j) = 0 :=
    sum_eq_zero fun _ hj => translate_zero _ (mem_range.mp hj)
  rw [hz,zero_add]
  exact sum_congr rfl fun j _ => by
    rw [translate,ite_eq_left (by omega : i ≤ i+j),show i+j-i=j by omega]

theorem Profile.total_square (h : Profile n w) :
    total (2*n) (Rohrbach.square w) = (total n w)^2 := by
  rw [total,sum_congr rfl fun i hi => padded_square w (mem_range.mp hi),sum_comm]
  simp_rw [← mul_sum]
  rw [← sum_subset (s₁:=range n) (range_mono (show n ≤ 2*n by omega)) (by
    intro i _ hi
    rw [h.stop i (by simpa using hi),zero_mul])]
  rw [sq,total,sum_mul]
  exact sum_congr rfl fun i hi => congrArg (w i * ·)
    (h.shift_mass (by have := mem_range.mp hi;omega : n+i ≤ 2*n))

theorem Profile.window (h : Profile n w) (m : ℕ) :
    Profile (n+m) (Rohrbach.window m w) := by
  refine ⟨window_pos h.pos m,fun i hi => sum_eq_zero fun t ht => ?_⟩
  have := mem_range.mp ht
  rw [translate,ite_eq_left (by omega : t ≤ i),h.stop _ (by omega)]

theorem Profile.window_mass (h : Profile n w) (m : ℕ) :
    total (n+m) (Rohrbach.window m w) = m*total n w := by
  rw [total]
  simp only [Rohrbach.window]
  rw [sum_comm]
  change ∑ t ∈ range m, total (n+m) (translate t w) = _
  rw [sum_congr rfl (fun t ht => h.shift_mass
    (by have := mem_range.mp ht;omega : n+t ≤ n+m)),sum_const,card_range,nsmul_eq_mul]

end
end SumCurve
