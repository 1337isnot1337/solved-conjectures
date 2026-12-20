import Conjectures.FourierPairsTrace

/-! One orientation of the matching score dominates the square of the directed edge count. -/

namespace FourierDim
open Finset
open scoped Classical
noncomputable section

variable {G : Type} (L : Finset G) (w : G → G → ℝ)

def directed := (L ×ˢ L).filter fun e => w e.1 e.2 ≠ 0

theorem count_edges :
    (directed L w).card = ∑ a ∈ L, ∑ b ∈ L, (edgeSign (w a b))^2 := by
  have h : ((directed L w).card:ℝ) = ∑ _ ∈ directed L w, (1:ℝ) := by simp
  rw [h,directed,sum_filter,sum_product]
  simp_rw [sign_sq]

def oneMark (x y : ℝ) := edgeSign x ^ 2 + 3*(edgeSign x * edgeSign y)

def walk (a b c d : G) := oneMark (w a b*w c d) (w a c*w b d)

theorem walk_bound : ((directed L w).card:ℝ)^2 ≤ totalFour L (walk w) := by
  let B := fun a b => edgeSign (w a b)
  have h := trace_pos L B
  have p : ((directed L w).card:ℝ)^2 =
      totalFour L (fun a b c d => edgeSign (w a b*w c d)^2) := by
    rw [count_edges,sq]
    simp only [sum_mul]
    simp only [totalFour,sign_mul,mul_pow,mul_sum]
  unfold walk oneMark
  rw [total_add,← p]
  apply le_add_of_nonneg_right
  convert mul_nonneg (by norm_num : (0:ℝ) ≤ 3) h using 1
  simp only [totalFour,sign_mul,mul_sum,B]

end
end FourierDim
