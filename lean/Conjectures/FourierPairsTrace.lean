import Conjectures.FourierPairsSigns

/-! A cyclic reindexing of fourfold sums and the positive fourth trace. -/

namespace FourierDim
open Finset
open scoped Classical
noncomputable section

variable {G : Type} (L : Finset G)

def totalFour (F : G → G → G → G → ℝ) :=
  ∑ a ∈ L, ∑ b ∈ L, ∑ c ∈ L, ∑ d ∈ L, F a b c d

theorem total_add (F H : G → G → G → G → ℝ) :
    totalFour L (fun a b c d => F a b c d + H a b c d) = totalFour L F + totalFour L H := by
  simp only [totalFour,sum_add_distrib]

theorem cycle (F : G → G → G → G → ℝ) :
    totalFour L (fun a b c d => F a c d b) = totalFour L F := by
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]

theorem trace_pos (B : G → G → ℝ) :
    0 ≤ totalFour L (fun a b c d => B a b * B c d * (B a c * B b d)) := by
  rw [← cycle]
  apply sum_nonneg
  intro a _
  apply sum_nonneg
  intro b _
  have h := sq_nonneg (∑ c ∈ L, B a c * B c b)
  rw [sq,sum_mul_sum] at h
  refine h.trans_eq (sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_)
  ring

end
end FourierDim
