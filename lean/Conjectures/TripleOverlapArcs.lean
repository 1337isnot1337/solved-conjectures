import Conjectures.ABSSScore

/-! Bound a weighted sum of conflicts by first fixing the guest endpoint. -/

namespace ABSS.Round
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  (A : Round S) {a : Cell V}

theorem sum_by_row (va : S.allowed a) (U : Finset (Cell V)) (T : Finset V)
    (sub : U ⊆ S.clash a) (maps : ∀ c ∈ U, c.1 ∈ T)
    (f : Cell V → ℝ) (g : V → ℝ)
    (nn : ∀ y, 0 ≤ g y) (bound : ∀ c ∈ U, f c ≤ g c.1) :
    ∑ c ∈ U, f c ≤ A.Q * ∑ y ∈ T, g y := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) maps,mul_sum]
  apply sum_le_sum
  intro y _
  have size : ((U.filter fun c => c.1 = y).card:ℝ) ≤ A.Q := by
    apply le_trans _ (S.clash_line_size A.sh va false y)
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))
  refine le_trans (sum_le_sum (g := fun _ => g y) ?_) ?_
  · intro c h
    obtain ⟨cu,cy⟩ := mem_filter.mp h
    exact (bound c cu).trans_eq (congrArg g cy)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right size (nn y)

end
end ABSS.Round
