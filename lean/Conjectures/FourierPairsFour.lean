import Conjectures.FourierPairsValues

/-! The finite fourth-trace inequality, with an explicit allowance for repeated vertices. -/

namespace FourierDim
open Finset
open scoped Classical
noncomputable section

variable {G : Type} (L : Finset G) (w : G → G → ℝ) [DecidableEq G]

theorem ordered_count : (ordered L w).card ≤ 24*(good L w).card := by
  have maps : ∀ q ∈ ordered L w, underlying q ∈ good L w :=
    fun _ h => mem_image_of_mem _ h
  have e : (ordered L w).card = ∑ _ ∈ ordered L w, (1:ℕ) := by simp
  rw [e,← sum_fiberwise_of_maps_to maps]
  rw [mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro Q hQ
  simpa using orderings L w Q hQ

theorem four_count (sym : ∀ a b, w a b = w b a) :
    (directed L w).card^2 ≤ 96*(good L w).card + 24*L.card^3 := by
  linarith only [all_count L w sym,repeated L w,ordered_count L w]

theorem four_sets (sym : ∀ a b, w a b = w b a) {m : ℕ}
    (edges : 2*m ≤ (directed L w).card) (size : 30*L.card^3 ≤ m^2) :
    m^2 ≤ 30*(good L w).card := by
  linarith only [four_count L w sym,Nat.pow_le_pow_left edges 2,size]

end
end FourierDim
