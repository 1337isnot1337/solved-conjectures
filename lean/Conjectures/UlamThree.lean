import Conjectures.UlamRandom
import Conjectures.UlamDense
import Conjectures.UlamCompare
import Conjectures.UlamStarPiece

/-! A common piece pays for one of two transitions, uniformly in the
edge count of the three systems. -/

namespace Ulam
open Finset Filter
open scoped Classical
noncomputable section

theorem three : ∃ c : ℝ, 0 < c ∧ ∀ {n m : ℕ} {H : Fin 3 → System (Fin n)},
    Inputs H m → 1 < n → 0 < m →
    ∃ F, Piece H F ∧ (c * need m ((n:ℝ)^2) ((n:ℝ)^(3/2:ℝ)) ≤ F.card ∨
      c * need m ((n:ℝ)^(9/4:ℝ)) ((n:ℝ)^(3/2:ℝ)) ≤ F.card) := by
  obtain ⟨K,pK,all⟩ := dense
  let c := min K (1/2)
  have pc : 0 < c := lt_min pK (by norm_num)
  have c₁ : c ≤ K := min_le_left _ _
  have c₂ : c ≤ 1/2 := min_le_right _ _
  refine ⟨c,pc,?_⟩
  intro n m H h hn hm
  have pn : 0 < (n:ℝ) := by positivity
  have pm : 0 < (m:ℝ) := by positivity
  rcases le_total m (n^2) with low|above
  · obtain ⟨F,hF,size⟩ := star_piece (by decide) h hm
    refine ⟨F,hF,Or.inl ?_⟩
    have est := star_cost pm pn (by exact_mod_cast low)
    exact (mul_le_mul_of_nonneg_left est pc.le).trans
      ((mul_le_mul_of_nonneg_right c₂ (by positivity)).trans (by linarith only [size]))
  rcases le_total ((n:ℝ)^(9/4:ℝ)) (m:ℝ) with large|below
  · obtain ⟨F,hF,size⟩ := random h (by decide) hm
    refine ⟨F,hF,Or.inr ?_⟩
    have est := random_cost pm pn large
    exact (mul_le_mul_of_nonneg_left est pc.le).trans
      ((mul_le_mul_of_nonneg_right (show c ≤ 1 by linarith) (by positivity)).trans
        (by rw [one_mul]; exact size))
  obtain ⟨F,hF,size⟩ := all h (by decide) hn above
  refine ⟨F,hF,?_⟩
  rcases le_total ((m:ℝ)^(3/2:ℝ)/n^(5/2:ℝ)) ((m:ℝ)^(1/3:ℝ)) with left|right
  · rw [min_eq_left left] at size
    exact Or.inl ((mul_le_mul_of_nonneg_left (dense_first pm pn (by exact_mod_cast above))
      pc.le).trans ((mul_le_mul_of_nonneg_right c₁ (by positivity)).trans size))
  · rw [min_eq_right right] at size
    exact Or.inr ((mul_le_mul_of_nonneg_left (dense_second pm pn below) pc.le).trans
      ((mul_le_mul_of_nonneg_right c₁ (by positivity)).trans size))

end
end Ulam
