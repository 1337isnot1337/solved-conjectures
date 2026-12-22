import Conjectures.UlamManyBoost
import Conjectures.UlamManyTail
import Conjectures.UlamManyHit

/-! The simultaneous estimate when two systems have small sets meeting a positive fraction of their edges. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


theorem concentrated (hk : 4 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {H : Fin k → System (Fin n)},
      Inputs H m → 0 < m → Window k n m →
      ∀ i j : Fin k, i ≠ j → Concentrated k n m (H i) → Concentrated k n m (H j) →
      ∃ F, Piece H F ∧ s m * log n ≤ F.card := by
  filter_upwards [boost_margin hk,eventually_gt_atTop 1] with n margin hn
  intro m H h hm win i j ne first second
  have pn : 1 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨D,ds,into,large⟩ := boost hk pn (h i).1 (h j).1 first second
  obtain ⟨F,g,size⟩ := complete h (by omega) ne ds into
  refine ⟨F,g,?_⟩
  have total := margin hm win
  have eq : p n m ^ (k-1) = p n m * p n m ^ (k-2) := by
    rw [← pow_succ',show k-2+1 = k-1 by omega]
  rw [eq] at total
  linarith only [size,total,mul_le_mul_of_nonneg_right large
    (show 0 ≤ p n m ^ (k-2) by unfold p; positivity)]

end
end Ulam.Many
