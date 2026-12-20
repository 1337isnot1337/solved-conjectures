import Conjectures.UlamTwoOverlap
import Conjectures.UlamPairDone
import Conjectures.UlamAllExamples
import Conjectures.UlamEmbedResult

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

open Real Filter

/-- Matching upper and lower bounds for the largest guaranteed common
subsystem, uniformly over all feasible positive edge counts. -/
theorem two_common :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ n.choose 3 →
      (∀ H : Fin 2 → System (Fin n), Inputs H m →
        ∃ F, Piece H F ∧ c*twoRate n (sqrt ((m:ℝ)/n)) ≤ F.card) ∧
      ∃ H : Fin 2 → System (Fin n), Inputs H m ∧
        ∀ F, Piece H F → (F.card:ℝ) ≤ C*twoRate n (sqrt ((m:ℝ)/n)) := by
  obtain ⟨c,pc,h⟩ := two_overlap embedding (Pairs.small_pairs embedding)
  obtain ⟨C,pC,b⟩ := two_examples
  refine ⟨c,C,pc,pC,?_⟩
  filter_upwards [h,b] with n both ex
  intro m pos cap
  exact ⟨fun _ inputs => both inputs pos,ex m pos cap⟩

end
end Ulam
