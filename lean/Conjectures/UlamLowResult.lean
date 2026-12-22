import Conjectures.UlamLowOutcome
import Conjectures.UlamLowGlue
import Conjectures.UlamLowSelect

namespace Ulam.Low
open Finset Function PCF Moment UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n k : ℕ} {S : Fin k → Side n} {u v w : Fin k → ℝ}
    {H : Fin k → System (Fin n)}

/-- Match the outer coordinates by random permutations, then keep a
maximal family of witnesses with distinct middle coordinates. -/
theorem piece (hk : 0 < k) (hn : 8 ≤ n) (b : Caps S u v w) (part : ∀ i, Partite (S i))
    (sub : ∀ i, ∀ e ∈ S i, edge e ∈ H i) :
    ∃ F, Piece H F ∧ 1 ≤ k * (4^k * ∑ i, bill S u v w i) * F.card := by
  obtain ⟨ω,pos,d⟩ := outcome hk hn b
  obtain ⟨J,m,good,size⟩ := select hk (by omega) (winners S ω)
  obtain ⟨F,p,h⟩ := glue ⟨0,hk⟩ part sub m good
  refine ⟨F,p,?_⟩
  rw [h]
  have a : 0 < ((winners S ω).card:ℝ)^2 := by positivity
  apply le_of_mul_le_mul_left _ a
  rw [mul_one]
  refine size.trans ((mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (k:ℝ)*J.card)).trans ?_)
  unfold rate
  exact le_of_eq (by ring)

end
end Ulam.Low
