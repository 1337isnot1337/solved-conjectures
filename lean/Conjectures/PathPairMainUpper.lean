import Conjectures.PathPairMainFit

/-! The main graph achieves the desired degree scale with any fixed
positive tolerance for the proportion of terminals left to the reserve. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real

theorem main_upper {ε δ : ℝ} (pe : 0 < ε) (pd : 0 < δ) (sd : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), (G.maxDegree:ℝ) ≤ (1+ε)*D n ∧
      ∀ (P : Type) [Fintype P] (x y : P → Fin n), Function.Injective (Sum.elim x y) →
        ∃ T : Finset P, (Fintype.card P:ℝ)-T.card ≤ 10*δ*n ∧
          Routes G (fun i : ↥T => x i) (fun i : ↥T => y i) := by
  let σ := min (ε/14) (1/100)
  have ps : 0 < σ := by unfold σ; positivity
  have small : σ ≤ 1/100 := min_le_right _ _
  have he : 14*σ ≤ ε := by linarith only [show σ ≤ ε/14 from min_le_left _ _]
  refine Tuning.fit ps small he pd sd
    (log_pos (show 1 < 1+σ by linarith)) ps ?_
  rw [exp_log (by positivity),← div_eq_inv_mul,div_le_iff₀ (by positivity)]
  nlinarith

end
end PathPair
