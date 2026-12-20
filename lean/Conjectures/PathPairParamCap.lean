import Conjectures.PathPairTest

/-! The degree demanded by the upper construction on the test order fits
below k for every fixed positive slack. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real

theorem test_graph (up : Upper) {ε : ℝ} (pe : 0 < ε) (small : ε ≤ 1/4) :
    ∀ᶠ k : ℕ in atTop,
      ∃ G : SimpleGraph (Fin (test ε k)), PathPairable G ∧ G.maxDegree ≤ k := by
  have grows : Tendsto (test ε) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop b,test_size pe small] with k hk h
    exact hk.trans h.1.le
  filter_upwards [test_size pe small,log_large 2,eventually_gt_atTop 0,
    grows.eventually (up (ε/2) (by positivity))] with k h big pk draw
  obtain ⟨G,pair,cap⟩ := draw (test_even ε k)
  have lower : log k ≤ log (log (test ε k)) := log_le_log (by positivity) h.2.2.1
  have pos : 0 < log (log (test ε k)) := by linarith
  refine ⟨G,pair,?_⟩
  suffices (G.maxDegree:ℝ) ≤ k by exact_mod_cast this
  refine cap.trans ?_
  rw [D,← mul_div_assoc,div_le_iff₀ pos]
  calc
    _ ≤ (1+ε/2)*((1-ε/2)*k*log k) :=
      mul_le_mul_of_nonneg_left h.2.2.2 (by positivity)
    _ ≤ k*log k := by
      have err := mul_nonneg (sq_nonneg ε) (show 0 ≤ k*log k from
        mul_nonneg (Nat.cast_nonneg _) (by linarith))
      linarith only [err]
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg _)

end
end PathPair
