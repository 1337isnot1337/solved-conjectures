import Conjectures.CliqueFreePackingSharpTerminal
import Conjectures.CliqueFreePackingSharpContext

/-! At the stopping time, the run invariants imply all quantitative
hypotheses needed for the simultaneous completion theorem. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

open Real Filter Iteration

theorem finish {η : ℝ} (hη : 0 < η) (hs : η ≤ 1/30) :
    ∀ᶠ d : ℝ in atTop, ∀ {C α : ℝ} {n : ℕ} {r X U μ θ : ℝ} {k T : ℕ},
      Level C η α n d r X U μ θ k → Clock X r θ T →
      ∀ {B V : Type} [Fintype B] [Fintype V] (G : SimpleGraph V) (parts : B → Finset V),
      (∀ v, ∃! b, v ∈ parts b) →
      (∀ b t, b ≠ t → ∀ u ∈ parts t, ∀ v ∈ parts b, ∀ v' ∈ parts b,
        G.Adj v u → G.Adj v' u → v = v') →
      Degree G d → ∀ (D : B → Board k V) (f : Weights B k V),
      Run G parts D f (design d r X η α θ k) U η T →
      ∃ P : Fin k → Set V, (∀ v, ∃! i, v ∈ P i) ∧
        (∀ i b, ∃! v, v ∈ P i ∧ v ∈ parts b) ∧
        (∀ i, (P i).Pairwise fun v u => ¬ G.Adj v u) := by
  filter_upwards [Sharp.terminal hη hs] with d complete
  intro C α n r X U μ θ k T s c B V _ _ G parts unique matching degree D f run
  have ctx := s.context c le_rfl run
  have hm : CoverMatching G D := by simpa only [CoverMatching,run.part] using matching
  have hu : ∀ v, ∃! b, v ∈ (D b).part := by simpa only [run.part] using unique
  have hh : 1000 ≤ log d := s.log_pos.trans_eq s.log_eq.symm
  have hp : survival θ T ≤ 1/(log d)^4 := by rw [s.log_eq]; exact c.stop.1
  obtain ⟨P,covers,transversals,indep⟩ := complete G D f (survival θ T) (T*(θ/r^12)) hh
    run.safe hm hu degree s.order_le hp (s.prob T).1 ctx.live ctx.supplied ctx.upper
    (fun i => (ctx.tiny i).trans_eq s.weight)
    (fun i => ((run.cap i).trans s.load_upper).trans_eq s.log_eq.symm)
  exact ⟨P,covers,by simpa only [run.part] using transversals,indep⟩

end
end CliqueFreePacking.Sharp
