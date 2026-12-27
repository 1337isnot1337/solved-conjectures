import Definitions.Def_Prove2MeErdosReveszNewSite

open Filter MeasureTheory Prove2MeErdosReveszNewSite
open scoped Topology

theorem Prove2MeErdosReveszNewSite.max_and_limsup
    (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᵐ ω ∂(walkLaw d hd), ∀ a : ℕ, a ≤ 1 →
        ∃ W : ℕ → ℕ, IsWaitSequence ω a W ∧
          Tendsto (fun n : ℕ => (runningMax a W n : ℝ) / waitScale d n) atTop (𝓝 C) ∧
          Filter.limsup (fun n : ℕ => (W n : ℝ) / waitScale d n) atTop = C := by sorry
