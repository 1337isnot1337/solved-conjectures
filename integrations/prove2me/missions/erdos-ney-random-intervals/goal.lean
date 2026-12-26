import Definitions.Def_Prove2MeErdosNeyRandomIntervals

open Filter MeasureTheory Prove2MeErdosNeyRandomIntervals
open scoped Topology

theorem Prove2MeErdosNeyRandomIntervals.crossings_at_zero
    (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p ≤ 1)
    (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    let W := gapSum p q u
    let A := critical p q
    (∀ᵐ ω ∂drawLaw,
      let C := changeCount p q u ω
      (Tendsto C atTop atTop ↔ Tendsto W atTop atTop) ∧
      (Tendsto W atTop atTop →
        Tendsto (fun t => (C t : ℝ) / (2 * W t)) atTop (𝓝 1)) ∧
      (¬ Tendsto W atTop atTop →
        ∀ᶠ t in atTop, (white p q u ω t 0 = true ↔ ¬ Summable u))) ∧
    (∀ a c : ℝ, 0 < a → HasLogLogProfile u a c →
      (Tendsto W atTop atTop ↔ a < A ∨ (a = A ∧ c ≤ 2 * A))) := by sorry
