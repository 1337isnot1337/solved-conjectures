import Definitions.Def_Prove2MeErdosContractedZeros

open Filter Prove2MeErdosContractedZeros
open scoped Topology

theorem Prove2MeErdosContractedZeros.decay_counterexample :
    ∃ (Q w : ℝ → ℝ) (P : ℕ → Polynomial ℝ),
      (∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ x : ℝ, F (x : ℂ) = (Q x : ℂ)) ∧
      (∀ x : ℝ, Q (-x) = Q x) ∧ (∀ x : ℝ, 2 ≤ deriv (deriv Q) x) ∧
      MonotoneOn (fun x : ℝ => deriv Q x / x) (Set.Ioi 0) ∧
      (∀ x : ℝ, w x = Real.exp (-Q x)) ∧ IsWeight w ∧ HasErdosDecay w ∧
      IsMonicOrthogonal w P ∧
      (∀ n : ℕ, (P n).roots.card = n ∧ (P n).roots.Nodup) ∧
      ¬ Tendsto (fun n => arcFrequency (P n) (Real.pi / 3) (2 * Real.pi / 3))
        atTop (𝓝 (1 / 3 : ℝ)) := by sorry
