import Mathlib

namespace Prove2MeErdosHanani

-- Series positions start at 1. The first support position is n 0.
def IsLSeries (δ : ℝ) (a : ℕ → ℝ) (n : ℕ → ℕ) : Prop :=
  0 < δ ∧ StrictMono n ∧ (∀ i, 0 < n i) ∧
    (∀ j, 0 ≤ a j) ∧ (∀ i, δ ≤ a (n i)) ∧
    ∀ j, j ∉ Set.range n → a j = 0

noncomputable def cesaroMean (a ε : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 k, ε j * a j) / (N : ℝ)

def cesaroAttainable (a : ℕ → ℝ) : Set ℝ :=
  {t | ∃ ε : ℕ → ℝ, (∀ j, ε j = -1 ∨ ε j = 1) ∧
    Filter.Tendsto (cesaroMean a ε) Filter.atTop (nhds t)}

end Prove2MeErdosHanani
