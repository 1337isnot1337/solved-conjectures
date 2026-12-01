import Mathlib

namespace Prove2MeRevisedTanZhou

open scoped BigOperators ENNReal

def scale (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range n, (a j+2)*(a j+1)

def Q (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  scale a n*(a n+2)

noncomputable def center (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, 1/(Q a j : ℝ)

noncomputable def value (a : ℕ → ℕ) : ℝ :=
  ∑' j : ℕ, 1/(Q a j : ℝ)

def approximatedSet (ψ : ℕ → ℝ) : Set ℝ :=
  {x | x ∈ Set.Ioc (0:ℝ) 1 ∧ ∃ a : ℕ → ℕ, value a=x ∧
    ∀ N : ℕ, ∃ n ≥ N, |x-center a (n+1)| < ψ (Q a n)/(Q a n : ℝ)}

noncomputable def lowerOrder (ψ : ℕ → ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun q : ℕ => ENNReal.ofReal (-Real.log (ψ q)/Real.log (q : ℝ)))
    Filter.atTop

end Prove2MeRevisedTanZhou
