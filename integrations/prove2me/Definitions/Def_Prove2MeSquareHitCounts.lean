import Mathlib

namespace Prove2MeSquareHitCounts

noncomputable def mass (I : Finset ℕ) (w : ℕ → ℕ) : ℝ :=
  ∑ m ∈ I, (w m : ℝ) / (m : ℝ) ^ 2

noncomputable def countHits (a₀ : ℕ) (I : Finset ℕ) (w : ℕ → ℕ) (n : ℕ) : ℕ :=
  {m | m ∈ I ∧ ∃ a b : ℕ, a₀ ≤ a ∧ b < w m ∧ n = a * m ^ 2 + b}.ncard

noncomputable def tailProb (a₀ : ℕ) (I : Finset ℕ) (w : ℕ → ℕ) (X : ℕ) (η : ℝ) : ℝ :=
  ({n : ℕ | n ∈ Set.Icc 1 X ∧ η * mass I w ≤
    |(countHits a₀ I w n : ℝ) - mass I w|}.ncard : ℝ) / X

end Prove2MeSquareHitCounts
