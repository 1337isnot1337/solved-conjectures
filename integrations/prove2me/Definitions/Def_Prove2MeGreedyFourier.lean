import Mathlib

namespace Prove2MeGreedyFourier

noncomputable def bernoulli (t : ℝ) : ℝ :=
  let u := Int.fract t
  u^2-u+1/6

noncomputable def energy (x : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, bernoulli (t-x j)

def Greedy (x : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ t : ℝ, energy x n (x n) ≤ energy x n t

noncomputable def fourierSum (x : ℕ → ℝ) (n l : ℕ) : ℂ :=
  ∑ j ∈ Finset.range n, Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (x j : ℂ))

noncomputable def weightedSum (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, ‖fourierSum x n (j+1)‖ / (j+1 : ℕ)

noncomputable def distToInteger (t : ℝ) : ℝ :=
  min (Int.fract t) (1 - Int.fract t)

end Prove2MeGreedyFourier
