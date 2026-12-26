import Mathlib

namespace Prove2MeBollobasErdosFixedIrrational

def BelowThreshold (α d : ℝ) (i j : ℕ) : Prop :=
  Int.fract (α * ((i : ℝ) - (j : ℝ)) ^ 2) < d

def simultaneous (α d : ℝ) (p i j : ℕ) : Set ℕ :=
  {t ∈ Set.Icc 1 p | BelowThreshold α d t i ∧ BelowThreshold α d t j}

noncomputable def codegree (α d : ℝ) (p i j : ℕ) : ℕ :=
  (simultaneous α d p i j \ {i, j}).ncard

open scoped Classical in
noncomputable def shortPaths (α d : ℝ) (p i j : ℕ) : ℕ :=
  codegree α d p i j + (if i ≠ j ∧ BelowThreshold α d i j then 1 else 0)

def AllThreeRatesSatisfy (α d : ℝ) (p i j : ℕ) (P : ℝ → Prop) : Prop :=
  P (((simultaneous α d p i j).ncard : ℝ) / (p : ℝ)) ∧
  P ((codegree α d p i j : ℝ) / (p : ℝ)) ∧
  P ((shortPaths α d p i j : ℝ) / (p : ℝ))

noncomputable def halfPeriodBias (d : ℝ) : ℝ :=
  let r := min d (1 - d)
  if r ≤ 1 / 4 then r ^ 2 / 2 else r / 2 - 1 / 16 - r ^ 2 / 2

def HasArbitrarilyLargePairs (c : ℝ) (P : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ K : ℕ, ∃ k p i j : ℕ,
    K < k ∧ p = ⌊c * (k : ℝ)⌋₊ ∧ k < p ∧
    1 ≤ i ∧ i < j ∧ j ≤ p ∧ P k p i j

end Prove2MeBollobasErdosFixedIrrational
