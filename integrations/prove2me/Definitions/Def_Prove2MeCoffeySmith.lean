import Mathlib

namespace Prove2MeCoffeySmith

noncomputable def germ (z : ℂ) : ℂ :=
  if z=0 then 0 else Complex.log ((z/(1-z))*riemannZeta (1/(1-z)))

noncomputable def coeff (n : ℕ) : ℝ := (iteratedDeriv n germ 0/(n.factorial : ℂ)).re

def Upper (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    |coeff n| ≤ C*(n : ℝ)^((-1 : ℝ)/2+ε)

def positiveLarge (ε : ℝ) : Set ℕ :=
  {n | 1 ≤ n ∧ (n : ℝ)^((-1 : ℝ)/2-ε) < coeff n}

def negativeLarge (ε : ℝ) : Set ℕ :=
  {n | 1 ≤ n ∧ coeff n < -(n : ℝ)^((-1 : ℝ)/2-ε)}

def PositiveFraction (S : Set ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    δ*n ≤ (Set.ncard (S ∩ Set.Icc 1 n) : ℝ)

end Prove2MeCoffeySmith
