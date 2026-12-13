import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Ruzsa's question on uniform sets: the coloring statement

This file fixes the statement of the coloring theorem in
`results/ruzsa-uniform-progressions/coloring.md`.

For a fixed `H ≥ 3` and all large `N`, the integers in `[1, N]` admit a coloring
with at most `exp (C_H log N / log log N)` colors such that, for every progression
`u + j d` with `d ≠ 0`, among the positions `0 ≤ j ≤ H` whose terms lie in `[1, N]`
at most one unordered pair of distinct positions receives equal colors.

The proof is in `RuzsaUniformColoringMain.lean`.
-/

namespace RuzsaUniform

/-- Among the positions `0 ≤ j ≤ H` of the progression `u + j d` whose terms lie in
`[1, N]`, at most one unordered pair of distinct positions has equal colors.
Pairs are written `(i, j)` with `i < j`. -/
def AtMostOneRepeatedPair (H N : ℕ) (χ : ℤ → ℕ) : Prop :=
  ∀ u d : ℤ, d ≠ 0 → ∀ i j i' j' : ℕ, i < j → j ≤ H → i' < j' → j' ≤ H →
    (1 ≤ u + i * d ∧ u + i * d ≤ N) → (1 ≤ u + j * d ∧ u + j * d ≤ N) →
    (1 ≤ u + i' * d ∧ u + i' * d ≤ N) → (1 ≤ u + j' * d ∧ u + j' * d ≤ N) →
    χ (u + i * d) = χ (u + j * d) → χ (u + i' * d) = χ (u + j' * d) →
    i = i' ∧ j = j'

/-- The coloring theorem: for every `H ≥ 3` there is `C > 0` such that for all large `N`
some coloring of `[1, N]` with at most `exp (C log N / log log N)` colors has at most one
repeated pair on every progression of length `H + 1`. -/
def ColoringTheorem : Prop :=
  ∀ H : ℕ, 3 ≤ H → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ (K : ℕ) (χ : ℤ → ℕ), (∀ x : ℤ, 1 ≤ x → x ≤ N → χ x < K) ∧
      (K : ℝ) ≤ Real.exp (C * Real.log N / Real.log (Real.log N)) ∧
      AtMostOneRepeatedPair H N χ

end RuzsaUniform
