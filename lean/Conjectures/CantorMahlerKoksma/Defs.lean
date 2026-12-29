import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.EReal.Basic

/-!
# Definitions: heights, approximation exponents, digit sets and packing dimension

The height is the largest absolute coefficient. The exponents `w_n` and `w_n^*` follow
Definitions E.4 and E.12 of Bugeaud's *Distribution modulo one and Diophantine approximation*;
`e_n` and `e_n^*` are their versions in exact degree `n`. All four are suprema in the extended reals.
-/

namespace CantorMahlerKoksma

open Polynomial Set
open scoped ENNReal NNReal

noncomputable section

/-- The naive height of an integer polynomial: the largest absolute value of a coefficient. -/
def height (P : ℤ[X]) : ℕ := P.support.sup fun i => (P.coeff i).natAbs

/-- The primitive integer polynomial proportional to the minimal polynomial over `ℚ` of a real
number (zero for a transcendental number). -/
def intMinpoly (α : ℝ) : ℤ[X] :=
  (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)).primPart

/-- The height of a real algebraic number. -/
def algHeight (α : ℝ) : ℕ := height (intMinpoly α)

/-- The degree of a real algebraic number. -/
def algDegree (α : ℝ) : ℕ := (minpoly ℚ α).natDegree

/-- `w_n(ξ)`: the supremum of the real `w` for which infinitely many integer polynomials of degree
at most `n` satisfy `0 < |P(ξ)| ≤ H(P)^(-w)`. -/
def wExp (n : ℕ) (ξ : ℝ) : EReal :=
  ⨆ w ∈ {w : ℝ | {P : ℤ[X] | P.natDegree ≤ n ∧ 0 < |aeval ξ P| ∧
    |aeval ξ P| ≤ (height P : ℝ) ^ (-w)}.Infinite}, (w : EReal)

/-- `w_n^*(ξ)`: the supremum of the real `v` for which infinitely many real algebraic numbers of
degree at most `n` satisfy `0 < |ξ - α| ≤ H(α)^(-v-1)`. -/
def wStar (n : ℕ) (ξ : ℝ) : EReal :=
  ⨆ v ∈ {v : ℝ | {α : ℝ | IsAlgebraic ℚ α ∧ algDegree α ≤ n ∧ 0 < |ξ - α| ∧
    |ξ - α| ≤ (algHeight α : ℝ) ^ (-v - 1)}.Infinite}, (v : EReal)

/-- `e_n(ξ)`: as `w_n`, restricted to primitive irreducible polynomials of degree exactly `n`. -/
def eExp (n : ℕ) (ξ : ℝ) : EReal :=
  ⨆ w ∈ {w : ℝ | {P : ℤ[X] | P.IsPrimitive ∧ Irreducible P ∧ P.natDegree = n ∧ 0 < |aeval ξ P| ∧
    |aeval ξ P| ≤ (height P : ℝ) ^ (-w)}.Infinite}, (w : EReal)

/-- `e_n^*(ξ)`: as `w_n^*`, restricted to real algebraic numbers of degree exactly `n`. -/
def eStar (n : ℕ) (ξ : ℝ) : EReal :=
  ⨆ v ∈ {v : ℝ | {α : ℝ | IsAlgebraic ℚ α ∧ algDegree α = n ∧ 0 < |ξ - α| ∧
    |ξ - α| ≤ (algHeight α : ℝ) ^ (-v - 1)}.Infinite}, (v : EReal)

/-- The set `K` of all sums `∑_{i ≥ 1} a_i b^{-i}` with digits in `A`. -/
def digitSet (b : ℕ) (A : Finset ℕ) : Set ℝ :=
  {x | ∃ a : ℕ → ℕ, (∀ i, a i ∈ A) ∧ x = ∑' i : ℕ, (a (i + 1) : ℝ) / (b : ℝ) ^ (i + 1)}

/-- `𝒟 = {d : c d ∈ A - A}`. -/
def digitDiffs (A : Finset ℕ) (c : ℕ) : Set ℤ :=
  {d | ∃ a ∈ A, ∃ a' ∈ A, (c : ℤ) * d = (a : ℤ) - a'}

/-- Condition (1) of the text, for a base `b ≥ 2` and a digit set `A ⊆ {0, …, b-1}`: the integer
`c ≥ 1` is coprime to `b`, and `𝒟` contains `1` and represents every residue modulo `b`. -/
structure DigitCondition (b : ℕ) (A : Finset ℕ) (c : ℕ) : Prop where
  two_le : 2 ≤ b
  subset : ∀ a ∈ A, a < b
  pos : 0 < c
  coprime : c.Coprime b
  one_mem : (1 : ℤ) ∈ digitDiffs A c
  residues : ∀ r : ℤ, ∃ d ∈ digitDiffs A c, d ≡ r [ZMOD b]

/-- The packing premeasure of dimension `d` of a set of real numbers: the limit as `δ → 0` of the
supremum of `∑ (diam B)^d` over finite families of disjoint closed balls of radius at most `δ`
centred in the set. Finite families give the same supremum as countable ones. -/
def packingPre (d : ℝ) (F : Set ℝ) : ℝ≥0∞ :=
  ⨅ (δ : ℝ) (_ : 0 < δ), ⨆ (s : Finset (ℝ × ℝ))
    (_ : (∀ p ∈ s, p.1 ∈ F ∧ 0 < p.2 ∧ p.2 ≤ δ) ∧
      (s : Set (ℝ × ℝ)).PairwiseDisjoint fun p => Metric.closedBall p.1 p.2),
    ∑ p ∈ s, ENNReal.ofReal ((2 * p.2) ^ d)

/-- The packing measure: the infimum of `∑ packingPre d (U i)` over countable covers. -/
def packingMeasure (d : ℝ) (F : Set ℝ) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set ℝ) (_ : F ⊆ ⋃ i, U i), ∑' i, packingPre d (U i)

/-- The packing dimension: the supremum of the `d ≥ 0` for which the packing measure is infinite,
in the same form as Mathlib's `dimH`. -/
def packingDim (F : Set ℝ) : ℝ≥0∞ :=
  ⨆ (d : ℝ≥0) (_ : packingMeasure d F = ∞), (d : ℝ≥0∞)

end

end CantorMahlerKoksma
