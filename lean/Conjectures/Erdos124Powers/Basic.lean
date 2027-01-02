import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Erdős 124 on sums of distinct powers: definitions and statements

Definitions shared by the modules of `Conjectures.Erdos124Powers`, together with the exact
statements (as `Prop`s) of the analytic theorems of `results/erdos-124-powers`.

Conventions.

* A *label* is a pair `(d, j)` with `d ∈ D` and `s ≤ j`; its value is `d ^ j`.  Distinct labels
  may have the same value.  `labelSums D s` is the set of all sums of finite sets of labels,
  including the empty sum `0`.
* General sequences are functions `a : ℕ → ℕ` indexed from zero, so `a n` is the written
  `a_{n+1}`, `S a n = a 0 + ⋯ + a (n-1)` is the written `S_n` and `prefixSums a n` is `P_n`.
  The written condition `a_{n+1} ≤ S_n + c` therefore reads `a n ≤ S a n + c`.
-/

namespace Erdos124Powers

open Finset Filter Topology

/-! ## Powers -/

/-- The reciprocal sum `σ(D) = ∑_{d ∈ D} 1/(d-1)`, computed in `ℚ`. -/
def sigma (D : Finset ℕ) : ℚ := ∑ d ∈ D, 1 / ((d : ℚ) - 1)

/-- A finite set of labels `(d, j)` with `d ∈ D` and `s ≤ j`. -/
def IsLabelSet (D : Finset ℕ) (s : ℕ) (F : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ F, p.1 ∈ D ∧ s ≤ p.2

/-- The labelled subset sums `P(D)` at cutoff `s`: sums `∑ d ^ j` over finite sets of distinct
labels `(d, j)`, `d ∈ D`, `j ≥ s`, including the empty sum. -/
def labelSums (D : Finset ℕ) (s : ℕ) : Set ℕ :=
  {n | ∃ F : Finset (ℕ × ℕ), IsLabelSet D s F ∧ ∑ p ∈ F, p.1 ^ p.2 = n}

/-! ## Densities -/

/-- The complement `ℕ \ A` has upper Banach density zero:
`lim_{u → ∞} sup_v |[v, v+u) \ A| / u = 0`, written with an explicit `ε`. -/
def ComplementBanachNull (A : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : ℕ, ∀ u : ℕ, U ≤ u → ∀ v : ℕ,
    ((Set.Ico v (v + u) \ A).ncard : ℝ) ≤ ε * u

/-- `A ⊆ ℕ` has natural density `α`. -/
def HasNatDensity (A : Set ℕ) (α : ℝ) : Prop :=
  Tendsto (fun x : ℕ => ((A ∩ Set.Iio x).ncard : ℝ) / x) atTop (𝓝 α)

/-- Every long interval of nonnegative integers contains at least the proportion `α - o(1)` of
elements of `A`, uniformly in its position (lower Banach density at least `α`). -/
def LowerBanachAtLeast (A : Set ℕ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : ℕ, ∀ u : ℕ, U ≤ u → ∀ v : ℕ,
    (α - ε) * u ≤ ((A ∩ Set.Ico v (v + u)).ncard : ℝ)

/-- `A` has bounded gaps: every `y` has an element `z ∈ A` with `z ≤ y < z + g`. -/
def BoundedGaps (A : Set ℕ) : Prop :=
  ∃ g : ℕ, ∀ y : ℕ, ∃ z ∈ A, z ≤ y ∧ y < z + g

/-! ## General sequences -/

/-- `S a n = a 0 + ⋯ + a (n-1)`, the written `S_n`. -/
def S (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, a i

/-- `Q a n = a 0 ^ 2 + ⋯ + a (n-1) ^ 2`, the written `Q_n`. -/
def Q (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, a i ^ 2

/-- Sums of subsets of a finite index set, each index used at most once. -/
def idxSums (a : ℕ → ℕ) (I : Finset ℕ) : Finset ℕ := I.powerset.image fun J => ∑ i ∈ J, a i

/-- `P_n`: subset sums of the first `n` labels, including `0`. -/
def prefixSums (a : ℕ → ℕ) (n : ℕ) : Finset ℕ := idxSums a (range n)

/-- `P`: all finite subset sums, each index used at most once. -/
def allSums (a : ℕ → ℕ) : Set ℕ := {m | ∃ I : Finset ℕ, ∑ i ∈ I, a i = m}

/-- Standing hypotheses of the general-sequence theorems: positive, nondecreasing, tending to
infinity. -/
def StandardSeq (a : ℕ → ℕ) : Prop :=
  (∀ n, 0 < a n) ∧ Monotone a ∧ Tendsto a atTop atTop

/-- The density conclusion of the quadratic criterion: a positive natural density `α`, equal to
`lim |P_n| / S_n` and to the lower Banach density. -/
def DensityConclusion (a : ℕ → ℕ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ HasNatDensity (allSums a) α ∧
    Tendsto (fun n => ((prefixSums a n).card : ℝ) / S a n) atTop (𝓝 α) ∧
    LowerBanachAtLeast (allSums a) α

/-! ## Statements of the theorems

These `Prop`s record the exact statements of the theorems in `results/erdos-124-powers`.
`PrefixLemmaStatement` is proved (`prefixLemma`).  The others have analytic proofs that are
**not** formalized; no Lean theorem assumes them, except `windowLog_of_window`, which proves
the implication `WindowStatement → WindowLogStatement` asserted in `window.md`. -/

/-- **Uniform density one** (`density-one.md`). -/
def DensityOneStatement : Prop :=
  ∀ (D : Finset ℕ) (s : ℕ), (∀ d ∈ D, 2 ≤ d) → D.gcd id = 1 → 1 ≤ sigma D → 1 ≤ s →
    ComplementBanachNull (labelSums D s)

/-- Number of ordered pairs of values `(u, v) ∈ P(A) × P(B)` with `u + v = z`. -/
noncomputable def splitCount (A B : Finset ℕ) (s z : ℕ) : ℕ :=
  {u : ℕ | u ≤ z ∧ u ∈ labelSums A s ∧ z - u ∈ labelSums B s}.ncard

/-- **Two parts with a count of the splits** (`two-parts.md`). -/
def TwoPartsStatement : Prop :=
  ∀ (A B : Finset ℕ) (s : ℕ), (∀ d ∈ A ∪ B, 2 ≤ d) → Disjoint A B → 1 ≤ sigma A →
    1 ≤ sigma B → (A ∪ B).gcd id = 1 → 1 ≤ s →
    ∃ αA αB : ℝ, 0 < αA ∧ 0 < αB ∧ HasNatDensity (labelSums A s) αA ∧
      HasNatDensity (labelSums B s) αB ∧
      Tendsto (fun z : ℕ => (splitCount A B s z : ℝ) / z) atTop (𝓝 (αA * αB))

/-- **Finite-prefix lemma** (`prefix-density.md`), parts 1–3, with `L_n = S_n + c`. -/
def PrefixLemmaStatement : Prop :=
  ∀ (a : ℕ → ℕ) (c : ℕ), StandardSeq a → 0 < c → (∀ᶠ n in atTop, a n ≤ S a n + c) →
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ n v t : ℕ, T ≤ t → v + t ≤ S a n + c →
        (α - ε) * t ≤ (((prefixSums a n).filter fun m => v ≤ m ∧ m < v + t).card : ℝ)) ∧
      (∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n v t : ℕ, N ≤ n →
        η * (S a n + c) ≤ t → v + t ≤ S a n + c →
        |(((prefixSums a n).filter fun m => v ≤ m ∧ m < v + t).card : ℝ) / t - α| ≤ ε) ∧
      ((∃ K : ℕ, ∀ᶠ n in atTop, S a (n + 1) ≤ K * a n) →
        HasNatDensity (allSums a) α ∧ LowerBanachAtLeast (allSums a) α)

/-- **Quadratic growth criterion** (`quadratic-growth.md`). -/
def QuadraticStatement : Prop :=
  ∀ a : ℕ → ℕ, StandardSeq a → (∃ C : ℕ, ∀ᶠ n in atTop, a n ^ 2 ≤ 3 * Q a n + C) →
    DensityConclusion a

/-- **Product criterion** (`product.md`): bounded overshoot and
`a_{n+1}^2 ≤ (3 + C / log n) Q_n` eventually. -/
def ProductStatement : Prop :=
  ∀ a : ℕ → ℕ, StandardSeq a → (∃ c : ℕ, ∀ᶠ n in atTop, a n ≤ S a n + c) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (a n : ℝ) ^ 2 ≤ (3 + C / Real.log n) * Q a n) →
    DensityConclusion a

/-- **Window theorem**, first assertion (`window.md`): `a_{n+1} = O(S_n / log S_n)`. -/
def WindowLogStatement : Prop :=
  ∀ a : ℕ → ℕ, StandardSeq a →
    (∃ C : ℝ, ∀ᶠ n in atTop, (a n : ℝ) ≤ C * (S a n / Real.log (S a n))) →
    ∃ α : ℝ, 0 < α ∧ HasNatDensity (allSums a) α

/-- **Window theorem**, general form (`window.md`, condition (1)) under bounded gaps. -/
def WindowStatement : Prop :=
  ∀ a : ℕ → ℕ, StandardSeq a → (∃ c : ℕ, 0 < c ∧ ∀ n, a n ≤ S a n + c) →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (a n : ℝ) ^ 2 ≤ (3 + C / Real.log (Real.log (S a n))) * Q a n +
        C * (S a n / Real.log (S a n)) ^ 2) →
    ∃ α : ℝ, 0 < α ∧ HasNatDensity (allSums a) α

end Erdos124Powers
