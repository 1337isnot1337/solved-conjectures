import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure

/-!
# The definitions of the formalization goal

These are the definitions of the goal `moving_cube_limits` stated with the written result, in their original form. The only change is in
`walkLaw`: the uniform law of the steps has a new name in Mathlib, and it does not need the assumption `3 ≤ d`.
-/

open MeasureTheory
open scoped Classical

namespace PartialCubeProfiles.Mission

abbrev Steps (d : ℕ) := ℕ → Fin d × Bool
abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Independent uniform choices of an axis and a sign. -/
noncomputable def walkLaw (d : ℕ) : Measure (Steps d) :=
  Measure.infinitePi (X := fun _ : ℕ => Fin d × Bool)
    (fun _ : ℕ => Measure.uniformOfFinset (Finset.univ : Finset (Fin d × Bool)))

variable {d : ℕ}

/-- The empty sum starts at zero. Step k goes from time k to time k + 1. -/
def position (ω : Steps d) (n : ℕ) : Site d :=
  fun i => ∑ k ∈ Finset.range n,
    if (ω k).1 = i then (if (ω k).2 = true then (1 : ℤ) else -1) else 0

/-- The product of the closed integer intervals from z i - r to z i + r. -/
noncomputable def cube (z : Site d) (r : ℕ) : Finset (Site d) :=
  (Finset.univ : Finset (Fin d → Fin (2 * r + 1))).image fun a i =>
    z i + ((a i).val : ℤ) - (r : ℤ)

noncomputable def asVector (z : Site d) : Space d :=
  WithLp.toLp 2 (fun i => (z i : ℝ))

open Filter
open scoped Topology

noncomputable def scale (d n : ℕ) : ℝ :=
  Real.rpow (Real.log (n : ℝ)) (1 / ((d : ℝ) - 2))

/-- Both endpoints count. A top budget allows every interval, including the whole path. -/
def Qualifies (ω : Steps d) (p : ℝ) (b : WithTop ℝ) (n r : ℕ) (z : Site d)
    (i j : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ j ∧ j ≤ n ∧
  (∀ t : ℝ, b = (t : WithTop ℝ) →
    ((Finset.Icc i j).card : ℝ) ≤ t * scale d n ^ d) ∧
  p * ((cube z r).card : ℝ) ≤
    (((cube z r) ∩ (Finset.Icc i j).image (position ω)).card : ℝ)

/-- All lattice centres are candidates. The supremum of the empty set in ℕ is zero. -/
noncomputable def radius (ω : Steps d) (p : ℝ) (b : WithTop ℝ) (n : ℕ) : ℕ :=
  sSup {r : ℕ | ∃ z : Site d, ∃ i j : ℕ, Qualifies ω p b n r z i j}

noncomputable def traceDensity (g : ℝ) (h : Space d → ℝ) (x : Space d) : ℝ :=
  1 - Real.exp (-((h x) ^ 2) / g)

/-- A nonnegative homogeneous Sobolev function, with weak derivative G and energy at most one.
The critical exponent fixes the representative at infinity. Only finite budgets require L². -/
def Feasible (g p : ℝ) (b : WithTop ℝ) (a : ℝ) (h : Space d → ℝ) : Prop :=
  0 < a ∧ (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ h x) ∧
  MemLp h (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2))) volume ∧
  (∃ G : Space d → (Space d →L[ℝ] ℝ), MemLp G 2 volume ∧
    (∀ (v : Space d) (φ : Space d → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x : Space d, h x * fderiv ℝ φ x v) = -(∫ x : Space d, G x v * φ x)) ∧
    (∫ x : Space d, ‖G x‖ ^ 2) ≤ 2 * (d : ℝ)) ∧
  (∀ t : ℝ, b = (t : WithTop ℝ) →
    MemLp h 2 volume ∧ (∫ x : Space d, (h x) ^ 2) ≤ t) ∧
  p * (2 * a) ^ d ≤ (∫ x in {y : Space d | ∀ k : Fin d, |y k| ≤ a}, traceDensity g h x)

/-- Optimal radius on the walk's spatial scale and unique nonnegative profile up to null sets. -/
def Optimum (g p : ℝ) (b : WithTop ℝ) (ρ : ℝ) (H : Space d → ℝ) : Prop :=
  Feasible g p b ρ H ∧
  ∀ (a : ℝ) (h : Space d → ℝ), Feasible g p b a h →
    a ≤ ρ ∧ (a = ρ → ∀ᵐ x ∂(volume : Measure (Space d)), h x = H x)

/-- Uniform over centres and intervals witnessing radii sufficiently close to the limit. -/
def NearLimit (ω : Steps d) (p : ℝ) (b : WithTop ℝ) (ρ : ℝ)
    (stat : ℕ → Site d → ℕ → ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (r : ℕ) (z : Site d) (i j : ℕ), Qualifies ω p b n r z i j →
      |(r : ℝ) / scale d n - ρ| < δ → |stat n z i j - L| < ε

noncomputable def weight (φ : Space d → ℝ) (n : ℕ) (z x : Site d) : ℝ :=
  φ ((scale d n)⁻¹ • asVector (x - z))

/-- Repeated visits count separately, including those outside the qualifying cube. -/
noncomputable def occupation (ω : Steps d) (φ : Space d → ℝ) (n : ℕ)
    (z : Site d) (i j : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc i j, weight φ n z (position ω k)) / scale d n ^ d

/-- Each distinct site of the interval contributes once, also outside the cube. -/
noncomputable def traceStat (ω : Steps d) (φ : Space d → ℝ) (n : ℕ)
    (z : Site d) (i j : ℕ) : ℝ :=
  (∑ x ∈ (Finset.Icc i j).image (position ω), weight φ n z x) / scale d n ^ d

end PartialCubeProfiles.Mission
