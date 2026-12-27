import Definitions.Def_Prove2MeErdosReveszNewSite

open Filter MeasureTheory
open scoped Classical Topology

namespace Prove2MeErdosReveszNewSite

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Dirichlet energies on the open unit ball at squared L² norm one. -/
noncomputable def ballEnergies (d : ℕ) : Set ℝ :=
  {e | ∃ f : Space d → ℝ, ContDiff ℝ 1 f ∧ tsupport f ⊆ Metric.ball 0 1 ∧
    (∫ x, (f x) ^ 2) = 1 ∧ e = (∫ x, ‖fderiv ℝ f x‖ ^ 2) / (2 * (d : ℝ))}

variable {d : ℕ}

noncomputable def containment (μ : Measure (Steps d)) (s : ℕ) : ℝ :=
  ((μ.prod μ) {w | ∀ i : ℕ, i ≤ s → ∃ j : ℕ, position w.2 i = position w.1 j}).toReal

noncomputable def waitAt (ω : Steps d) (a j : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ position ω (j + k) ∉ (Finset.Icc a j).image (position ω)}

noncomputable def discovery (ω : Steps d) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 =>
    let j := discovery ω a k
    j + waitAt ω a j

noncomputable def gapMax (ω : Steps d) (a n : ℕ) : ℕ :=
  (Finset.range n).sup fun k => waitAt ω a (discovery ω a k)

noncomputable def lifetime (ω : Steps d) (s : ℕ) : ℕ :=
  s + sInf {j : ℕ | s < waitAt ω 0 j}

noncomputable def asVector (z : Site d) : Space d :=
  WithLp.toLp 2 (fun i => (z i : ℝ))

def MomentLimits (μ : Measure (Steps d)) (X : ℕ → Steps d → ℝ) (m : ℝ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < n → Measurable (X n)) ∧
  ∀ p : ℝ, 0 < p →
    (∀ n : ℕ, 0 < n → Integrable (fun ω => |X n ω| ^ p) μ) ∧
    Tendsto (fun n => ∫ ω, |X n ω| ^ p ∂μ) atTop (𝓝 (m p))

def GumbelLimits (μ : Measure (Steps d)) (Z : ℕ → Steps d → ℝ)
    (k : ℕ → ℕ) (u B : ℕ → ℝ) (α : ℝ) : Prop :=
  let X := fun n ω => (Z n ω - (k n : ℝ)) / u (k n)
  let m := fun n => ∫ ω, Z n ω ∂μ
  let σ := fun n => Real.sqrt (∫ ω, (Z n ω - m n) ^ 2 ∂μ)
  (∀ x : ℝ, Tendsto (fun n => (μ {ω | X n ω ≤ x}).toReal) atTop
    (𝓝 (Real.exp (-Real.exp (-x))))) ∧
  MomentLimits μ X (fun p => ∫ x : ℝ, |x| ^ p * Real.exp (-x - Real.exp (-x))) ∧
  Tendsto (fun n => (k n : ℝ) / B n) atTop (𝓝 1) ∧
  Tendsto (fun n => (m n - (k n : ℝ)) / u (k n)) atTop (𝓝 Real.eulerMascheroniConstant) ∧
  Tendsto (fun n => σ n / (B n / (α * Real.log (n : ℝ)))) atTop (𝓝 (Real.pi / Real.sqrt 6))

def ExponentialLimits (μ : Measure (Steps d)) (X : ℕ → Steps d → ℝ) : Prop :=
  (∀ x : ℝ, Tendsto (fun s => (μ {ω | X s ω ≤ x}).toReal) atTop
    (𝓝 (1 - Real.exp (-(max x 0))))) ∧
  MomentLimits μ X (fun p => Real.Gamma (p + 1))

/-- Expectation at (T, √(T/d) Z) for independent unit exponential T and standard Gaussian Z. -/
noncomputable def mixedMean (d : ℕ) (f : ℝ × Space d → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) *
    (∫ z : Space d, f (t, Real.sqrt (t / (d : ℝ)) • z) *
      (Real.exp (-(‖z‖ ^ 2) / 2) / (Real.sqrt (2 * Real.pi)) ^ d))

end Prove2MeErdosReveszNewSite
