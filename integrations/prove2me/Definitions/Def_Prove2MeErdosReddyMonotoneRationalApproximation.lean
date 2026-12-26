import Mathlib

namespace Prove2MeErdosReddyMonotoneRationalApproximation

open Filter
open scoped Topology

def EntireExtension (f : ℝ → ℝ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ x : ℝ, F (x : ℂ) = (f x : ℂ)

def GrowthBound (F : ℂ → ℂ) (ρ c : ℝ) : Prop :=
  ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖F z‖ ≤ Real.exp (c * ‖z‖ ^ ρ)

/-- The upper limit of log M(r) / r^ρ is exactly τ. -/
def HasOrderAndType (F : ℂ → ℂ) (ρ τ : ℝ) : Prop :=
  0 < ρ ∧ 0 < τ ∧
  (∀ c : ℝ, τ < c → GrowthBound F ρ c) ∧
  (∀ c : ℝ, c < τ → ¬ GrowthBound F ρ c)

/-- For a bounded target on the closed ray, take the infimum of all finite
uniform error bounds for complex rational functions of type (n,n). -/
noncomputable def bestError (h : ℝ → ℝ) (n : ℕ) : ℝ :=
  sInf {E : ℝ | 0 ≤ E ∧ ∃ p q : Polynomial ℂ,
    p.natDegree ≤ n ∧ q.natDegree ≤ n ∧
    ∀ x : ℝ, 0 ≤ x → q.eval (x : ℂ) ≠ 0 ∧
      ‖(h x : ℂ) - p.eval (x : ℂ) / q.eval (x : ℂ)‖ ≤ E}

def SlowConvergence (η : ℕ → ℝ) (h : ℝ → ℝ) : Prop :=
  Tendsto (bestError h) atTop (𝓝 0) ∧
  ∀ᶠ n in atTop, η n ≤ bestError h n

def TailBound (f : ℝ → ℝ) (L α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, |f x - L| ≤ C * x ^ (-α)

/-- At positive derivative order one fixed weak sign holds on a terminal ray. -/
def DerivativeCondition (k : ℕ) (f : ℝ → ℝ) : Prop :=
  k = 0 ∨ (∀ᶠ x : ℝ in atTop, 0 ≤ iteratedDeriv k f x) ∨
    (∀ᶠ x : ℝ in atTop, iteratedDeriv k f x ≤ 0)

def UpperRate (p : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, bestError h n ≤ C * (n : ℝ) ^ (-p)

def SharpRate (p : ℝ) (h : ℝ → ℝ) : Prop :=
  UpperRate p h ∧
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (-p) ≤ bestError h n

def SharpRateForBoth (p : ℝ) (h : ℝ → ℝ) : Prop :=
  SharpRate p h ∧ SharpRate p (fun x => 1 / h x)

end Prove2MeErdosReddyMonotoneRationalApproximation
