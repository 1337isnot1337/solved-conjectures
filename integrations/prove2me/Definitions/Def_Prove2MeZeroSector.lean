import Mathlib

namespace Prove2MeZeroSector

open Polynomial

noncomputable def diagonal (α p : ℝ) (f : ℝ[X]) : ℝ[X] :=
  f.sum (fun k a => monomial k (a * Real.exp (-α * (k : ℝ) ^ p)))

def sector (θ : ℝ) (z : ℂ) : Prop := z = 0 ∨ |z.arg| ≤ θ

def rootsIn (θ : ℝ) (f : ℝ[X]) : Prop :=
  ∀ z : ℂ, (f.map Complex.ofRealHom).IsRoot z → sector θ z

def reduces (T : ℝ[X] → ℝ[X]) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < θ ∧ ∀ f : ℝ[X], rootsIn θ f → rootsIn γ (T f)

noncomputable def witnessAlpha : ℝ := Real.log (16 / 15) / 6

end Prove2MeZeroSector
