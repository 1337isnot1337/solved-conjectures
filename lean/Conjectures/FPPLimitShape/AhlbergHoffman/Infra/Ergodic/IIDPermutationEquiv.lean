/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Infra/Ergodic/IIDPermutationEquiv.lean. Changed here: the module keywords and import
  paths. Declarations not used here are removed.
  See ../LICENSE-lean-pool.
-/
import Conjectures.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.IIDPermutation
import Conjectures.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.Birkhoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Coordinate permutations as measurable equivalences

For `σ : ι ≃ ι`, `compEquiv σ` is the measurable equivalence `ω ↦ ω ∘ σ` of `ι → β`. Its integer
powers are `ω ↦ ω ∘ σ ^ n`, so the square ergodic theorem applies directly to two coordinate
permutations of an independent identically distributed field.

* `AhlbergHoffman.compEquiv`, `AhlbergHoffman.zpow_compEquiv_apply`
* `AhlbergHoffman.ergodic_compEquiv`, `AhlbergHoffman.measurePreserving_compEquiv`
* `AhlbergHoffman.ae_tendsto_squareAverage_comp_perm`
-/

namespace AhlbergHoffman

open MeasureTheory ProbabilityTheory Filter Topology

variable {ι β : Type*} [MeasurableSpace β] {P : Measure (ι → β)} {ν : Measure β}

/-- The measurable equivalence `ω ↦ ω ∘ σ` of `ι → β`. -/
def compEquiv (β : Type*) [MeasurableSpace β] (σ : ι ≃ ι) : (ι → β) ≃ᵐ (ι → β) :=
  MeasurableEquiv.piCongrLeft (fun _ : ι ↦ β) σ.symm

@[simp] theorem coe_compEquiv (σ : ι ≃ ι) :
    ⇑(compEquiv β σ) = fun ω : ι → β ↦ ω ∘ σ := by
  funext ω i
  rw [compEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  simp

/-- `ω ↦ ω ∘ σ` preserves an i.i.d. law, as a measurable equivalence. -/
theorem measurePreserving_compEquiv [IsProbabilityMeasure ν]
    (hind : iIndepFun (fun i (ω : ι → β) ↦ ω i) P)
    (hlaw : ∀ i, HasLaw (fun ω : ι → β ↦ ω i) ν P) (σ : ι ≃ ι) :
    MeasurePreserving (compEquiv β σ) P P := by
  simpa using measurePreserving_comp_perm hind hlaw σ

/-- `ω ↦ ω ∘ σ` is ergodic for an i.i.d. law, as a measurable equivalence. -/
theorem ergodic_compEquiv [IsProbabilityMeasure ν]
    (hind : iIndepFun (fun i (ω : ι → β) ↦ ω i) P)
    (hlaw : ∀ i, HasLaw (fun ω : ι → β ↦ ω i) ν P) {σ : ι ≃ ι}
    (hσ : ∀ s : Finset ι, ∀ᶠ n in atTop, Disjoint (σ^[n] '' (s : Set ι)) s) :
    Ergodic (compEquiv β σ) P := by
  simpa using ergodic_comp_perm hind hlaw hσ

end AhlbergHoffman
