import Mathlib

open Metric
open scoped ENNReal

namespace Prove2MeMauldinMatrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def entries (M : Mat) : Fin 2 → Fin 2 → ℝ := fun i j => M i j

def spectrum (d : ℝ≥0∞) : Prop :=
  ∃ S : Set Mat, (0 : Mat) ∈ S ∧
    (∀ A ∈ S, ∀ B ∈ S, A - B ∈ S ∧ A * B ∈ S) ∧
    MeasurableSet (entries '' S) ∧ dimH (entries '' S) = d

end Prove2MeMauldinMatrix
