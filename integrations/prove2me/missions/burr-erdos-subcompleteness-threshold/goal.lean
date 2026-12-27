import Definitions.Def_Prove2MeBurrErdosPerturbations

open Prove2MeBurrErdosPerturbations

theorem Prove2MeBurrErdosPerturbations.subcompleteness_threshold :
    (∀ B : ℕ, HasSubcompletenessObstruction (fun _ => B)) ∧
    (∀ β : ℝ, 0 < β → β < goldenRatioLimit →
      (HasSubcompletenessObstruction (fun n => ⌊β ^ (n + 1)⌋₊) ↔ β ≤ 1)) := by sorry
