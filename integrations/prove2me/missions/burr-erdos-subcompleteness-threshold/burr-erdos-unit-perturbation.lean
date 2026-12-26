import Definitions.Def_Prove2MeBurrErdosPerturbations

open Prove2MeBurrErdosPerturbations

theorem Prove2MeBurrErdosPerturbations.no_complete_unit_perturbation :
    ∃ s : ℕ → ℕ, (∀ n : ℕ, 0 < s n) ∧ IsSubcompleteSequence s ∧
      Filter.Tendsto (fun n : ℕ => (s n : ℝ) / (2 : ℝ) ^ (n + 1))
        Filter.atTop (nhds 0) ∧
      ∀ t : ℕ → ℕ, IsUpwardPerturbation s t (fun _ => 1) → ¬ IsCompleteSequence t := by sorry
