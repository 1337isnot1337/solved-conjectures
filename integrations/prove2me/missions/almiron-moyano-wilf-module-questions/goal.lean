import Definitions.Def_Prove2MeAlmironMoyanoWilfThreshold

open Prove2MeAlmironMoyanoWilfThreshold

open scoped BigOperators

theorem Prove2MeAlmironMoyanoWilfThreshold.uniform_threshold (S : Set ℕ) (hS : Semigroup S) :
    IsLeast {k | 0 < k ∧ ∀ D : Set ℕ, ModuleFor S D → 0 ≤ wilfValue D k} (multiplicity S) := by sorry
