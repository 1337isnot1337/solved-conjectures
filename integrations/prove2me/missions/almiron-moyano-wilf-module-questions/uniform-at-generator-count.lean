import Definitions.Def_Prove2MeAlmironMoyanoWilfThreshold

open Prove2MeAlmironMoyanoWilfThreshold

open scoped BigOperators

theorem Prove2MeAlmironMoyanoWilfThreshold.uniform_at_generator_count (m r : ℕ) (hm : 2 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m) :
    IsLeast {k | 0 < k ∧ ∀ S D : Set ℕ, Semigroup S → multiplicity S=m →
      ModuleFor S D → generators S D=r → 0 ≤ wilfValue D k} m := by sorry
