import Definitions.Def_Prove2MeAthanasiadisChapotonPolar

open Prove2MeAthanasiadisChapotonPolar

open scoped BigOperators

theorem Prove2MeAthanasiadisChapotonPolar.all_dilations {V : Type*} [Fintype V] (r : V → V → Prop)
    (_href : ∀ u, r u u) (_htrans : ∀ u v w, r u v → r v w → r u w) (m : ℕ) :
    (latticePoints r m).Finite ∧ (latticePoints (flip r) m).Finite ∧
      (latticePoints r m).ncard = (latticePoints (flip r) m).ncard := by sorry
