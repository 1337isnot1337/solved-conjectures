import Definitions.Def_Prove2MeAthanasiadisChapotonPolar

open Prove2MeAthanasiadisChapotonPolar

open scoped BigOperators

theorem Prove2MeAthanasiadisChapotonPolar.geometric_transfer {V : Type*} [Fintype V] (r : V → V → Prop)
    (_href : ∀ u, r u u) (_htrans : ∀ u v w, r u v → r v w → r u w) :
    ∃ F : (V → ℝ) ≃ₜ (V → ℝ),
      (∀ (a : ℝ), 0 ≤ a → ∀ x : V → ℝ, F (a • x) = a • F x) ∧
      F '' polar r = polar (flip r) ∧
      F '' Set.range (intCast (V:=V)) = Set.range (intCast (V:=V)) := by sorry
