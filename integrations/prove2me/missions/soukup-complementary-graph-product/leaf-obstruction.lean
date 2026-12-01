import Definitions.Def_Prove2MeSoukupMatchingComponents

open Prove2MeSoukupMatchingComponents

open scoped BigOperators

theorem Prove2MeSoukupMatchingComponents.leaf_obstruction {L U : Type*} (R : L → U → Prop) (x y : L) (hxy : x ≠ y)
    (hx : ∃ u, R x u) (hy : ∃ u, R y u) :
    ¬ Matchable R (.inl ⟨(x,y),hxy⟩) ↔
      ∃ u : U, R x u ∧ R y u ∧ ∀ v, R x v ∨ R y v → v=u := by sorry
