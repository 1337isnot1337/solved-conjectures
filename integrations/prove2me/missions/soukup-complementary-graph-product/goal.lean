import Definitions.Def_Prove2MeSoukupMatchingComponents

open Prove2MeSoukupMatchingComponents

open scoped BigOperators

theorem Prove2MeSoukupMatchingComponents.matching_components {L U : Type*} (R : L → U → Prop) (a b : SameShore L U)
    (ha : Matchable R a) (hb : Matchable R b) :
    Relation.ReflTransGen (Step R) a b ↔ SameLabels R a b := by sorry
