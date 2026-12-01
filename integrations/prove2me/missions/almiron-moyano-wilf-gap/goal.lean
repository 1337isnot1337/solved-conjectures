import Definitions.Def_Prove2MeAlmironMoyanoWilfGap

open Prove2MeAlmironMoyanoWilfGap

open scoped BigOperators

theorem Prove2MeAlmironMoyanoWilfGap.threshold_two_family (m : ℕ) (hm : 5 ≤ m) :
    let S := T m
    Semigroup S ∧ multiplicity S=m ∧
    IsLeast {k | 0 < k ∧ 0 ≤ wilfValue S k} 2 ∧
    IsGreatest {v | ∃ g : ℕ, g ∉ S ∧ v=wilfValue (GapModule S g) 2} (4-(m : ℤ)) := by sorry
