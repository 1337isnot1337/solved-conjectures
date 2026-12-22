import Definitions.Def_Prove2MeBesselBoxes

open scoped Classical
open Filter Topology

open Prove2MeBesselBoxes

theorem Prove2MeBesselBoxes.unimodal (P : Multiset ℕ → Polynomial ℕ) (hp : recurrence P)
    (A : Multiset ℕ) (ha : valid A) (hne : A ≠ 0) :
    ∃ m : ℕ, (∀ j < m, (P A).coeff j ≤ (P A).coeff (j+1)) ∧
      ∀ j ≥ m, (P A).coeff (j+1) ≤ (P A).coeff j := by sorry
