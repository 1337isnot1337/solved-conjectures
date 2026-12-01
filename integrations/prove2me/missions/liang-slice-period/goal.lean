import Definitions.Def_Prove2MeLiang03102

open Prove2MeLiang03102

open scoped BigOperators

theorem Prove2MeLiang03102.bulk_formula_and_failure :
    (∀ m g : ℕ, 12 ≤ m →
      (¬ winning [2,m,m+g] ↔ (g=2 ∧ (m%4=0 ∨ m%4=1)) ∨ (3 ≤ g ∧ g%5=2))) ∧
    (∀ k : ℕ, 3 ≤ k → ¬ winning [2,4*k+1,4*k+3] ∧ winning [2,4*k+6,4*k+8]) := by sorry
