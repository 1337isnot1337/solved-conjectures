import Definitions.Def_Prove2MeRectangleMajor

open scoped Classical
open Filter Topology

open Prove2MeRectangleMajor

theorem Prove2MeRectangleMajor.one_dip (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hm : 30 < a*b) :
    ∃ d : ℕ, (∀ k, d < k → shifted a b k = 0) ∧
      (∀ k ≤ d, shifted a b k = shifted a b (d-k)) ∧
      shifted a b 0 = 1 ∧ shifted a b 1 = 0 ∧ shifted a b 2 = 1 ∧
      ∀ k : ℕ, 2 ≤ k → 2*k ≤ d → shifted a b (k-1) ≤ shifted a b k := by sorry
