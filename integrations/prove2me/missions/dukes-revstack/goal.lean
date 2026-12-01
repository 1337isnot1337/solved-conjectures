import Definitions.Def_Prove2MeDukesRevstack

open Prove2MeDukesRevstack

open scoped BigOperators

theorem Prove2MeDukesRevstack.negative_roots_interlace (m : ℕ) (hm : 2 ≤ m) :
    ∃ r : Fin m → ℝ, ∃ s : Fin (m+1) → ℝ,
      StrictMono r ∧ StrictMono s ∧ (∀ i, r i < 0) ∧ (∀ j, s j < 0) ∧
      revPoly (m+1)=Polynomial.X*(∏ i, (Polynomial.X-Polynomial.C (r i))) ∧
      revPoly (m+2)=Polynomial.X*(∏ j, (Polynomial.X-Polynomial.C (s j))) ∧
      ∀ i : Fin m, s i.castSucc < r i ∧ r i < s i.succ := by sorry
