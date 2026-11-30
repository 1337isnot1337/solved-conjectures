import Definitions.Def_Prove2MeFractionalGrid

open Prove2MeFractionalGrid

open scoped BigOperators

theorem Prove2MeFractionalGrid.exact_fractional_value :
    (∀ n : ℕ, 4 ≤ n → Even n →
      fractional n = (Finset.univ : Finset (Fin (n/2+1))).sup' Finset.univ_nonempty
        (fun t => 2 * ((n : ℝ)^2 - 2*(t.val : ℝ)*(t.val+1)) /
          (2*(n : ℝ)-2*t.val-1))) ∧
    (∀ n : ℕ, 3 ≤ n → Odd n →
      let t := n-1-Nat.sqrt ((n^2-1)/2)
      fractional n = max (checkerboardValue n t) (checkerboardValue n (t+1))) := by sorry
