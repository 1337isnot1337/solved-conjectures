import Definitions.Def_Prove2MeVincularMeans

open scoped Classical
open Filter Topology

open Prove2MeVincularMeans

theorem Prove2MeVincularMeans.counterexamples (j : ℕ) (hj : 4 ≤ j) :
    ∃ (s : Stat) (p : Polynomial ℚ) (l : List (Pattern (7*j-2))),
      p.natDegree = j ∧ (∀ᶠ n : ℕ in atTop, mean s n = p.eval (n : ℚ)) ∧
      (∀ n (w : Perm n), evaluate l w = 2 * s n w) ∧
      ¬ ∃ l' : List (Pattern (7*j-2)), ∀ n (w : Perm n), evaluate l' w = s n w := by sorry
