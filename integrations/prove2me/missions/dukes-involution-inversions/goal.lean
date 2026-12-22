import Definitions.Def_Prove2MeDukesOrdinary

open scoped Classical
open Filter Topology

open Prove2MeDukesOrdinary

theorem Prove2MeDukesOrdinary.step_two (n k : ℕ) (hn : 4 ≤ n) (hl : 2 ≤ k) (hu : k+2 ≤ n.choose 2) :
    count n (k-2) * count n (k+2) ≤ (count n k)^2 ∧
    (count n (k-2) * count n (k+2) = (count n k)^2 ↔
      (n = 4 ∧ (k = 2 ∨ k = 4)) ∨ (n = 6 ∧ (k = 3 ∨ k = 5))) := by sorry
