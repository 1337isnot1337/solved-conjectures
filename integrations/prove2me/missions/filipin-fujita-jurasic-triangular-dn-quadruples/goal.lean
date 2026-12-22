import Definitions.Def_Prove2MeTriangularPairs

open scoped Classical
open Filter Topology

open Prove2MeTriangularPairs

theorem Prove2MeTriangularPairs.prime_obstruction (k p : ℕ) (hk : 0 < k) (odd : Odd k)
    (hp : p.Prime) (h : p = 4*k-1 ∨ p = 4*k+1) :
    let n := (p^2-1)/8
    ¬ ∃ s : Finset ℕ, n ∈ s ∧ 2*n ∈ s ∧ quadruple n s := by sorry
