import Definitions.Def_Prove2MeBKSPackingCutoff

open Prove2MeBKSPackingCutoff

open scoped BigOperators

theorem Prove2MeBKSPackingCutoff.delayed_divergence (L : ℕ) (hL : 2 ≤ L) :
    let K := 3*L+1
    ∃ P Q : Equiv.Perm (Fin K), Admissible P 3 ∧ Admissible Q 3 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ L → packCount P 3 j=(catalan j)^2 ∧ packCount Q 3 j=(catalan j)^2) ∧
      packCount P 3 (L+1)=(catalan (L+1))^2+(catalan L)^2 ∧
      packCount Q 3 (L+1)=(catalan (L+1))^2 := by sorry
