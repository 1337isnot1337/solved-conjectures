import Definitions.Def_Prove2MeChaeLeeCyclic

open Prove2MeChaeLeeCyclic

theorem Prove2MeChaeLeeCyclic.dense_sumsets (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, Nat.Coprime k n →
      ∀ T : Finset (ZMod n),
      (T.card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / (k + 1 : ℝ)) *
        Real.exp (-C * (Real.log n) ^ ((2 : ℝ) / 3)) →
      ∃ A : Finset (ZMod n), ∀ x : ZMod n, x ∉ T ↔ repeatedSum n k A x := by sorry
