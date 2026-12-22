import Definitions.Def_Prove2MeOddTargetExtremizer

open Filter

open Prove2MeOddTargetExtremizer

theorem Prove2MeOddTargetExtremizer.unique_extremizer (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ t : ℕ in atTop, Odd t →
      let N := ⌊c * t⌋₊
      avoids t (evens N) ∧ ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → avoids t A →
        A.card ≤ (evens N).card ∧ (A.card = (evens N).card → A = evens N) := by sorry
