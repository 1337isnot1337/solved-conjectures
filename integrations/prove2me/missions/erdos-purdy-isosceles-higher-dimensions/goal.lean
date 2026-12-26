import Definitions.Def_Prove2MeErdosPurdyIsosceles

open Filter Prove2MeErdosPurdyIsosceles

theorem Prove2MeErdosPurdyIsosceles.eventual_maximum_in_higher_dimensions :
    ∀ p : ℕ, 2 ≤ p → ∀ᶠ n : ℕ in atTop,
      (∃ c : Fin p → ℕ, (∑ i, c i) + 1 = n ∧
        (∀ a : Fin p → ℕ, (∑ i, a i) + 1 = n → evenLoss c ≤ evenLoss a) ∧
        IsExactMaximum (2 * p) n ((Nat.choose n 3 : ℤ) - evenLoss c)) ∧
      (∃ c : Fin p → ℕ, ∃ m : ℕ, (∑ i, c i) + m = n ∧
        (∀ a : Fin p → ℕ, ∀ b : ℕ, (∑ i, a i) + b = n → oddLoss c m ≤ oddLoss a b) ∧
        IsExactMaximum (2 * p + 1) n ((Nat.choose n 3 : ℤ) - oddLoss c m)) := by sorry
