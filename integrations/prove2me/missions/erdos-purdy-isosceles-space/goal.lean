import Definitions.Def_Prove2MeErdosPurdyIsosceles

open Filter Prove2MeErdosPurdyIsosceles

theorem Prove2MeErdosPurdyIsosceles.eventual_maximum_in_space :
    ∀ᶠ n : ℕ in atTop,
      ∃ c m : ℕ, c + m = n ∧
        (∀ a b : ℕ, a + b = n → spatialScore a b ≤ spatialScore c m) ∧
        IsExactMaximum 3 n (spatialScore c m) := by sorry
