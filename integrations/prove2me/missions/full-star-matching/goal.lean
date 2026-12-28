import Definitions.Def_Prove2MeStarMatching

open Prove2MeStarMatching

theorem Prove2MeStarMatching.eventual_maximum (s q : ℕ) (hs : 1 ≤ s) (hq : 2 ≤ q) :
    ∃ (p : ℕ) (ρ : ℚ) (γ : ℕ → ℚ) (M : ℕ), 0 < p ∧ ∀ m : ℕ, M ≤ m →
    IsGreatest {x : ℚ | ∃ F : Family (m+s), Allowed s q F ∧ x = F.card}
      ((s : ℚ) * ((q : ℚ) - 1) / (2 * q) * (m : ℚ)^2 + ρ * m + γ (m % p)) := by sorry
