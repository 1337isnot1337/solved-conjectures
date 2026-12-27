import Definitions.Def_Prove2MeErdosWeakDelta

open Filter Prove2MeErdosWeakDelta

theorem Prove2MeErdosWeakDelta.square_log_power_gain (b : ℝ) (hb : 1 < b) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∃ F : Finset (Finset (Fin n)),
        IsAdmissible ⌊(Real.logb b (n : ℝ)) ^ 2⌋₊ F ∧
        (n : ℝ) ^ (2 + c) < (F.card : ℝ) := by sorry
