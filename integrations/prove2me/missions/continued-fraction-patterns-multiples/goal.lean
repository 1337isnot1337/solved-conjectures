import Definitions.Def_Prove2MeRecurringQuotients

open Prove2MeRecurringQuotients

theorem Prove2MeRecurringQuotients.uniform_scale (c : ℝ) (hc : 0 < c) (M k : ℕ) (hM : 0 < M) (hk : 0 < k)
    (w : Fin k → ℕ) (hw : ∀ j, 0 < w j) :
    ∃ (N L : ℕ) (Y : ℝ), 0 < N ∧ 0 < L ∧ 1 < Y ∧
      ∀ α : ℝ, Bad c α → ∀ X : ℝ, Y ≤ X →
        ∃ n i : ℕ, 0 < n ∧ n ≤ N ∧ M ∣ n ∧ Occurs (n * α) w i ∧
          Real.exp (-(L : ℝ)) * X ≤ (den (n * α) i : ℝ) ∧
          (den (n * α) i : ℝ) ≤ Real.exp L * X := by sorry
