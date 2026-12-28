import Definitions.Def_Prove2MeShiftedPure

open Prove2MeShiftedPure

theorem Prove2MeShiftedPure.counterexamples (e : ℕ) (he : 5 ≤ e) :
    PureCounts e (P e) ∧ PureCounts (e-1) (Q e) ∧
    (∀ j : ℕ, j < e → (Q e).coeff j ≤ (P e).coeff j) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ (e+1)/2 →
      (Q e).coeff j - (Q e).coeff (j-1) ≤ (P e).coeff j - (P e).coeff (j-1)) ∧
    ¬ PureCounts e (P e + Polynomial.X * Q e) := by sorry
