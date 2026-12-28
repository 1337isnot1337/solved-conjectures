import Definitions.Def_Prove2MeRuzsaExcess

open Prove2MeRuzsaExcess

theorem Prove2MeRuzsaExcess.arbitrary_orders (r h : ℕ) (hr : 1 ≤ r) (hh : r < h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m D : ℕ, 0 < D →
      (Excess r h m D).Nonempty → ∃ M : ℕ, IsGreatest (Excess r h m D) M ∧
        c * scale r h m D ≤ M ∧ (M : ℝ) ≤ C * scale r h m D := by sorry
