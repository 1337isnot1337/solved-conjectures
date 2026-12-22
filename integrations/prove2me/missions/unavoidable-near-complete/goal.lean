import Definitions.Def_Prove2MeNearComplete

open Prove2MeNearComplete

theorem Prove2MeNearComplete.order_of_magnitude (r : ℕ) (hr : 3 ≤ r)
    (δ : ℝ) (hδ : 0 < δ) (h1 : δ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ e ≤ n.choose r,
      δ * (n.choose r : ℝ) ≤ e →
      (∃ P : Family n, unavoidable r e P ∧
        c * estimate n r (n.choose r - e) ≤ P.card) ∧
      ∀ P : Family n, unavoidable r e P →
        (P.card : ℝ) ≤ C * estimate n r (n.choose r - e) := by sorry
