import Definitions.Def_Prove2MeBeckerSchwarzian

open Prove2MeBeckerSchwarzian

theorem Prove2MeBeckerSchwarzian.two_distances : Normalized limitMap ∧ (∀ n : ℕ, 1 ≤ n → Normalized (approximant n)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ z ∈ exterior,
      (‖z‖^2 - 1)^2 * ‖schwarz (approximant n) z - schwarz limitMap z‖ ≤
        8 * Real.pi^2 / (n : ℝ)^2) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ z ∈ exterior, 2 / Real.pi - ε <
        (‖z‖^2 - 1) * ‖pre (approximant n) z - pre limitMap z‖ := by sorry
