import Definitions.Def_Prove2MeLacunaryBinary

open Prove2MeLacunaryBinary

theorem Prove2MeLacunaryBinary.fixed_window (n : ℕ → ℕ) (hn : StrictMono n) (hp : 0 < n 0)
    (hl : ∃ c : ℝ, 1 < c ∧ ∃ J : ℕ, ∀ j : ℕ, J ≤ j → c * n j ≤ (n (j+1) : ℝ))
    (a : ℝ) (ha : 2 < a) :
    (∃ t : ℝ, a < t ∧ GoodApprox (∑' j : ℕ, (2 : ℝ)⁻¹ ^ n j) t) ↔
    ∃ (H : ℕ) (y : ℝ), 8 ≤ H ∧ a < y ∧
      ∀ M : ℕ, ∃ m : ℕ, 0 < m ∧ M ≤ m ∧ Beats n m H y := by sorry
