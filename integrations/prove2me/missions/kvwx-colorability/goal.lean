import Mathlib

theorem Prove2MeKVWX.exact_moments (ε : ℝ) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ q : ℕ, (n : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ (q : ℝ) →
        ∃ S : Finset (Finset (Fin n × Fin n)),
        ∃ w : Finset (Fin n × Fin n) → ℝ,
          (∀ E ∈ S, 0 ≤ w E ∧
            ∃ c : Fin n → Fin q, ∀ e ∈ E, e.1 < e.2 ∧ c e.1 ≠ c e.2) ∧
          (∑ E ∈ S, w E) = 1 ∧
          ∀ A : Finset (Fin n × Fin n), (∀ e ∈ A, e.1 < e.2) →
            (A.card : ℝ) ≤ κ * (Real.log n) ^ 2 →
            ∀ B : Finset (Fin n × Fin n), B ⊆ A →
              (∑ E ∈ S, if E ∩ A = B then w E else 0) = ((1 : ℝ) / 2) ^ A.card := by sorry
