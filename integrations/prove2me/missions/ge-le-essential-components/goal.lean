import Definitions.Def_Prove2MeIntegerComponents

open Prove2MeIntegerComponents

theorem Prove2MeIntegerComponents.one_shift (r : ℕ) (hr : 1 ≤ r) :
    ∃ (H : Set ℕ) (C : ℝ), 0 < C ∧ 0 ∈ H ∧ (∀ k : ℕ, 2 ^ k ∈ H) ∧
      (∀ x : ℕ, 2 ≤ x → ((H ∩ Set.Iic x).ncard : ℝ) ≤
        C * Real.log x ^ (1 + 1 / (r : ℝ))) ∧
      ∀ (A : Set ℕ) (N : ℕ), 1 ≤ N →
        ∃ b ∈ H, 0 < b ∧ leastFreq A N + leastFreq A N * (1 - leastFreq A N) /
          (3072 * ((r : ℝ) + 2)) ≤ freq (A ∪ (fun a => a + b) '' A) N := by sorry
