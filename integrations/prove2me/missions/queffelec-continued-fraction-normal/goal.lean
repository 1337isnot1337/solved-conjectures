import Definitions.Def_Prove2MeSparseNormal

open Prove2MeSparseNormal

theorem Prove2MeSparseNormal.sparse_example (b : ℕ) (hb : 2 ≤ b) (θ : ℝ) (hl : 2 ≤ θ) (hu : θ ≤ 5/2)
    (A : ℕ → ℕ) (ha : Monotone A) (hi : ∀ K : ℕ, ∃ i, K ≤ A i) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ Liouville x ∧ NormalCF x ∧
      (∀ i, digit b x i ≤ 1) ∧
      (∀ L : ℕ, ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → i < j →
        digit b x i = 1 → digit b x j = 1 → L ≤ j-i) ∧
      (∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        ((Finset.range m).filter fun i => digit b x i = 1).card ≤ A m) ∧
      ∀ y : ℝ, (∃ s : ℕ → ℕ, StrictMono s ∧
        Filter.Tendsto (fun i => (complexity b x (s i) : ℝ) / s i)
          Filter.atTop (nhds y)) ↔ 1 ≤ y ∧ y ≤ θ := by sorry
