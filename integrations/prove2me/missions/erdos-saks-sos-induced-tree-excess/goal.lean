import Definitions.Def_Prove2MeErdosSaksSos

open Prove2MeErdosSaksSos

theorem Prove2MeErdosSaksSos.sharp_induced_tree_limit
    (c : ℝ) (hc : 0 < c) (ρ : ℕ → ℤ)
    (hρ : Filter.Tendsto (fun n : ℕ => (ρ n : ℝ) * logLogTwo n / (n : ℝ))
      Filter.atTop (nhds c)) :
    ∃ f : ℕ → ℕ,
      (∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → IsMinimaxOrder n (ρ n) (f n)) ∧
      Filter.Tendsto (fun n : ℕ => (f n : ℝ) / logLogTwo n)
        Filter.atTop (nhds (2 + 2 / c)) := by sorry
