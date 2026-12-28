import Definitions.Def_Prove2MeIntersectingShadows

open Prove2MeIntersectingShadows

theorem Prove2MeIntersectingShadows.positive_degree (t j w k : ℕ) (hj : 1 ≤ j) (hjt : j < t) (hk : t + w + 1 < k) :
    let d := t + w + 1
    let m := t + 2*w + 2
    let g := ratio t j w
    let C := m.choose d
    ∃ K : ℝ, IsGreatest (Candidates t j d m g) K ∧ K < 2 * C ∧
      (w = 0 → K = C) ∧
      Filter.Tendsto (fun n : ℕ => (bad n k t j g : ℝ) / n.choose (k-d))
        Filter.atTop (nhds K) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (bad n k t j g : ℝ) ≤ K * n.choose (k-d) := by sorry
