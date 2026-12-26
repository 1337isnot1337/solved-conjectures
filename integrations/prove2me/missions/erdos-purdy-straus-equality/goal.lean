import Definitions.Def_Prove2MeTriangleAreaRatio

open Prove2MeTriangleAreaRatio

theorem Prove2MeTriangleAreaRatio.equality_cases
    (n : ℕ) (hn : 6 ≤ n) (S : Finset (ℝ × ℝ)) (hS : S.card = n) (r : ℝ) :
    let k : ℕ := (n - 1) / 2
    let lower : Set (ℝ × ℝ) := {p | ∃ i : ℕ, i ≤ k ∧ p = ((i : ℝ), 0)}
    let twoRows (P : Set (ℝ × ℝ)) : Prop :=
      ∃ X : Finset ℝ, X.card = n - k - 1 ∧
        (∀ x ∈ X, ∀ y ∈ X, x < y → 1 ≤ y - x ∧ y - x ≤ (k : ℝ)) ∧
        P = lower ∪ Set.prod (X : Set ℝ) {1}
    let hexagon : Set (ℝ × ℝ) :=
      {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}
    let grid : Set (ℝ × ℝ) := Set.prod {0, 1, 2} {0, 1, 2}
    (HasAreaRatio S r ∧ r ≤ (k : ℝ)) ↔
      r = (k : ℝ) ∧
        ∃ a b c d u v : ℝ,
          let P := (fun p : ℝ × ℝ => (a * p.1 + b * p.2 + u, c * p.1 + d * p.2 + v)) ''
            (S : Set (ℝ × ℝ))
          a * d - b * c ≠ 0 ∧
            (twoRows P ∨ (n = 7 ∧ P = hexagon) ∨ (n = 9 ∧ P = grid)) := by sorry
