import Definitions.Def_Prove2MeCatalystEntropy

open MeasureTheory

open Prove2MeCatalystEntropy

theorem Prove2MeCatalystEntropy.criterion (x y : ℕ → ℝ) (hx : finiteProb x) (hy : finiteProb y)
    (he : entropyOf y < entropyOf x)
    (hp : ∀ s : ℝ, 1 < s → (∑' i, x i ^ s) < ∑' i, y i ^ s) :
    (∃ c : ℕ → ℝ, finiteProb c ∧ ∀ p : ℝ, 0 ≤ p → excess x c p ≤ excess y c p) ↔
      IntegrableOn (fun t : ℝ => t * max 0 (massAbove x t - massAbove y t)) (Set.Ioi 0) := by sorry
