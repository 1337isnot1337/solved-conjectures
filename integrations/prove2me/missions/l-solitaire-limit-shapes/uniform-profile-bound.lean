import Definitions.Def_Prove2MeLSolitaireLimitShapes

open Prove2MeLSolitaireLimitShapes

open scoped BigOperators

theorem Prove2MeLSolitaireLimitShapes.uniform_profile_bound (L : Set ℕ) (hL : 1 ∈ L) (n : ℕ) (hn : 0 < n)
    (ρ ζ : List ℕ) (hρ : Recurrent L n ρ) (hζ : StableReference L n ζ)
    (a ε x : ℝ) (ha : 0 < a) (he : 0 < ε) (hx : ε ≤ x) (hscale : 2 ≤ a*ε) :
    |profile a ρ x-profile a ζ x| ≤ 4/(a*ε^2)+Real.sqrt 2/(ε*Real.sqrt n) := by sorry
