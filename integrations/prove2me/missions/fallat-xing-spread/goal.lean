import Definitions.Def_Prove2MeFallatXing

open Prove2MeFallatXing

theorem Prove2MeFallatXing.spread_maximum (n : ℕ) (hn : 2 ≤ n) (a : ℝ)
    (ha : -1 ≤ a) (ha' : a < 1) (k : ℕ)
    (hk : |(k : ℝ) - n / (3+a)| ≤ 1/2) :
    (extremizer n k a).rank = 2 ∧
    (∃ x y : ℝ, eig (extremizer n k a) x ∧ eig (extremizer n k a) y ∧
      (x-y)^2 = valueSq n k a) ∧
    ∀ A : Square n, (∀ i j, A i j = A j i) →
      (∀ i j, a ≤ A i j ∧ A i j ≤ 1) →
      ∀ x y : ℝ, eig A x → eig A y → (x-y)^2 ≤ valueSq n k a := by sorry
