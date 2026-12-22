import Mathlib

namespace Prove2MeFallatXing

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def eig {n : ℕ} (A : Square n) (x : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ ∀ i, (∑ j, A i j * v j) = x * v i

noncomputable def extremizer (n k : ℕ) (a : ℝ) : Square n :=
  fun i j => if i.val < k ∧ j.val < k then a else 1

noncomputable def valueSq (n k : ℕ) (a : ℝ) : ℝ :=
  (n : ℝ)^2 + (1-a) * (2 * n * (k : ℝ) - (3+a) * (k : ℝ)^2)

end Prove2MeFallatXing
