import Conjectures.ABSSProbMean

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}

private theorem avg_sq_diff (hs : ∑ s, p s = 1) (f : Ω → ℝ) (a : ℝ) :
    avg p (fun i => (f i - a)^2) = avg p (fun i => f i^2) + (-2*a)*avg p f + a^2 := by
  rw [← avg_mul,← avg_add,← avg_const hs (a^2),← avg_add]
  exact congrArg (avg p) (funext fun i => by ring)

/-- Bound the variance by comparing the value to a maximizing choice. -/
theorem avg_sq_center (hp : ∀ i, 0 ≤ p i) (hs : ∑ s, p s = 1)
    {f D : Ω → ℝ} {b : ℝ} (h : ∀ i j, f i - f j ≤ D j) (hd : ∀ j, D j ≤ b) :
    avg p (fun i => (f i - avg p f)^2) ≤ b * avg p D := by
  have := nonempty_of_sum_one hs
  obtain ⟨i, _, hi⟩ := exists_max_image univ f univ_nonempty
  refine le_trans (b := avg p (fun j => (f j - f i)^2)) ?_ ?_
  · rw [avg_sq_diff hs,avg_sq_diff hs]
    linarith only [sq_nonneg (f i - avg p f)]
  rw [← avg_mul]
  refine avg_mono hp fun j => ?_
  have hj := sub_nonneg.mpr (hi j (mem_univ j))
  rw [sub_sq_comm,sq]
  exact mul_le_mul ((h i j).trans (hd j)) (h i j) hj (hj.trans ((h i j).trans (hd j)))

end
end ABSS
