import Conjectures.CliqueFreePackingSharpSizing
import Conjectures.CliqueFreePackingFlow

/-! Scale the surviving board by its own order. The same rectangle
estimates give the next proposal matrix and the final Hall cuts. -/

namespace CliqueFreePacking.Sharp
open Finset
noncomputable section

variable {I J : Type} {R : Finset I} {S : Finset J} {k p η e : ℝ} {w : I → J → ℝ}

structure Feasible (R : Finset I) (S : Finset J) (w : I → J → ℝ) (k p η e : ℝ) :
    Prop where
  size : Sizing k R.card p η e
  square : R.card = S.card
  nn : ∀ i ∈ R, ∀ j ∈ S, 0 ≤ w i j
  rows : ∀ i ∈ R, p*(1-η/10) ≤ ∑ j ∈ S, w i j
  cols : ∀ j ∈ S, p*(1-η/10) ≤ ∑ i ∈ R, w i j
  upper : ∀ X ⊆ R, ∀ Y ⊆ S, CliqueFreePacking.mass w X Y ≤
      (X.card:ℝ)*Y.card/k + e * max (X.card:ℝ) Y.card

namespace Feasible
variable (f : Feasible R S w k p η e)
include f

theorem scaled_rows : ∀ i ∈ R, 1-η/5 ≤ ∑ j ∈ S, k/R.card*w i j := by
  intro i hi
  rw [← mul_sum]
  exact f.size.row (f.rows i hi)

theorem scaled_cols : ∀ j ∈ S, 1-η/5 ≤ ∑ i ∈ R, k/R.card*w i j := by
  intro j hj
  rw [← mul_sum]
  exact f.size.row (f.cols j hj)

theorem scaled_upper : ∀ X ⊆ R, ∀ Y ⊆ S,
    CliqueFreePacking.mass (fun i j => k/R.card*w i j) X Y ≤
      (X.card:ℝ)*Y.card/R.card + η/20 * max (X.card:ℝ) Y.card := by
  intro X hx Y hy
  have hk := f.size.initial
  have hr := f.size.pos
  have h := mul_le_mul_of_nonneg_left (f.upper X hx Y hy)
    (by positivity : 0 ≤ k/R.card)
  simp only [CliqueFreePacking.mass,← mul_sum] at h ⊢
  refine h.trans ?_
  rw [mul_add,← mul_assoc _ e,show k/R.card*((X.card:ℝ)*Y.card/k) =
    X.card*Y.card/R.card by field_simp]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right f.size.additive
    (le_max_of_le_left (Nat.cast_nonneg _)))

theorem matrix :
    ∃ y : I → J → ℝ, (∀ i ∈ R, ∀ j ∈ S, 0 ≤ y i j ∧ p*(1-η)*y i j ≤ w i j) ∧
      (∀ i ∈ R, ∑ j ∈ S, y i j = 1) ∧ (∀ j ∈ S, ∑ i ∈ R, y i j = 1) := by
  have h := div_pos f.size.initial f.size.pos
  have hs := f.size.small
  have hη := f.size.slack
  obtain ⟨y,hy,a,b⟩ := fractional_matching (τ := η/5) (ξ := η/20) (w := fun i j => k/R.card*w i j)
    f.square (by positivity) (by linarith) (fun i hi j hj => mul_nonneg h.le (f.nn i hi j hj))
    f.scaled_rows f.scaled_cols f.scaled_upper
  refine ⟨y,fun i hi j hj => ?_,a,b⟩
  obtain ⟨hn,hu⟩ := hy i hi j hj
  refine ⟨hn,le_of_mul_le_mul_left ?_ h⟩
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right f.size.factor hn).trans hu

theorem critical {X : Finset I} {Y : Finset J} (hx : X ⊆ R) (hy : Y ⊆ S)
    (hs : R.card < X.card + Y.card) :
    1/4 * min (X.card:ℝ) Y.card ≤
      CliqueFreePacking.mass (fun i j => k/R.card*w i j) X Y := by
  have hη := f.size.slack
  have ht := f.size.small
  have h := (rectangle_bounds (fun i j => k/R.card*w i j) f.square
    (by positivity) (by linarith) f.scaled_rows f.scaled_cols f.scaled_upper hx hy hs).2
  exact (mul_le_mul_of_nonneg_right (by linarith)
    (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans h

end Feasible
end
end CliqueFreePacking.Sharp
