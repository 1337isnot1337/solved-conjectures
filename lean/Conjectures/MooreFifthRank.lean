import Conjectures.MooreFifthChoice

namespace MooreGap.Fifth
open Finset Matrix Spectrum EvenWalk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

def active (U : Joint.Data G d 4 c σ) (b : ℤ) := univ.filter fun l => U.e l ≠ (b:ℝ)

theorem active_size (h : Data G d 4 c σ) (U : Joint.Data G d 4 c σ)
    {b : ℤ} (hb : 1 ≤ |(b:ℝ)|) :
    (Fintype.card V:ℝ) ≤ (active U b).card * (Joint.gap V d 4+1) := by
  have upper : ((active U b).card:ℝ) ≤ Fintype.card V :=
    Nat.cast_le.mpr (card_le_univ _)
  have le : (Fintype.card V:ℝ) * |(b:ℝ)| ≤
      (active U b).card * (Joint.gap V d 4 + |(b:ℝ)|) := calc
    _ = |∑ l, (U.e l - (b:ℝ))| := by
      rw [sum_sub_distrib,sum_e h,sum_const,card_univ,nsmul_eq_mul,zero_sub,abs_neg,
        abs_mul]
      simp
    _ ≤ ∑ l, |U.e l - (b:ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, (if U.e l ≠ (b:ℝ) then Joint.gap V d 4 + |(b:ℝ)| else 0) := by
      apply sum_le_sum
      intro i _
      split
      · exact (abs_sub _ _).trans (add_le_add_left (U.bound i) _)
      next eq => simp [not_ne_iff.mp eq]
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  nlinarith only [le,mul_nonneg (sub_nonneg.mpr upper) (sub_nonneg.mpr hb)]

theorem small_active (h : Data G d 4 c σ) (U : Joint.Data G d 4 c σ)
    {b : ℤ} (hb : 1 ≤ |(b:ℝ)|) (hz : 0 ≤ (d:ℝ)-1) (small : Small U) :
    -(1/1000) * (active U b).card * ((d:ℝ)-1) ≤ ∑ l ∈ nonlinear U, y U l := by
  have a : 0 < Joint.gap V d 4 + 1 := by unfold Joint.gap; positivity
  have upper := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (active_size h U hb) (by norm_num : (0:ℝ) ≤ 1/1000)) hz
  unfold Small at small
  have bound := small.trans upper
  apply le_of_mul_le_mul_left _ a
  linarith only [bound,mul_le_mul_of_nonneg_left (neg_le_abs (∑ l ∈ nonlinear U, y U l)) a.le]

end
end MooreGap.Fifth
