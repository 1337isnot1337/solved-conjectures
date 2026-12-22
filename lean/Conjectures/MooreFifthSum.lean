import Conjectures.MooreFifthWeights

namespace MooreGap.Fifth
open Finset Matrix Spectrum EvenWalk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

theorem contribution (hs : |σ| = 1)
    (U : Joint.Data G d 4 c σ) (hz : 8 ≤ (d:ℝ)-1) (sm : 8*Joint.gap V d 4 ≤ (d:ℝ)-1)
    {b : ℤ} (hb : 1 ≤ |(b:ℝ)|) (ub : |(b:ℝ)| ≤ Joint.gap V d 4)
    (pick : ∀ l ∈ other U, (U.e l ≠ (b:ℝ) ↔ l ∈ nonlinear U)) (L : ℕ) (l : V) :
    (if l ∈ nonlinear U then y U l else 0) -
        (9/4*((d:ℝ)-1)) * ((if l ∈ active U b then 1 else 0) - weights U b L l)
      ≤ y U l * weights U b L l := by
  obtain ⟨lo,hi⟩ := w_limits U hb ub L l
  by_cases hl : l ∈ other U
  · have eq : l ∈ active U b ↔ l ∈ nonlinear U := by simpa [active] using pick l hl
    simp only [eq] at hi ⊢
    split
    next hit =>
      rw [ite_eq_left hit] at hi
      have up := (le_abs_self _).trans (bounds hz sm (close hs U hl)).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr hi)]
    next skip =>
      rw [ite_eq_right skip] at hi
      rw [hi.antisymm lo]
      simp
  · have ne : l ∉ nonlinear U := fun mem => hl (mem_filter.mp mem).1
    rw [ite_eq_right ne]
    exact le_trans (sub_nonpos.mpr (mul_nonneg (by linarith) (sub_nonneg.mpr hi)))
      (mul_nonneg (principal_pos U l hl) lo)

theorem w_strong (hd : 1 ≤ d) (hs : |σ| = 1) (h : Data G d 4 c σ)
    (U : Joint.Data G d 4 c σ) (hz : 8 ≤ (d:ℝ)-1) (sm : 8*Joint.gap V d 4 ≤ (d:ℝ)-1)
    (small : Small U) {b : ℤ} (hb : 1 ≤ |(b:ℝ)|) (ub : |(b:ℝ)| ≤ Joint.gap V d 4)
    (pick : ∀ l ∈ other U, (U.e l ≠ (b:ℝ) ↔ l ∈ nonlinear U))
    {L : ℕ} (low : (2*(2*Joint.gap V d 4))^8 ≤ (L:ℝ)) :
    1/10 * (active U b).card * ((d:ℝ)-1) ≤
      ∑ l, (y U l + ((d:ℝ)-1)) * weights U b L l := by
  have tot := sum_le_sum (s:=univ) (fun l _ => contribution hs U hz sm hb ub pick L l)
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,← sum_filter,← sum_filter,
    filter_mem_eq_inter,univ_inter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,mul_one] at tot
  have pos : 0 ≤ (d:ℝ)-1 := by linarith
  have high := mul_le_mul_of_nonneg_right (w_lower hd hs h U hb ub low) pos
  have neg := small_active h U hb pos small
  simp only [add_mul,sum_add_distrib,← mul_sum]
  linarith only [tot,high,neg,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (active U b).card) pos]

end
end MooreGap.Fifth
