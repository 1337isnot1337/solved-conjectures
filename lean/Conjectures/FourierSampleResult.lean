import Conjectures.FourierSampleOverlap

namespace FourierDim.Sample
open Finset ABSS Circuits
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {R : Finset (V × V)} {M p : ℝ}

/-- Second moment of the number of ordered edges induced by the sample. -/
theorem moment (lp : 0 ≤ p) (up : p ≤ 1)
    (loop : ∀ e ∈ R, e.1 ≠ e.2) (symm : ∀ e ∈ R, e.swap ∈ R)
    (cap : ∀ x, ((R.filter fun e => e.1 = x).card:ℝ) ≤ M) :
    avg (draw p) (fun ω => count R ω ^ 2) ≤
      ((R.card:ℝ)*p^2)^2 + 2*R.card*p^2 + 4*R.card*M*p^3 := by
  have eq : (fun ω => count R ω ^ 2) =
      fun ω => ∑ e ∈ R, ∑ f ∈ R, seen e ω * seen f ω := by
    funext ω
    rw [count,sq,sum_mul]
    simp only [mul_sum]
  rw [eq,avg_sum (draw p) R (fun e ω => ∑ f ∈ R, seen e ω * seen f ω)]
  apply le_trans (b:=∑ _ ∈ R, ((R.card:ℝ)*p^4 + 2*p^2 + 4*M*p^3))
  · refine sum_le_sum fun e m => ?_
    rw [avg_sum (draw p) R (fun f ω => seen e ω * seen f ω)]
    exact joint_sum lp up loop symm cap e m
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- A quadratic minorant of the hit indicator pays for the overlaps. -/
theorem hit_half (lp : 0 ≤ p) (up : p ≤ 1)
    (loop : ∀ e ∈ R, e.1 ≠ e.2) (symm : ∀ e ∈ R, e.swap ∈ R)
    (cap : ∀ x, ((R.filter fun e => e.1 = x).card:ℝ) ≤ M)
    (enough : 16 ≤ (R.card:ℝ)*p^2) (small : M*p ≤ 1) :
    1/2 ≤ chance (draw p) (fun ω => ∃ e ∈ R, ω e.1 = true ∧ ω e.2 = true) := by
  let E := fun ω : V → Bool => ∃ e ∈ R, ω e.1 = true ∧ ω e.2 = true
  let : DecidablePred E := fun ω => Classical.propDecidable (E ω)
  let μ := (R.card:ℝ)*p^2
  have pos : 0 < μ := lt_of_lt_of_le (by norm_num) enough
  have point (ω : V → Bool) :
      2*μ*count R ω ≤ count R ω ^ 2 + (if E ω then μ^2 else 0) := by
    by_cases h : E ω
    · rw [ite_eq_left h]
      linarith only [sq_nonneg (count R ω - μ)]
    have empty : R.filter (fun e => ω e.1 = true ∧ ω e.2 = true) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun e m k => h ⟨e,m,k⟩
    rw [ite_eq_right h,count_eq,empty]
    simp
  have lower := avg_mono (draw_nn lp up) point
  rw [avg_mul,mean R p loop,avg_add,avg_indicator] at lower
  have upper : avg (draw p) (fun ω => count R ω ^ 2) ≤ μ^2 + 6*μ := by
    refine (moment lp up loop symm cap).trans ?_
    have h := mul_le_mul_of_nonneg_left small pos.le
    unfold μ at *
    linarith only [h]
  change 2*μ*μ ≤ _ at lower
  change 1/2 ≤ chance (draw p) E
  refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos pos)
  have big : 16 ≤ μ := enough
  linarith only [lower,upper,mul_le_mul_of_nonneg_left big pos.le,pos]

end FourierDim.Sample
