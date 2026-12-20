import Conjectures.ErdosFaudreeOrdmanAllocation

/-! A positive test vector bounds the off-diagonal error by the spare
diagonal. The test only needs to hold on the chosen neighborhood. -/

namespace ErdosFaudreeOrdmanRectangle.Allocation
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {D M : I → I → ℝ}
    {v b w : I → ℝ} {J : Finset I}

/-- The quadratic form of the supported error is at most the squared
Euclidean norm. Coordinates outside the support may have zero weight. -/
theorem Cost.contract (d : Cost D) (hv : ∀ i, 0 ≤ v i)
    (hh : ∀ i ∈ J, 0 < v i ∧ mass D v i ≤ v i)
    (u : I → ℝ) (hu : ∀ i, u i ≠ 0 → i ∈ J) :
    bilinear u D u ≤ ∑ i, (u i)^2 := by
  have eq : (fun i => v i * (u i / v i)) = u := by
    funext i
    by_cases hz : u i = 0
    · simp [hz]
    exact mul_div_cancel₀ _ (hh i (hu i hz)).1.ne'
  have key := d.scale hv (fun i => u i / v i)
  rw [eq] at key
  refine key.trans (sum_le_sum fun i _ => ?_)
  by_cases hz : u i = 0
  · simp [hz]
  obtain ⟨hp,hm⟩ := hh i (hu i hz)
  calc
    _ ≤ v i * v i * (u i / v i)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hp.le) (sq_nonneg _)
    _ = _ := by field_simp

/-- If each local off-diagonal deficit is bounded by the geometric mean
of the diagonal slacks times a contracting coefficient, the rank-one
bound holds for every nonnegative vector on this neighborhood. -/
theorem Cost.slack (d : Cost D) (hv : ∀ i, 0 ≤ v i)
    (hh : ∀ i ∈ J, 0 < v i ∧ mass D v i ≤ v i)
    (hb : ∀ i ∈ J, 0 ≤ b i) (hw : ∀ i ∈ J, 0 ≤ w i)
    (diag : ∀ i ∈ J, b i + w i ≤ M i i)
    (pair : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      Real.sqrt (b i) * Real.sqrt (b j) ≤
        M i j + D i j * (Real.sqrt (w i) * Real.sqrt (w j))) :
    Projection M J b := by
  intro u nu hu
  let z (i : I) := Real.sqrt (w i) * u i
  have hc := d.contract hv hh z (fun i hi => hu i
    ((nu i).lt_of_ne (by intro e; simp [z,← e] at hi)))
  have bound : (∑ i, Real.sqrt (b i) * u i)^2 + (∑ i, (z i)^2) ≤
      bilinear u M u + bilinear z D z := by
    have eq : ∑ i, (z i)^2 = ∑ i, ∑ j, if i = j then (z i)^2 else 0 := by simp
    rw [eq,pow_two,sum_mul]
    simp only [bilinear,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rcases (nu i).eq_or_lt with hi|hi
    · simp [z,← hi]
    rcases (nu j).eq_or_lt with hj|hj
    · have hz : i ≠ j := by rintro rfl; exact hi.ne hj
      simp [z,hz,← hj]
    have a := hu i hi
    have b' := hu j hj
    by_cases e : i = j
    · subst j
      simp only [ite_true,z]
      have key := mul_le_mul_of_nonneg_right (diag i a) (sq_nonneg (u i))
      have extra := mul_nonneg (d.nn i i) (sq_nonneg (Real.sqrt (w i) * u i))
      rw [← Real.sq_sqrt (hb i a),← Real.sq_sqrt (hw i a)] at key
      linarith only [key,extra]
    simp only [ite_eq_right e,z]
    linarith only [mul_le_mul_of_nonneg_right (pair i a j b' e) (mul_nonneg hi.le hj.le)]
  linarith only [hc,bound]

end
end ErdosFaudreeOrdmanRectangle.Allocation
