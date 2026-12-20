import Conjectures.CliqueFreePackingSharpFeasible

/-! Transfer the Hall cuts and upper line bounds to the final weights,
scaling separately by the remaining order of each board. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section
variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {b : B} {z : Fin k ⊕ V}
    {f : Weights B k V} {p η e d : ℝ}

private theorem scale_sum {J : Finset (Cell B k V)} (hj : J ⊆ support D b) :
    ∑ i ∈ J, scaled D 1 f.w i = k / ((D b).rows.card : ℝ) * ∑ i ∈ J, f.w i := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [scaled,one_pow,one_mul,(supported_iff.mp (hj hi)).1]

theorem Supplied.critical (s : Supplied D f p η e)
    {X : Finset (Fin k)} {Y : Finset V} (hx : X ⊆ (D b).rows) (hy : Y ⊆ (D b).cols)
    (hc : X.card + Y.card = (D b).rows.card + 1) :
    1/4 * min (X.card:ℝ) Y.card ≤ ∑ i ∈ box (support D b) row col X Y, scaled D 1 f.w i := by
  have hs : box (support D b) row col X Y ⊆ support D b := by
    intro i hi
    simp only [box,mem_filter] at hi
    exact hi.1
  rw [scale_sum hs,matrix_box f.w hx hy]
  have h := (s b).critical hx hy (by omega)
  simpa only [CliqueFreePacking.mass,← mul_sum] using h

theorem Supplied.total (s : Supplied D f p η e) (l : Live D f p η) (hz : z ∈ sites D b)
    (up : ∑ i ∈ line D b z, f.u b z i ≤ 1+η/40) :
    ∑ i ∈ line D b z, scaled D 1 f.w i ≤ 2 := by
  have h := (s b).size
  rw [scale_sum (line_subset _ _ _)]
  exact h.top (l.upper_total h.time.le h.slack h.small hz up)

theorem Supplied.weight (s : Supplied D f p η e) (l : Live D f p η) (i : Cell B k V) :
    0 ≤ scaled D 1 f.w i ∧ scaled D 1 f.w i ≤ 4*p*f.x i := by
  have h := (s i.1).size
  have hp := h.time
  simp only [scaled,one_pow,one_mul]
  refine ⟨mul_nonneg (by positivity) (l.nonneg hp.le _),?_⟩
  by_cases hi : i ∈ support D i.1
  · obtain ⟨_,hr,hc,_⟩ := supported_iff.mp hi
    have u₁ := l.upper i.1 (.inl (row i)) (inl_mem_disjSum.mpr hr)
    have u₂ := l.upper i.1 (.inr (col i)) (inr_mem_disjSum.mpr hc)
    have p₂ := hp.le.trans (l.lower i.1 (.inr (col i)) (inr_mem_disjSum.mpr hc))
    have hn := h.slack
    have hπ : f.πr i.1 (row i) * f.πc i.1 (col i) ≤ 2*p*p := by
      refine (mul_le_mul u₁ u₂ p₂ (by positivity)).trans ?_
      have a : 1+η/100 ≤ 4/3 := by linarith only [h.small]
      have c := pow_le_pow_left₀ (by positivity) a 2
      linarith only [mul_le_mul_of_nonneg_right c (sq_nonneg p),sq_nonneg p]
    rw [Weights.w]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hπ (l.nn i))
      (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h.scale (mul_nonneg hp.le (l.nn i))]
  simp [Weights.w,l.zero hi]

end
end CliqueFreePacking.Sharp
