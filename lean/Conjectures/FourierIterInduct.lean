import Conjectures.FourierIterPower

namespace FourierDim.Iter

/-- Iterate as long as the class count exceeds C*u. The last step can
cross below the threshold, so we bound its cost separately by u. -/
theorem iterate {ι : Type} (count rank : ι → ℕ) (u C target : ℝ)
    (hu : 0 < u) (hC : 1 ≤ C)
    (stop : ∀ i, target ≤ (rank i:ℝ) + count i)
    (step : ∀ i, C*u < count i → ∃ j, rank i ≤ rank j ∧
      ((count i:ℝ)/u)^(1.0005:ℝ)*((rank j:ℝ) - rank i) < (count i:ℝ) - count j)
    (start : ι) (zero : rank start = 0) :
    target ≤ (C+2001)*u := by
  have bound (n : ℕ) (i : ι) (eq : count i = n) (above : C*u < count i) :
      target + 2000*weight u (count i) ≤ (rank i:ℝ) + (C+2001)*u := by
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      have large : u ≤ (count i:ℝ) :=
        (le_mul_of_one_le_left hu.le hC).trans above.le
      have pos := hu.trans_le large
      obtain ⟨j,inc,g⟩ := step i above
      have dr : 0 ≤ (rank j:ℝ) - rank i := sub_nonneg.mpr (Nat.cast_le.mpr inc)
      have drop : (count j:ℝ) < count i := sub_pos.mp
        (lt_of_le_of_lt (by positivity) g)
      have cost := scale_cost hu pos g.le
      by_cases more : C*u < (count j:ℝ)
      · have decrease : count j < n := (Nat.cast_lt.mp drop).trans_eq eq
        have pj := (mul_pos (lt_of_lt_of_le zero_lt_one hC) hu).trans more
        have next := ih _ decrease j rfl more
        linarith only [next,cost,telescope hu pos pj]
      · have final : (rank j:ℝ) - rank i ≤ u :=
          cost.trans ((mul_le_of_le_one_right (weight_nonneg hu pos.le)
            (sub_le_self _ (by positivity))).trans (weight_le hu large))
        linarith only [stop j,final,not_lt.mp more,weight_le hu large]
  by_cases above : C*u < (count start:ℝ)
  · have h := bound _ start rfl above
    rw [zero,Nat.cast_zero] at h
    linarith only [h,weight_nonneg hu (Nat.cast_nonneg (α:=ℝ) (count start))]
  · have h := stop start
    rw [zero,Nat.cast_zero] at h
    linarith only [h,not_lt.mp above,hu]

end FourierDim.Iter
