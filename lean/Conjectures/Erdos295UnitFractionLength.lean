import Conjectures.Erdos295UnitFractionLength.Section4
import Conjectures.Erdos295UnitFractionLength.Bound10

/-!
# Erdős Problem 295: short intervals for the unit-fraction length

Let `k(N)` be the least number of distinct integers `≥ N` whose reciprocals sum to `1`, and
`h(N)` the least `m` with `1/N + ⋯ + 1/(N+m-1) ≥ 1`. The written note proves
`#{N ≤ X : k(N) ≤ h(N) + 1} ≪ X^θ` for every `θ > θ₀ = (4 - √7)/3` (Theorem 1).

This module proves unconditionally:

* the definitions of `k`, `h` and their basic bounds (`h_le_k`, `h_lower`, `h_upper`);
* the exact loss identity (7) (`reciprocal_loss`) and the arithmetic lemmas of Section 2;
* the Diophantine bound `‖d e‖ ≫ 1/(d log 2d)` from Euler's continued fraction
  (`e_approx_lower`);
* display (9) (`bound9`) and display (10) (`bound10`);
* all of Section 4 and the README corollary (`excess_count_of_theorem1`).

Theorem 1 is proved from one further claim of the note, Theorem 2 (separation of the edited
cores), taken as a named hypothesis: `theorem1_of_theorem2 : Theorem2 → Theorem1`.
-/

namespace Erdos295UnitFractionLength

/-- **Theorem 1, conditional on Theorem 2** (a claim of the note). -/
theorem theorem1_of_theorem2 (h2 : Theorem2) : Theorem1 :=
  theorem1_of_bounds h2 bound9 bound10

/-- **The README corollary, conditional on Theorem 2**: for fixed `C < (5-e)/2` and `θ > θ₀`,
`#{N ≤ X : k(N) - (e-1)N ≤ C} ≪ X^θ`. -/
theorem excess_count_of_theorem2 (h2 : Theorem2) {θ : ℝ} (hθ : theta0 < θ) {C : ℝ}
    (hC : C < (5 - Real.exp 1) / 2) :
    ∃ K : ℝ, ∀ X : ℕ, 1 ≤ X → ((excessStarts C X).card : ℝ) ≤ K * (X : ℝ) ^ θ :=
  excess_count_of_theorem1 (theorem1_of_theorem2 h2) hθ hC

end Erdos295UnitFractionLength


namespace Erdos295UnitFractionLength

open Finset

/-- Sanity check of the definitions: `h(2) = 3` (`1/2 + 1/3 < 1 ≤ 1/2 + 1/3 + 1/4`). -/
theorem h_two : h 2 = 3 := by
  apply le_antisymm
  · apply Nat.sInf_le
    show (1 : ℚ) ≤ recip (Ico 2 (2 + 3))
    simp [recip]; norm_num [Finset.sum_Ico_succ_top]
  · by_contra hlt
    rw [not_le] at hlt
    have hm := h_mem (N := 2) (by norm_num)
    interval_cases hh : h 2 <;> simp [recip] at hm <;> norm_num [Finset.sum_Ico_succ_top] at hm

/-- `k(2) = 3`, attained by `{2, 3, 6}`; the lower bound is `h_le_k`. -/
theorem k_two : k 2 = 3 := by
  apply le_antisymm
  · have : IsRep 2 {2, 3, 6} := by
      refine ⟨by decide, ?_⟩
      simp [recip]; norm_num
    simpa using k_le_card this
  · simpa [h_two] using h_le_k (N := 2) (by norm_num)

/-- `k(1) = h(1) = 1`. -/
theorem k_one : k 1 = 1 ∧ h 1 = 1 := by
  have hk : k 1 ≤ 1 := by
    have : IsRep 1 {1} := ⟨by decide, by simp [recip]⟩
    simpa using k_le_card this
  have hh : 1 ≤ h 1 := by
    by_contra h0
    have hm := h_mem (N := 1) le_rfl
    have : h 1 = 0 := by omega
    rw [this] at hm; simp [recip] at hm; norm_num at hm
  have := h_le_k (N := 1) le_rfl
  omega

/-- So `2 ∈ shortStarts X` for `X ≥ 2`: the count in `Theorem1` is not trivially zero. -/
example : 2 ∈ shortStarts 2 := by
  simp [shortStarts, k_two, h_two]

end Erdos295UnitFractionLength
