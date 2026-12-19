import Conjectures.NonpowerWordAdjacentMerge

/-! The remaining stick telescopes against the born pieces. Only
summability and positivity are required to rank the pieces. The sum
need not be proved equal to one for the deterministic calculation. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {u : RankSpace}

def remainingStick (u : RankSpace) (k : ℕ) := ∏ i ∈ range k, (1 - u i)

theorem remaining_succ (u : RankSpace) (k : ℕ) :
    remainingStick u (k+1) = remainingStick u k * (1 - u k) := prod_range_succ _ _

theorem remaining_sum (u : RankSpace) (k : ℕ) :
    (∑ i ∈ range k, stickWeights u i) + remainingStick u k = 1 := by
  induction k with
  | zero => simp [remainingStick]
  | succ k ih =>
    rw [sum_range_succ,remaining_succ,show stickWeights u k = u k * remainingStick u k from rfl]
    linarith

theorem remaining_nonneg (hu : u ∈ rankCube) (k : ℕ) : 0 ≤ remainingStick u k :=
  prod_nonneg fun i _ => sub_nonneg.mpr (hu i).2

theorem pieces_nonneg (hu : u ∈ rankCube) (k : ℕ) : 0 ≤ stickWeights u k :=
  mul_nonneg (hu k).1 (remaining_nonneg hu k)

theorem pieces_summable (hu : u ∈ rankCube) : Summable (stickWeights u) :=
  summable_of_sum_range_le (pieces_nonneg hu) (c := 1) fun k => by
    linarith [remaining_sum u k,remaining_nonneg hu k]

theorem pieces_pos (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    0 < stickWeights u k :=
  mul_pos (hu k).1 (prod_pos fun i _ => sub_pos.mpr (hu i).2)

theorem open_fraction_support :
    ∀ᵐ u ∂fractionLaw, ∀ k, u k ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ae_all_iff.mpr fun i => ?_
  apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
  rw [fractionLaw,Measure.infinitePi_map_eval,unitUniform,← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem joinAt_cube (hu : u ∈ rankCube) (k : ℕ) : joinAt k u ∈ rankCube := by
  intro i
  rw [joinAt]
  split
  · have hp := sub_nonneg.mpr (hu k).2
    refine ⟨add_nonneg (mul_nonneg hp (hu (k+1)).1) (hu k).1,?_⟩
    change (1 - u k) * u (k+1) + u k ≤ 1
    linarith [mul_le_of_le_one_right hp (hu (k+1)).2]
  exact hu _

end
end FerayNonpower
