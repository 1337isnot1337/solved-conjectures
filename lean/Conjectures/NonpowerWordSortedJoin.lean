import Conjectures.NonpowerWordStickPieces

/-! Joining the fractions at two adjacent birth times adds those two
pieces and preserves every other weight. Consequently it is an allowed
positive merger on the ranked state space. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {i k : ℕ}

theorem joinAt_before (u : RankSpace) (hi : i < k) : joinAt k u i = u i := by
  rw [joinAt,ite_eq_right hi.ne,afterSplice,ite_eq_left hi]

theorem joinAt_after (u : RankSpace) (hi : k < i) : joinAt k u i = u (i+1) := by
  rw [joinAt,ite_eq_right hi.ne',afterSplice,ite_eq_right hi.not_gt]

theorem remaining_before (u : RankSpace) (hi : i ≤ k) :
    remainingStick (joinAt k u) i = remainingStick u i :=
  prod_congr rfl fun _ hj => congrArg (fun a => 1 - a)
    (joinAt_before u ((mem_range.mp hj).trans_le hi))

theorem remaining_after (u : RankSpace) (hi : k < i) :
    remainingStick (joinAt k u) i = remainingStick u (i+1) := by
  change k+1 ≤ i at hi
  induction i,hi using Nat.le_induction with
  | base =>
    rw [remaining_succ,remaining_before u le_rfl,remaining_succ u,remaining_succ u,
      joinAt,ite_eq_left rfl]
    dsimp only [joinedFraction]
    ring
  | succ i hi ih =>
    rw [remaining_succ,ih,joinAt_after u hi,remaining_succ u (i+1)]

theorem adjacent_sticks (u : RankSpace) (k : ℕ) :
    JoinsAdjacent (stickWeights u) (stickWeights (joinAt k u)) k := by
  have h (w : RankSpace) (j) : stickWeights w j = w j * remainingStick w j := rfl
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [h,h,remaining_before u hi.le,joinAt_before u hi]
  · rw [h,h,h,remaining_succ,remaining_before u le_rfl,joinAt,ite_eq_left rfl]
    dsimp only [joinedFraction]
    ring
  intro i hi
  rw [h,h,remaining_after u hi,joinAt_after u hi]

theorem ranked_joinAt {u : RankSpace} (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    ∃ i j, i ≠ j ∧ 0 < rankedSticks u i ∧ 0 < rankedSticks u j ∧
      rankedSticks (joinAt k u) = rankMerge i j (rankedSticks u) := by
  have hc : u ∈ rankCube := fun i => Set.Ioo_subset_Icc_self (hu i)
  have hj := joinAt_cube hc k
  exact sorted_adjacent (adjacent_sticks u k) (pieces_summable hc) (pieces_summable hj)
    (pieces_nonneg hc) (pieces_nonneg hj) (pieces_pos hu _) (pieces_pos hu _)

end
end FerayNonpower
