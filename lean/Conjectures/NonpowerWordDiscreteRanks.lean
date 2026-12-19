import Conjectures.NonpowerWordPairWeights

/-! The exact law of a discrete step as a function of the ranked input.
This also fixes the offset convention for the limiting uniform cut. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {N : ℕ}

theorem rank_grid (W : Perm (Fin (N+1))) (i : ℕ) :
    rankedCycles N W i = gridParts N (rankedCycles N W i) / ((N : ℝ)+1) := by
  have he (l : ℕ) : gridParts N (l / ((N : ℝ)+1)) = l := by
    rw [gridParts,div_mul_cancel₀ _ (by positivity),Nat.floor_natCast]
  unfold rankedCycles
  simp only [he]

def discreteMove (N : ℕ) (F : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (i j : ℕ) :=
  if i = j then
    offsetMean (gridParts N (x i)) (fun d =>
      F (rankSplit i x (d / (gridParts N (x i) : ℝ))))
  else F (rankMerge i j x)

theorem oneCut_by_ranks (F : (ℕ → ℝ) → ℝ) (W : Perm (Fin (N+1))) :
    oneCut (fun P => F (rankedCycles N P)) W =
      rankPairMean (firstLetters W).card (rankedCycles N W)
        (discreteMove N F (rankedCycles N W)) := by
  let p := profile reaches W
  let g := fun a b => F (readRanks (mergeProfile reaches a b p))
  let f := fun a => offsetMean (gridParts N a) fun d =>
    F (readRanks (splitProfile reaches N (gridParts N a) d p))
  rw [oneCut_ranked]
  refine Eq.trans ?_ ((pair_by_ranks W g f).trans ?_)
  · apply congrArg uniformMean
    funext v
    unfold f
    rw [local_grid]
    exact conditional_pair W v (g (localMass W v))
      (fun j => F (readRanks (splitProfile reaches N (cycleLength W v) j p)))
  · have hv := ranked_view W
    have hn := (ranked_subPartition W).1
    apply congrArg (rankPairMean _ _)
    funext i j
    unfold discreteMove
    by_cases he : i = j
    · rw [ite_eq_left he,ite_eq_left he]
      unfold f offsetMean
      apply congrArg (· / _)
      exact sum_congr rfl fun d hd =>
        congrArg F (split_read hv hn (mem_range.mp hd) (rank_grid W i))
    rw [ite_eq_right he,ite_eq_right he]
    exact congrArg F (merge_read hv hn he)

end
end FerayNonpower
