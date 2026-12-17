import Conjectures.JointWordMarginal

/-! Reversibility and dissipation of the split–merge operator on the stick
law. We pass to the limit in an identity for a uniform permutation by
pairing each right transposition with itself. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

abbrev stickMean (F : RankTest) := ∫ x, F x ∂(stickProbability : Measure RankSpace)

variable {N : ℕ}

theorem right_swap (F : Perm (Fin N) → ℝ) (u v : Fin N) :
    uniformMean (fun W => F (W * swap u v)) = uniformMean F := by
  unfold uniformMean
  exact congrArg (fun r : ℝ => r / Fintype.card (Perm (Fin N)))
    (Equiv.sum_comp (Equiv.mulRight (swap u v)) F)

def cutPair (F G : Perm (Fin N) → ℝ) := uniformMean fun W => F W * oneCut G W

theorem cut_pair_labels (F G : Perm (Fin N) → ℝ) :
    cutPair F G = pairMean (fun u v => uniformMean fun W => F W * G (W * swap u v)) := by
  unfold cutPair oneCut pairMean
  simp only [← mean_smul]
  rw [mean_comm]
  exact congrArg uniformMean (funext fun _ => mean_comm _)

theorem cut_pair_symm (F G : Perm (Fin N) → ℝ) : cutPair F G = cutPair G F := by
  rw [cut_pair_labels,cut_pair_labels]
  congr 1
  funext u v
  rw [← right_swap (fun W => F W * G (W * swap u v)) u v]
  simp only [mul_assoc,swap_mul_self,mul_one]
  exact congrArg uniformMean (funext fun _ => mul_comm _ _)

theorem cut_pair_bound [NeZero N] (F G : Perm (Fin N) → ℝ) :
    2 * cutPair F G ≤ uniformMean (fun W => F W * F W) + uniformMean (fun W => G W * G W) := by
  have ha (u v : Fin N) :
      2 * uniformMean (fun W => F W * G (W * swap u v)) ≤
        uniformMean (fun W => F W * F W) + uniformMean (fun W => G W * G W) := by
    rw [← right_swap (fun W => G W * G W) u v,← mean_smul,← mean_add]
    exact mean_mono fun W => by nlinarith [sq_nonneg (F W - G (W * swap u v))]
  have he := mean_mono fun u => mean_mono fun v => ha u v
  rw [cut_pair_labels]
  unfold pairMean
  simp only [mean_const,mean_smul] at he
  exact he

def atRank (F : RankTest) (N : ℕ) (W : Perm (Fin (N+1))) := F (rankedCycles N W)

theorem stick_mean_limit (F : RankTest) :
    Tendsto (fun N => uniformMean (atRank F N)) atTop (𝓝 (stickMean F)) := by
  refine (single_convergence F).congr fun N => ?_
  rw [single_ranks,← uniform_ranks_grid]
  rfl

theorem cut_pair_limit (F G : RankTest) :
    Tendsto (fun N => cutPair (atRank F N) (atRank G N)) atTop
      (𝓝 (stickMean (F * splitMerge G))) := by
  have he : Tendsto (fun N => cutPair (atRank F N) (atRank G N) -
      uniformMean (atRank (F * splitMerge G) N)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hp : 0 < ‖F‖ + 1 := by positivity
    let δ := ε / (‖F‖ + 1)
    have hd : 0 < δ := div_pos hε hp
    filter_upwards [uniform_oneCut G hd] with N hN
    rw [Real.dist_eq,sub_zero]
    refine (mean_diff (K := ‖F‖ * δ) fun W => ?_).trans_lt ?_
    · change |F (rankedCycles N W) * oneCut (atRank G N) W -
        F (rankedCycles N W) * splitMerge G (rankedCycles N W)| ≤ _
      rw [← mul_sub,abs_mul]
      exact mul_le_mul (by simpa using F.norm_coe_le_norm (rankedCycles N W))
        (hN W) (abs_nonneg _) (norm_nonneg _)
    · calc
        _ < (‖F‖ + 1) * δ := by gcongr; linarith
        _ = ε := mul_div_cancel₀ _ hp.ne'
  have hh := he.add (stick_mean_limit (F * splitMerge G))
  simpa only [sub_add_cancel,zero_add] using hh

theorem reversible (F G : RankTest) :
    stickMean (F * splitMerge G) = stickMean (splitMerge F * G) := by
  rw [mul_comm (splitMerge F)]
  exact tendsto_nhds_unique (cut_pair_limit F G)
    ((cut_pair_limit G F).congr fun _ => cut_pair_symm _ _)

theorem contraction (G : RankTest) :
    stickMean (splitMerge G * splitMerge G) ≤ stickMean (G * G) := by
  let F := splitMerge G
  have hu := le_of_tendsto_of_tendsto'
    ((cut_pair_limit F G).const_mul 2)
    ((stick_mean_limit (F * F)).add (stick_mean_limit (G * G)))
    (fun N => cut_pair_bound (atRank F N) (atRank G N))
  unfold F at hu
  linarith


end
end FerayNonpower.Joint
