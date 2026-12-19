import Conjectures.NonpowerWordPairEstimates

/-! The split–merge operator is Feller on the compact space of possibly
defective ranked partitions. Pairs outside the finite square stay put.
Only the values on ranked partitions determine the limiting step. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def partialStep (F : RankTest) (m : ℕ) (x : ℕ → ℝ) :=
  F x + rankPairMean m x (fun i j => limitMove F x i j - F x)

def stepValue (F : RankTest) (x : ℕ → ℝ) :=
  limUnder atTop (fun m => partialStep F m x)

theorem continuous_partialStep (F : RankTest) (m : ℕ) : Continuous (partialStep F m) :=
  F.continuous.add (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul ((continuous_limitMove F i j).sub F.continuous)))

theorem partialStep_cauchy (F : RankTest) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ a ≥ m, ∀ b ≥ m, ∀ x, subPartition x →
      dist (partialStep F a x) (partialStep F b x) ≤ ε := by
  obtain ⟨m,hm⟩ := limitMove_tail F he
  refine ⟨m,?_⟩
  intro a ha b hb x hx
  rw [Real.dist_eq,partialStep,partialStep,add_sub_add_left_eq_sub]
  exact rankPairMean_tail hx he.le a b ha hb (hm x hx)

theorem tendsto_partialStep (F : RankTest) {x : ℕ → ℝ} (h : subPartition x) :
    Tendsto (fun m => partialStep F m x) atTop (𝓝 (stepValue F x)) := by
  have hc : CauchySeq (fun m => partialStep F m x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨m,hm⟩ := partialStep_cauchy F (half_pos he)
    exact ⟨m,fun a ha b hb => (hm a ha b hb x h).trans_lt (half_lt_self he)⟩
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  rwa [stepValue,hv.limUnder_eq]

theorem uniform_partialStep (F : RankTest) :
    TendstoUniformlyOn (partialStep F) (stepValue F) atTop {x | subPartition x} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  obtain ⟨m,hm⟩ := partialStep_cauchy F (half_pos he)
  filter_upwards [eventually_ge_atTop m] with b hb
  intro x hx
  apply lt_of_le_of_lt _ (half_lt_self he)
  exact le_of_tendsto ((tendsto_partialStep F hx).dist tendsto_const_nhds)
    ((eventually_ge_atTop m).mono fun a ha => hm a ha b hb x hx)

theorem closed_subPartition : IsClosed {x | subPartition x} := by
  have he : {x | subPartition x} =
      ⋂ k : ℕ, {x : ℕ → ℝ | 0 ≤ x k ∧ x (k+1) ≤ x k ∧ headSum k x ≤ 1} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    constructor
    · exact fun h k => ⟨h.1 k,h.2.1 (Nat.le_succ k),h.2.2 k⟩
    exact fun h => ⟨fun k => (h k).1,antitone_nat_of_succ_le fun k =>
      (h k).2.1,fun k => (h k).2.2⟩
  rw [he]
  exact isClosed_iInter fun k =>
    (isClosed_le continuous_const (continuous_apply k)).inter
      ((isClosed_le (continuous_apply (k+1)) (continuous_apply k)).inter
        (isClosed_le (continuous_headSum k) continuous_const))

theorem step_extension (F : RankTest) :
    ∃ G : RankTest, ∀ x, subPartition x → G x = stepValue F x := by
  have hc := (uniform_partialStep F).continuousOn
    (Eventually.of_forall fun m => (continuous_partialStep F m).continuousOn).frequently
  obtain ⟨g,hg⟩ := ContinuousMap.exists_extension closed_subPartition.isClosedEmbedding_subtypeVal
    ⟨_,continuousOn_iff_continuous_domRestrict.mp hc⟩
  obtain ⟨G,hG⟩ := cube_extension g.continuous
  refine ⟨G,fun x hx => (hG x (subPartition_cube hx)).trans ?_⟩
  exact DFunLike.congr_fun hg ⟨x,hx⟩

/-- A bounded continuous representative. Off the closed set of ranked
partitions its values are immaterial. -/
def splitMerge (F : RankTest) : RankTest := (step_extension F).choose

theorem splitMerge_eq (F : RankTest) {x : ℕ → ℝ} (hx : subPartition x) :
    splitMerge F x = stepValue F x :=
  (step_extension F).choose_spec x hx

end
end FerayNonpower
