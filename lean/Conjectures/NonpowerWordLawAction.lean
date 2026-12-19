import Conjectures.NonpowerWordPairIntegrals

/-! The measure transition realizes the Feller operator. Use increasing
squares of ordered pairs on both sides, so the two limits involve the
same truncation. The missed mass tends to zero on the unit face. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def squareTest (F : RankTest) (m : ℕ) (x : RankSpace) :=
  rankPairMean m x (limitMove F x)

theorem squareTest_eq (F : RankTest) (m : ℕ) (x : RankSpace) :
    squareTest F m x = ∑ p ∈ range m ×ˢ range m, pairTest F p x := by
  rw [squareTest,rankPairMean,sum_product]
  simp only [pairTest,mul_sum,mul_assoc]

theorem squareTest_bound (F : RankTest) (m : ℕ) {x : RankSpace} (hx : massPartition x) :
    |squareTest F m x| ≤ ‖F‖ :=
  weighted_abs hx.sub (norm_nonneg _) fun i _ =>
    weighted_abs hx.sub (norm_nonneg _) fun j _ => limitMove_bound F x i j

theorem tendsto_squareTest (F : RankTest) {x : RankSpace} (hx : massPartition x) :
    Tendsto (fun m => squareTest F m x) atTop (𝓝 (splitMerge F x)) := by
  have ht : Tendsto (fun m => headSum m x) atTop (𝓝 1) := hx.2.2.tendsto_sum_nat
  have hs := (tendsto_partialStep F hx.sub).sub
    ((tendsto_const_nhds (x := F x)).sub (ht.mul (ht.mul (tendsto_const_nhds (x := F x)))))
  rw [one_mul,one_mul,sub_self,sub_zero,← splitMerge_eq F hx.sub] at hs
  refine hs.congr fun m => ?_
  dsimp only [partialStep,headSum,squareTest]
  rw [rankPairMean_sub _ _ (limitMove F x) (fun _ _ => F x)]
  have he : rankPairMean m x (fun _ _ => F x) = (∑ i ∈ range m, x i) *
      ((∑ i ∈ range m, x i) * F x) := by simp only [rankPairMean,← sum_mul]
  rw [he]
  ring

variable {μ : Measure RankSpace} [IsProbabilityMeasure μ]

theorem tendsto_square_integrals (hm : ∀ᵐ x ∂μ, massPartition x) (F : RankTest) :
    Tendsto (fun m => ∫ x, squareTest F m x ∂μ) atTop (𝓝 (∫ x, splitMerge F x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
  · intro m
    rw [show squareTest F m = _ from funext (squareTest_eq F m)]
    exact (integrable_finsetSum _ fun p _ => integrable_pairTest hm F p).aestronglyMeasurable
  · exact integrable_const _
  · intro m
    filter_upwards [hm] with x hx
    rw [Real.norm_eq_abs]
    exact squareTest_bound F m hx
  exact hm.mono fun _ hx => tendsto_squareTest F hx

theorem nextLaw_integral (hm : ∀ᵐ x ∂μ, massPartition x) (F : RankTest) :
    (∫ y, F y ∂nextLaw μ) = ∫ x, splitMerge F x ∂μ := by
  have : IsProbabilityMeasure (nextLaw μ) := nextLaw_probability hm
  have hi := hasSum_integral_measure (μ := pairLaw μ) (F.integrable (nextLaw μ))
  have hr := tendsto_finset_range.prodMk tendsto_finset_range
  rw [prod_atTop_atTop_eq] at hr
  have ht := (show Tendsto _ atTop _ from hi).comp (tendsto_finsetProd_atTop.comp hr)
  apply tendsto_nhds_unique _ (tendsto_square_integrals hm F)
  refine ht.congr fun m => ?_
  simp only [Function.comp_apply,squareTest_eq,integral_finsetSum _
    (fun p _ => integrable_pairTest hm F p),pairLaw_integral hm]

end
end FerayNonpower
