import Conjectures.NonpowerWordStickRigidity

/-! The uniform stick distribution is an actual stationary probability
on the unit face. Reuse the grid limit for a uniform permutation by
evaluating the one-letter word. No uniqueness result is needed here. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def stickProbability : ProbabilityMeasure RankSpace :=
  ⟨fractionLaw.map sortedFractions,⟨by
    rw [Measure.map_apply measurable_sortedFractions MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩⟩

theorem reference_law : UniformStickLaw stickProbability := by
  intro F
  change (∫ x, F x ∂fractionLaw.map sortedFractions) = _
  rw [integral_map measurable_sortedFractions.aemeasurable F.continuous.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [unitUniform_support] with u hu
  rw [sortedFractions_eq hu]

def singleLetter : Fin 1 → Bool := fun _ => false

theorem single_nonpower : NonPower singleLetter := by
  rintro ⟨d,hd,hl,_⟩
  omega

theorem single_ranks (F : RankTest) (N : ℕ) :
    wordRanks singleLetter F N = gridRankedTest F N := by
  rw [← uniform_ranks_grid, wordRanks,refresh_mean false]
  simp only [singleLetter,prefixPerm,mul_one,Function.update_self,mean_const]
  rfl

theorem single_convergence : RankLaw singleLetter id stickProbability := by
  intro F
  rw [reference_law F]
  exact (tendsto_gridRankedTest F).congr fun N => (single_ranks F N).symm

theorem reference_mass :
    ∀ᵐ x ∂(stickProbability : Measure RankSpace), massPartition x :=
  rankLaw_no_dust single_nonpower tendsto_id single_convergence

theorem reference_stationary :
    nextLaw stickProbability = (stickProbability : Measure RankSpace) := by
  have hp := rankLaw_power single_nonpower tendsto_id single_convergence false
  have he : occurrences singleLetter false 1 = 1 := by simp [occurrences,singleLetter]
  rw [he] at hp
  exact hp.return_law reference_mass

/-- Only the at-most-one assertion remains. Both the reference law and
the transition are specified as measures, without continuity extensions. -/
def StationaryUnique : Prop :=
  ∀ μ ν : ProbabilityMeasure RankSpace,
    (∀ᵐ x ∂(μ : Measure RankSpace), massPartition x) →
    (∀ᵐ x ∂(ν : Measure RankSpace), massPartition x) →
    nextLaw μ = (μ : Measure RankSpace) → nextLaw ν = (ν : Measure RankSpace) →
    (μ : Measure RankSpace) = (ν : Measure RankSpace)

theorem uniqueness_of_stationary (hu : StationaryUnique) : UniquePowerLaw 1 := by
  intro μ hm hp
  rw [hu μ stickProbability hm reference_mass (hp.return_law hm) reference_stationary]
  exact reference_law

theorem stationary_of_uniqueness (hu : UniquePowerLaw 1) : StationaryUnique := by
  have h (μ : ProbabilityMeasure RankSpace)
      (hm : ∀ᵐ x ∂(μ : Measure RankSpace), massPartition x)
      (hp : nextLaw μ = (μ : Measure RankSpace)) : UniformStickLaw μ := by
    apply hu μ hm
    intro F
    rw [Function.iterate_one,← nextLaw_integral hm,hp]
  intro μ ν hm hn hp hq
  exact (stickLaw_map (h μ hm hp)).trans (stickLaw_map (h ν hn hq)).symm

theorem cycle_limits_of_stationary_unique {n : ℕ} [NeZero n] {w : Fin n → Bool}
    (hw : NonPower w) (hu : StationaryUnique) :
    RankedLimit w ∧ ∀ t : ℝ, Tendsto (wordMark w (atMost t)) atTop (𝓝 (min 1 (max 0 t))) :=
  both_limits_of_uniqueness hw (uniqueness_of_stationary hu)

end
end FerayNonpower
