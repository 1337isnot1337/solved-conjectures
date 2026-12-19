import Conjectures.NonpowerWordConclusions

/-! Recover weak convergence on the unit-mass subspace from the ambient
product-space conclusion. Both laws are supported there, so closed sets
of the subspace can be tested by ambient closed sets. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

abbrev UnitRanks := {x : RankSpace // massPartition x}

theorem permutation_mass {N : ℕ} (W : Perm (Fin (N+1))) :
    massPartition (rankedCycles N W) := by
  have he := mean_by_ranks W (fun _ => 1)
  simp only [mean_const,mul_one] at he
  refine ⟨(ranked_subPartition W).1,(ranked_subPartition W).2.1,?_⟩
  rw [he]
  exact hasSum_sum_of_ne_finset_zero fun _ hi => ranked_zero W (not_lt.mp (mt mem_range.mpr hi))

def toUnitRanks (x : RankSpace) : UnitRanks :=
  if h : x ∈ {y | massPartition y} then ⟨x,h⟩ else
    ⟨rankedCycles 0 1,permutation_mass _⟩

theorem measurable_toUnitRanks : Measurable toUnitRanks :=
  Measurable.dite (f := fun x => x)
    (g := fun _ => (⟨rankedCycles 0 1,permutation_mass _⟩ : UnitRanks))
    measurable_id measurable_const measurable_massPartition

def stickUnitLaw := stickProbability.map toUnitRanks

theorem stickUnit_map :
    stickUnitLaw.map (Subtype.val : UnitRanks → RankSpace) = stickProbability := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [stickUnitLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_subtype_coe measurable_toUnitRanks]
  refine Eq.trans (Measure.map_congr (g := id) ?_) Measure.map_id
  filter_upwards [reference_mass] with x hx
  simp [toUnitRanks,hx]

variable {n : ℕ} [NeZero n] {w : Fin n → Bool}

def wordUnitLaw (w : Fin n → Bool) (N : ℕ) : ProbabilityMeasure UnitRanks :=
  finiteLaw (fun g : Bool → Perm (Fin (N+1)) =>
    (⟨rankedCycles N (prefixPerm w g n),permutation_mass _⟩ : UnitRanks))

theorem unit_rank_convergence (hw : NonPower w) :
    Tendsto (wordUnitLaw w) atTop (𝓝 stickUnitLaw) := by
  have ha : Tendsto (fun N => (wordUnitLaw w N).map (Subtype.val : UnitRanks → RankSpace))
      atTop (𝓝 (stickUnitLaw.map (Subtype.val : UnitRanks → RankSpace))) := by
    rw [stickUnit_map,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro F
    rw [reference_law F]
    refine (nonpower_ranked_limit hw F).congr fun N => ?_
    rw [ProbabilityMeasure.toMeasure_map,integral_map measurable_subtype_coe.aemeasurable
      F.continuous.aestronglyMeasurable,wordUnitLaw,finiteLaw_mean]
    rfl
  apply tendsto_of_forall_isClosed_limsup_le'
  intro C hC
  obtain ⟨D,hD,rfl⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hC
  have he := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ha hD
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_subtype_coe
    hD.measurableSet] at he
  exact he


end
end FerayNonpower
