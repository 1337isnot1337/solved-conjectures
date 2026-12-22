import Conjectures.JointWordArrays

/-! The projection of a subsequential marked limit onto masses is
the product of ranked stick laws. Hence no circuit loses mass. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J : Type} [Fintype J] {m : ℕ} [NeZero m]

theorem finite_projection {V X Y : Type*} [Fintype V] [Nonempty V] [MeasurableSpace X]
    [MeasurableSpace Y] (p : V → X) {f : X → Y} (hf : Measurable f) :
    (finiteLaw p).map f = finiteLaw (f ∘ p) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  ext A ha
  rw [Measure.map_apply hf ha]
  exact le_antisymm (finite_set_mono ha (hf ha) (fun _ h => h))
    (finite_set_mono (hf ha) ha (fun _ h => h))

def StickProjection (μ : ProbabilityMeasure (Arrays J m)) :=
  μ.map Prod.fst = (independentSticks J).map unitFamily

omit [NeZero m] in
theorem StickProjection.complete {μ : ProbabilityMeasure (Arrays J m)}
    (h : StickProjection μ) : ∀ᵐ z ∂(μ : Measure (Arrays J m)), CompleteArray z := by
  let A := fun z : J → CompactRanks => ∀ j, (∑' i, (z j).val i) = (1 : ℝ)
  have hm : MeasurableSet {z | A z} := by
    simp only [A,Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => measurableSet_eq_fun ?_ measurable_const
    apply Measurable.tsum
    exact fun i => (measurable_pi_apply i).comp (continuous_coord j).measurable
  have ha : ∀ᵐ z ∂((μ.map Prod.fst : ProbabilityMeasure (J → CompactRanks)) :
      Measure (J → CompactRanks)), A z := by
    rw [show μ.map Prod.fst = _ from h,ProbabilityMeasure.toMeasure_map,
      ae_map_iff inducing_unitFamily.continuous.measurable.aemeasurable hm]
    exact Eventually.of_forall fun z j => (z j).property.2.2.tsum_eq
  rw [ProbabilityMeasure.toMeasure_map,ae_map_iff measurable_fst.aemeasurable hm] at ha
  filter_upwards [ha] with z hz j
  have hgood := (z.1 j).property
  refine ⟨hgood.1,?_⟩
  have hs := (subPartition_sum hgood).1.hasSum
  rw [hz j] at hs
  exact hs


end
end FerayNonpower.Joint
