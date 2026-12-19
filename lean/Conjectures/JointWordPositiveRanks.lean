import Conjectures.JointWordPenalty

/-! Every finite rank is positive under the ranked stick law.
The first k+1 unsorted pieces already give a positive witness. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J : Type} [Fintype J] {m : ℕ} [NeZero m]

variable {μ : ProbabilityMeasure (Arrays J m)} {r : J → ℕ}
    {k l : ℕ} {M L C : ℝ} {H : J → Reading (Fin k) m → ℝ}
    {G : SlotTest ℕ (ZMod m)}

theorem ranked_piece_positive {u : RankSpace} (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) (i : ℕ) :
    0 < sortedFractions u i := by
  have he : toCube u = u := by
    funext j
    rw [toCube,max_eq_right (hu j).1.le,min_eq_right (hu j).2.le]
  obtain ⟨a,_,ha⟩ := exists_min_image (range (i+1)) (stickWeights u)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have hq : u ∈ rankCube := he ▸ cube_membership u
  rw [sortedFractions,he]
  exact (pieces_pos hu a).trans_le (le_csSup
    (rankWitness_bound (pieces_summable hq) (pieces_nonneg hq) i)
    ⟨(pieces_pos hu a).le,range (i+1),card_range _,ha⟩)

theorem unit_rank_positive (i : ℕ) :
    ∀ᵐ x ∂(stickUnitLaw : Measure UnitRanks), 0 < x.val i := by
  apply ae_of_ae_map (p := fun x : RankSpace => 0 < x i) measurable_subtype_coe.aemeasurable
  rw [← ProbabilityMeasure.toMeasure_map,stickUnit_map,
    stickLaw_map reference_law,ae_map_iff measurable_sortedFractions.aemeasurable
      (measurableSet_lt measurable_const (measurable_pi_apply i))]
  filter_upwards [open_fraction_support] with u hu
  exact ranked_piece_positive hu i

omit [NeZero m] in
theorem StickProjection.positive (h : StickProjection μ) (j : J) (i : ℕ) :
    ∀ᵐ z ∂(μ : Measure (Arrays J m)), 0 < (arrayAt j z).1 i := by
  let A := fun z : J → CompactRanks => 0 < (z j).val i
  have hm : MeasurableSet {z | A z} :=
    measurableSet_lt measurable_const ((measurable_pi_apply i).comp (continuous_coord j).measurable)
  apply ae_of_ae_map (p := A) measurable_fst.aemeasurable
  rw [← ProbabilityMeasure.toMeasure_map,show μ.map Prod.fst = _ from h,
    ProbabilityMeasure.toMeasure_map,
    ae_map_iff inducing_unitFamily.continuous.measurable.aemeasurable hm]
  have he := measurePreserving_eval (fun _ : J => (stickUnitLaw : Measure UnitRanks)) j
  have hu := unit_rank_positive i
  rw [← he.map_eq] at hu
  exact ae_of_ae_map he.measurable.aemeasurable hu

end
end FerayNonpower.Joint
