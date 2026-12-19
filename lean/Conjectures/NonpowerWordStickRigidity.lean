import Conjectures.NonpowerWordSortedJoin

/-! Transport the simultaneous merger identity to the independent
uniform fractions. The merged sequence agrees with the original in
an increasing initial segment. Uniform absolute continuity transfers
even arbitrary bounded measurable densities in the remaining coordinates. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical ENNReal
noncomputable section

def sortedFractions (u : RankSpace) := rankedSticks (toCube u)

theorem cube_membership (u : RankSpace) : toCube u ∈ rankCube := fun _ =>
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem sortedFractions_eq {u : RankSpace} (hu : u ∈ rankCube) :
    sortedFractions u = rankedSticks u := by
  have he : toCube u = u := by
    funext i
    rw [toCube,max_eq_right (hu i).1,min_eq_right (hu i).2]
  rw [sortedFractions,he]

theorem measurable_sortedFractions : Measurable sortedFractions := by
  have hc : Continuous toCube := continuous_pi fun i =>
    continuous_const.min (continuous_const.max (continuous_apply i))
  apply Measurable.of_eval
  intro i
  refine measurable_of_tendsto_metrizable
    (f := fun n u => rankAt (gridWeights n (toCube u)) i)
    (fun n => (measurable_grid_test n (fun x => x i)).comp hc.measurable) ?_
  exact tendsto_pi_nhds.mpr fun u =>
    tendsto_pi_nhds.mp (tendsto_grid_ranks (cube_membership u)) i

theorem stickLaw_map {ρ : Measure RankSpace} [IsFiniteMeasure ρ] (hρ : UniformStickLaw ρ) :
    ρ = fractionLaw.map sortedFractions := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [hρ F,integral_map measurable_sortedFractions.aemeasurable
    F.continuous.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [unitUniform_support] with u hu
  rw [sortedFractions_eq hu]

theorem stick_merge_transfer {a b : RankSpace → ℝ≥0∞} (hb : Measurable b)
    (h : ∀ᵐ x ∂fractionLaw.map sortedFractions,
      ∀ i j, i ≠ j → 0 < x i → 0 < x j → a x = b (rankMerge i j x)) :
    (a ∘ sortedFractions) =ᵐ[fractionLaw] (b ∘ sortedFractions) := by
  apply joinAt_transfer (hb.comp measurable_sortedFractions)
  filter_upwards [open_fraction_support,ae_of_ae_map measurable_sortedFractions.aemeasurable h]
    with u hu hh
  intro k
  obtain ⟨i,j,hij,hi,hj,he⟩ := ranked_joinAt hu k
  have hc : u ∈ rankCube := fun i => Set.Ioo_subset_Icc_self (hu i)
  rw [sortedFractions_eq hc] at hh
  rw [Function.comp_apply,Function.comp_apply,sortedFractions_eq hc,
    sortedFractions_eq (joinAt_cube hc k),he]
  exact hh i j hij hi hj

theorem uniform_stick_rigidity : StickRigidity := by
  intro ρ _ hρ a b _ ha hb _ _ h
  have hmap := stickLaw_map hρ
  rw [hmap] at h ⊢
  exact (ae_map_iff measurable_sortedFractions.aemeasurable
    (measurableSet_eq_fun ha hb)).mpr (stick_merge_transfer hb h)

/-- Under one-step uniqueness alone, all positive powers have the same
unique stationary probability on the unit-mass face. -/
theorem uniform_power_unique (hu : UniquePowerLaw 1) {r : ℕ} (hr : 0 < r) :
    UniquePowerLaw r :=
  power_unique_of_rigidity hu uniform_stick_rigidity hr

theorem both_limits_of_uniqueness {n : ℕ} [NeZero n] {w : Fin n → Bool}
    (hw : NonPower w) (hu : UniquePowerLaw 1) :
    RankedLimit w ∧ ∀ t : ℝ, Tendsto (wordMark w (atMost t)) atTop (𝓝 (min 1 (max 0 t))) :=
  both_limits_of_rigidity hw hu uniform_stick_rigidity

end
end FerayNonpower
