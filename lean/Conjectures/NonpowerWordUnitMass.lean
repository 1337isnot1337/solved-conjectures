import Conjectures.NonpowerWordRankLaw

/-! Any ranked weak limit along degrees tending to infinity has total
mass one almost surely. The argument does not use a split–merge
invariance theorem, a uniqueness theorem or the stick law. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n] {w : Fin n → Bool} {φ : ℕ → ℕ}
  {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ]

theorem rankLaw_continuous (hl : RankLaw w φ μ) {F : (ℕ → ℝ) → ℝ} (hc : Continuous F) :
    Tendsto (fun j => wordRanks w F (φ j)) atTop (𝓝 (∫ x, F x ∂μ)) := by
  obtain ⟨G,hG⟩ := cube_extension hc
  have he : (∫ x, G x ∂μ) = ∫ x, F x ∂μ := by
    apply integral_congr_ae
    filter_upwards [rankLaw_support hl] with x hx
    exact hG _ (subPartition_cube hx)
  rw [← he]
  refine (hl G).congr fun j => ?_
  unfold wordRanks
  exact congrArg uniformMean (funext fun g => hG _ (subPartition_cube
    (ranked_subPartition (prefixPerm w g n))))

def rankMass (x : ℕ → ℝ) := ∑' i, x i

theorem rankLaw_integrable (hl : RankLaw w φ μ) {F : (ℕ → ℝ) → ℝ}
    (hf : Measurable F) (h : ∀ x, subPartition x → F x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable F μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable 1 ?_
  filter_upwards [rankLaw_support hl] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (h x hx).1]
  exact (h x hx).2

theorem rankMass_integrable (hl : RankLaw w φ μ) : Integrable rankMass μ :=
  rankLaw_integrable hl (Measurable.tsum (fun i => measurable_pi_apply i)) fun _ h =>
    ⟨tsum_nonneg h.1,(subPartition_sum h).2.1⟩

theorem rankMass_expectation (hw : NonPower w) (hφ : Tendsto φ atTop atTop)
    (hl : RankLaw w φ μ) : 1 ≤ ∫ x, rankMass x ∂μ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m,hm⟩ := ranked_tight hw hε
  have he : 1 - ε ≤ ∫ x, headSum m x ∂μ := by
    refine ge_of_tendsto (rankLaw_continuous hl (continuous_headSum m)) ?_
    filter_upwards [hφ.eventually hm] with j hj
    exact (hj m le_rfl).1
  have hi : Integrable (headSum m) μ :=
    rankLaw_integrable hl (continuous_headSum m).measurable
      fun _ h => ⟨sum_nonneg (fun i _ => h.1 i),h.2.2 _⟩
  rw [← sub_le_iff_le_add]
  refine he.trans (integral_mono_ae hi (rankMass_integrable hl) ?_)
  filter_upwards [rankLaw_support hl] with x hx
  exact (subPartition_sum hx).2.2 m

/-- Full mass of every subsequential law. Only the actual weak convergence
of the original ranked word partitions is used as a subsequence hypothesis. -/
theorem rankLaw_no_dust (hw : NonPower w) (hφ : Tendsto φ atTop atTop)
    (hl : RankLaw w φ μ) : ∀ᵐ x ∂μ, massPartition x := by
  have ht := rankMass_integrable hl
  have hg : Integrable (fun x => 1 - rankMass x) μ := (integrable_const 1).sub ht
  have hp : 0 ≤ᵐ[μ] (fun x => 1 - rankMass x) := by
    filter_upwards [rankLaw_support hl] with x hx
    exact sub_nonneg.mpr (subPartition_sum hx).2.1
  have hz : (∫ x, 1 - rankMass x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hp)
    rw [integral_sub (integrable_const 1) ht,integral_const,probReal_univ,one_smul]
    exact sub_nonpos.mpr (rankMass_expectation hw hφ hl)
  have he := (integral_eq_zero_iff_of_nonneg_ae hp hg).mp hz
  filter_upwards [rankLaw_support hl,he] with x hx h
  have h1 : (∑' i, x i) = 1 := (sub_eq_zero.mp (show 1 - rankMass x = 0 from h)).symm
  exact ⟨hx.1,hx.2.1,h1 ▸ (subPartition_sum hx).1.hasSum⟩

end
end FerayNonpower
