import Conjectures.NonpowerWordPhaseLaw

/-! Every phase has a density bounded by the period relative to the
stationary average. Use a pointwise clipped version for later integration.
This part does not assume identification of the average. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical ENNReal
noncomputable section

variable {μ : Measure RankSpace} [IsProbabilityMeasure μ] {r : ℕ}

theorem phase_dominated (hm : ∀ᵐ x ∂μ, massPartition x) (hp : InvariantPower μ r)
    (hr : 0 < r) (j : ℕ) : nextLaw^[j] μ ≤ (r : ℝ≥0∞) • phaseLaw r μ := by
  have h : Function.IsPeriodicPt nextLaw r μ := hp.return_law hm
  rw [← h.iterate_mod_apply j,phaseLaw,smul_smul,
    ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _),one_smul]
  exact Measure.le_sum (fun k : Fin r => nextLaw^[k.val] μ) ⟨j % r,Nat.mod_lt _ hr⟩

theorem phase_ac (hm : ∀ᵐ x ∂μ, massPartition x) (hp : InvariantPower μ r)
    (hr : 0 < r) (j : ℕ) : nextLaw^[j] μ ≪ phaseLaw r μ :=
  (Measure.absolutelyContinuous_of_le (phase_dominated hm hp hr j)).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left _)

theorem phase_density_le (hm : ∀ᵐ x ∂μ, massPartition x) (hp : InvariantPower μ r)
    (hr : 0 < r) (j : ℕ) :
    (nextLaw^[j] μ).rnDeriv (phaseLaw r μ) ≤ᵐ[phaseLaw r μ] fun _ => (r : ℝ≥0∞) := by
  have := phaseLaw_probability hm hr
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
  intro s _ _
  rw [setLIntegral_const]
  exact (Measure.setLIntegral_rnDeriv_le s).trans (phase_dominated hm hp hr j s)

def phaseDensity (μ : Measure RankSpace) (r j : ℕ) (x : RankSpace) : ℝ≥0∞ :=
  min r ((nextLaw^[j] μ).rnDeriv (phaseLaw r μ) x)

theorem measurable_phaseDensity (μ : Measure RankSpace) (r j : ℕ) :
    Measurable (phaseDensity μ r j) :=
  measurable_const.min (Measure.measurable_rnDeriv _ _)

theorem phaseDensity_bound (μ : Measure RankSpace) (r j : ℕ) (x : RankSpace) :
    phaseDensity μ r j x ≤ r := min_le_left _ _

theorem phase_density_law (hm : ∀ᵐ x ∂μ, massPartition x) (hp : InvariantPower μ r)
    (hr : 0 < r) (j : ℕ) :
    (phaseLaw r μ).withDensity (phaseDensity μ r j) = nextLaw^[j] μ := by
  have := iterLaw_probability hm j
  have := phaseLaw_probability hm hr
  refine Eq.trans (withDensity_congr_ae ?_) (Measure.withDensity_rnDeriv_eq _ _
    (phase_ac hm hp hr j))
  filter_upwards [phase_density_le hm hp hr j] with x hx
  exact min_eq_right hx

theorem phase_density_return (hm : ∀ᵐ x ∂μ, massPartition x) (hp : InvariantPower μ r) :
    phaseDensity μ r r = phaseDensity μ r 0 := by
  unfold phaseDensity
  rw [hp.return_law hm,Function.iterate_zero_apply]

end
end FerayNonpower
