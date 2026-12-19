import Conjectures.NonpowerWordPhaseTransport

/-! A joint almost-sure equality holds at every merger of positive
parts of almost every input. Reduce the identification to one-step
uniqueness and a property of the ranked uniform stick distribution. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical ENNReal
noncomputable section

variable {ρ : Measure RankSpace}

theorem all_mergers {P : RankPair → Prop} (h : ∀ᵐ z ∂jointLaw ρ, P z) :
    ∀ᵐ x ∂ρ, ∀ i j, i ≠ j → 0 < x i → 0 < x j → P (x,rankMerge i j x) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  have hp := (Measure.ae_sum_iff.mp h) (i,j)
  have he := ae_of_ae_map (measurable_endpoints (i,j)).aemeasurable hp
  have ht := (ae_withDensity_iff (measurable_pairWeight (i,j))).mp he
  filter_upwards [Measure.ae_ae_of_ae_prod ht] with x hx
  intro hij hi hj
  obtain ⟨u,hu⟩ := hx.exists
  have hg := hu (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hi hj))
  simpa only [endpoints,movePoint,ite_eq_right hij] using hg

def MergeRigidity (ρ : Measure RankSpace) : Prop :=
  ∀ (a b : RankSpace → ℝ≥0∞) (r : ℕ), Measurable a → Measurable b →
    (∀ x, a x ≤ r) → (∀ x, b x ≤ r) →
    (∀ᵐ x ∂ρ, ∀ i j, i ≠ j → 0 < x i → 0 < x j → a x = b (rankMerge i j x)) →
    a =ᵐ[ρ] b

variable {μ : Measure RankSpace} [IsProbabilityMeasure μ] {r : ℕ}

theorem phase_mergers (hm : ∀ᵐ x ∂μ, massPartition x) (hp : InvariantPower μ r)
    (hr : 0 < r) :
    ∀ᵐ x ∂phaseLaw r μ, ∀ i j, i ≠ j → 0 < x i → 0 < x j →
      phaseDensity μ r 0 x = phaseDensity μ r 1 (rankMerge i j x) :=
  all_mergers (P := fun z => phaseDensity μ r 0 z.1 = phaseDensity μ r 1 z.2)
    (phase_transport hm hp hr)

theorem one_step_of_rigidity (hm : ∀ᵐ x ∂μ, massPartition x) (hp : InvariantPower μ r)
    (hr : 0 < r) (hg : MergeRigidity (phaseLaw r μ)) : InvariantPower μ 1 := by
  have he := hg _ _ r (measurable_phaseDensity μ r 0) (measurable_phaseDensity μ r 1)
    (phaseDensity_bound μ r 0) (phaseDensity_bound μ r 1) (phase_mergers hm hp hr)
  have ht := withDensity_congr_ae he
  rw [phase_density_law hm hp hr,phase_density_law hm hp hr,Function.iterate_zero_apply] at ht
  intro F
  exact (iterLaw_integral hm 1 F).symm.trans (congrArg (fun ν => ∫ x, F x ∂ν) ht.symm)

def StickRigidity : Prop :=
  ∀ ρ : ProbabilityMeasure RankSpace, (∀ᵐ x ∂(ρ : Measure RankSpace), massPartition x) →
    UniformStickLaw ρ → MergeRigidity ρ

theorem power_unique_of_rigidity (hu : UniquePowerLaw 1) (hg : StickRigidity) (hr : 0 < r) :
    UniquePowerLaw r := by
  intro ν hm hp
  let ρ : ProbabilityMeasure RankSpace := ⟨phaseLaw r ν,phaseLaw_probability hm hr⟩
  have hs := phaseLaw_unit hm r
  have hx := hu ρ hs (phaseLaw_invariant hm hp)
  exact hu ν hm (one_step_of_rigidity hm hp hr (hg ρ hs hx))

variable {n : ℕ} [NeZero n] {w : Fin n → Bool}

theorem both_limits_of_rigidity (hw : NonPower w) (hu : UniquePowerLaw 1)
    (hg : StickRigidity) :
    RankedLimit w ∧ ∀ t : ℝ, Tendsto (wordMark w (atMost t)) atTop (𝓝 (min 1 (max 0 t))) :=
  both_limits_of_unique hw (power_unique_of_rigidity hu hg (letterPeriod_pos w))

theorem coprime_limits_of_uniqueness (hw : NonPower w) (hu : UniquePowerLaw 1)
    (hc : Nat.Coprime (occurrences w false n) (occurrences w true n)) :
    RankedLimit w ∧ ∀ t : ℝ, Tendsto (wordMark w (atMost t)) atTop (𝓝 (min 1 (max 0 t))) := by
  apply both_limits_of_unique hw
  rwa [letterPeriod,hc.gcd_eq_one]

end
end FerayNonpower
