import Conjectures.NonpowerWordDensityLoss

/-! Apply the energy identity successively around a period. The energy
cannot decrease strictly even at the first step, since the last density
is the initial one. Thus the first phase density transports exactly. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical ENNReal
noncomputable section

variable {μ : Measure RankSpace} [IsProbabilityMeasure μ] {r : ℕ}

theorem phase_joint_snd (hm : ∀ᵐ x ∂μ, massPartition x) (hp : InvariantPower μ r)
    (hr : 0 < r) : (jointLaw (phaseLaw r μ)).map Prod.snd = phaseLaw r μ := by
  have := phaseLaw_probability hm hr
  rw [jointLaw_snd]
  exact (phaseLaw_invariant hm hp).return_law (phaseLaw_unit hm r)

theorem phase_joint_tilt (hm : ∀ᵐ x ∂μ, massPartition x) (hp : InvariantPower μ r)
    (hr : 0 < r) (j : ℕ) :
    ((jointLaw (phaseLaw r μ)).withDensity (fun z => phaseDensity μ r j z.1)).map Prod.snd =
      (phaseLaw r μ).withDensity (phaseDensity μ r (j+1)) := by
  rw [jointLaw_tilt (measurable_phaseDensity μ r j),phase_density_law hm hp hr,
    jointLaw_snd,phase_density_law hm hp hr,Function.iterate_succ_apply']

def phaseEnergy (μ : Measure RankSpace) (r j : ℕ) :=
  densityEnergy (phaseLaw r μ) (phaseDensity μ r j)

theorem phase_loss (hm : ∀ᵐ x ∂μ, massPartition x) (hp : InvariantPower μ r)
    (hr : 0 < r) (j : ℕ) :
    phaseEnergy μ r (j+1) ≤ phaseEnergy μ r j ∧
    (phaseEnergy μ r j ≤ phaseEnergy μ r (j+1) →
      ∀ᵐ z ∂jointLaw (phaseLaw r μ), phaseDensity μ r j z.1 = phaseDensity μ r (j+1) z.2) := by
  have := phaseLaw_probability hm hr
  have := jointLaw_probability (phaseLaw_unit hm r)
  exact density_loss (jointLaw_fst (phaseLaw_unit hm r)) (phase_joint_snd hm hp hr)
    (measurable_phaseDensity μ r j) (measurable_phaseDensity μ r (j+1))
    (phaseDensity_bound μ r j) (phaseDensity_bound μ r (j+1)) (phase_joint_tilt hm hp hr j)

theorem phase_transport (hm : ∀ᵐ x ∂μ, massPartition x) (hp : InvariantPower μ r)
    (hr : 0 < r) :
    ∀ᵐ z ∂jointLaw (phaseLaw r μ), phaseDensity μ r 0 z.1 = phaseDensity μ r 1 z.2 := by
  have ha : Antitone (phaseEnergy μ r) :=
    antitone_nat_of_succ_le fun j => (phase_loss hm hp hr j).1
  have he : phaseEnergy μ r r = phaseEnergy μ r 0 := by
    rw [phaseEnergy,phaseEnergy,phase_density_return hm hp]
  exact (phase_loss hm hp hr 0).2 (he.symm.le.trans (ha hr))

end
end FerayNonpower
