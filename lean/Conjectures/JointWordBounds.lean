import Conjectures.JointWordFactor

/-! Control on the unit face and factorization for signed tests. The
choice of continuous extension of the transition off the face is immaterial. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → RankSpace} {w : Ω → ℝ} {M : ℝ}

theorem step_bound (F : RankTest) (k : ℕ) {x : RankSpace} (hx : massPartition x) :
    |(splitMerge^[k] F) x| ≤ ‖F‖ := by
  have hm : ∀ᵐ z ∂Measure.dirac x, massPartition z := by simpa
  have := iterLaw_probability hm k
  have he := iterLaw_integral hm k F
  rw [integral_dirac] at he
  rw [← he]
  refine abs_integral_le_integral_abs.trans ?_
  have hu := integral_mono (F.integrable (nextLaw^[k] (Measure.dirac x))).abs
    (integrable_const ‖F‖) (show (fun z => |F z|) ≤ fun _ => ‖F‖ from
    fun z => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm z)
  simpa only [integral_const,probReal_univ,one_smul] using hu

theorem stick_invariant (m : ℕ) (F : RankTest) :
    stickMean (splitMerge^[m] F) = stickMean F := by
  have he := iterLaw_integral reference_mass m F
  rw [Function.iterate_fixed reference_stationary] at he
  exact he.symm

theorem corr_shift (hY : Measurable Y) (hy : μ.map Y = (stickProbability : Measure RankSpace))
    (hi : Integrable w μ) (C : ℝ) (F : RankTest) :
    corr μ Y (fun z => C + w z) F = C * stickMean F + corr μ Y w F := by
  have hf : Integrable (fun z => F (Y z)) μ :=
    (F.integrable (μ.map Y)).comp_measurable hY
  have hu : Integrable (fun z => w z * F (Y z)) μ :=
    hi.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall fun z => F.norm_coe_le_norm (Y z))
  unfold corr stickMean
  simp only [add_mul]
  rw [integral_add (hf.const_mul C) hu,integral_const_mul,← hy,
    integral_map hY.aemeasurable F.continuous.aestronglyMeasurable]

theorem Advances.signed (hY : Measurable Y) (hy : μ.map Y = (stickProbability : Measure RankSpace))
    (ha : Advances μ Y w M) (hw : Measurable w) (hb : ∀ᵐ z ∂μ, |w z| ≤ M) (F : RankTest) :
    corr μ Y w F = (∫ z, w z ∂μ) * stickMean F := by
  have hi : Integrable w μ := Integrable.of_bound hw.aestronglyMeasurable M
    (by simpa only [Real.norm_eq_abs] using hb)
  have hM : ∀ᵐ z ∂μ, massPartition (Y z) := by
    rw [← ae_map_iff hY.aemeasurable measurable_massPartition,hy]
    exact reference_mass
  have hp : 0 ≤ᵐ[μ] (fun z => M + w z) :=
    hb.mono fun _ h => neg_le_iff_add_nonneg'.mp (abs_le.mp h).1
  have hs (G : RankTest) : corr μ Y (fun z => M + w z) (splitMerge^[2] G) =
      corr μ Y (fun z => M + w z) G := by
    rw [corr_shift hY hy hi,corr_shift hY hy hi,stick_invariant,ha.two_step hY hy]
  have hh := factor_of_invariant_tilt (w := fun z => M + w z) hY hM (measurable_const.add hw)
    ((integrable_const M).add hi) hp hs F
  rw [corr_shift hY hy hi,integral_add (integrable_const M) hi,integral_const,probReal_univ,
    one_smul,add_mul] at hh
  exact add_left_cancel hh


end
end FerayNonpower.Joint
