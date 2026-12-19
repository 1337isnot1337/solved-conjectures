import Conjectures.JointWordTilt

/-! A single marginal can be separated from a product of other tests
when stationarity permits arbitrarily many steps on that marginal and
the transformed tests on the other coordinates stay uniformly bounded. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → RankSpace} {w : Ω → ℝ} {M : ℝ}

theorem corr_bound (hY : Measurable Y) (hy : μ.map Y = (stickProbability : Measure RankSpace))
    (hw : Measurable w) (hb : ∀ᵐ z ∂μ, |w z| ≤ M) (F G : RankTest) :
    |corr μ Y w F - corr μ Y w G| ≤ M *
      ∫ x, |F x - G x| ∂(stickProbability : Measure RankSpace) := by
  have hu : Integrable w μ := Integrable.of_bound hw.aestronglyMeasurable M
    (by simpa only [Real.norm_eq_abs] using hb)
  have hh (T : RankTest) : Integrable (fun z => w z * T (Y z)) μ :=
    hu.mul_bdd (T.continuous.measurable.comp hY).aestronglyMeasurable
      (Eventually.of_forall fun z => T.norm_coe_le_norm (Y z))
  have hd : Integrable (fun z => F (Y z) - G (Y z)) μ :=
    ((F-G).integrable (μ.map Y)).comp_measurable hY
  have hfg : Continuous (fun x => |F x - G x|) := (F.continuous.sub G.continuous).abs
  rw [corr,corr,← integral_sub (hh F) (hh G),← hy,
    integral_map hY.aemeasurable hfg.aestronglyMeasurable,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    ((hh F).sub (hh G)).abs (hd.abs.const_mul M) ?_)
  filter_upwards [hb] with z hz
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)

/-- The same other test must work for all tests on the distinguished marginal.
It may depend on the chosen time and on the other coordinates. -/
def Advances (μ : Measure Ω) (Y : Ω → RankSpace) (w : Ω → ℝ) (M : ℝ) : Prop :=
  ∀ k : ℕ, ∃ m ≥ k, ∃ v : Ω → ℝ, Measurable v ∧ (∀ᵐ z ∂μ, |v z| ≤ M) ∧
    ∀ F : RankTest, corr μ Y w F = corr μ Y v (splitMerge^[m] F)

theorem Advances.two_step (hY : Measurable Y) (hy : μ.map Y = (stickProbability : Measure RankSpace))
    (ha : Advances μ Y w M) (F : RankTest) :
    corr μ Y w (splitMerge^[2] F) = corr μ Y w F := by
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)
  have lim := (gap_l1_limit F).const_mul M
  rw [mul_zero] at lim
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds hε))
  obtain ⟨m,hm,v,hv,hb,hs⟩ := ha k
  rw [hs,hs F,← Function.iterate_add_apply,zero_add]
  exact (corr_bound hY hy hv hb _ _).trans (hk m hm).le

theorem Advances.factor (hY : Measurable Y) (hy : μ.map Y = (stickProbability : Measure RankSpace))
    (ha : Advances μ Y w M) (hw : Measurable w) (hi : Integrable w μ)
    (hp : 0 ≤ᵐ[μ] w) (F : RankTest) :
    corr μ Y w F = (∫ z, w z ∂μ) * stickMean F := by
  have hm : ∀ᵐ z ∂μ, massPartition (Y z) := by
    rw [← ae_map_iff hY.aemeasurable measurable_massPartition,hy]
    exact reference_mass
  exact factor_of_invariant_tilt hY hm hw hi hp (ha.two_step hY hy) F


end
end FerayNonpower.Joint
