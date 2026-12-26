import Definitions.Def_Prove2MeRecurringTies
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.StrictCombination
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact

section SolTiesFile0

open Filter Topology Set

namespace JeffriesDiceTournaments.Ties

/-- Shape of a centered, strictly convex, analytic generating function on the real line. -/
structure Conv (F : ℝ → ℝ) : Prop where
  ana : ∀ u, AnalyticAt ℝ F u
  zero : F 0 = 1
  neg : ∀ u, u < 0 → deriv F u < 0
  pos : ∀ u, 0 < u → 0 < deriv F u
  top : Tendsto F atTop atTop
  bot : Tendsto F atBot atTop

namespace Conv
variable {F : ℝ → ℝ} (hF : Conv F)
include hF

theorem cont : Continuous F := continuous_iff_continuousAt.mpr fun u => (hF.ana u).continuousAt

theorem differentiable : Differentiable ℝ F := fun u => (hF.ana u).differentiableAt

theorem strictMonoOn : StrictMonoOn F (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) hF.cont.continuousOn
  intro u hu
  rw [interior_Ici] at hu
  exact hF.pos u hu

theorem strictAntiOn : StrictAntiOn F (Iic 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic 0) hF.cont.continuousOn
  intro u hu
  rw [interior_Iic] at hu
  exact hF.neg u hu

theorem one_lt {u : ℝ} (hu : 0 < u) : 1 < F u := by
  have := hF.strictMonoOn (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl) (show u ∈ Ici 0 from hu.le) hu
  rwa [hF.zero] at this

theorem exists_neg {u : ℝ} (hu : 0 < u) : ∃ t, t < 0 ∧ F t = F u := by
  obtain ⟨T, hT⟩ := (hF.bot.eventually (eventually_gt_atTop (F u))).exists_forall_of_atBot
  set T' := min T (-1) with hT'
  have hT'0 : T' < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h1 : F T' > F u := hT T' (min_le_left _ _)
  have h2 : F 0 ≤ F u := by rw [hF.zero]; exact (hF.one_lt hu).le
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc' hT'0.le hF.cont.continuousOn ⟨h2, h1.le⟩
  refine ⟨t, lt_of_le_of_ne ht.2 ?_, hFt⟩
  rintro rfl
  rw [hF.zero] at hFt
  exact absurd hFt.symm (hF.one_lt hu).ne'

theorem one_lt_neg {u : ℝ} (hu : u < 0) : 1 < F u := by
  have := hF.strictAntiOn (show u ∈ Iic 0 from hu.le) (show (0:ℝ) ∈ Iic 0 from Set.mem_Iic.mpr le_rfl) hu
  rwa [hF.zero] at this

theorem neg_unique {t t' : ℝ} (ht : t < 0) (ht' : t' < 0) (h : F t = F t') : t = t' :=
  hF.strictAntiOn.injOn (show t ∈ Iic 0 from ht.le) (show t' ∈ Iic 0 from ht'.le) h

end Conv

/-- The negative partner of `u`: the negative root of `F t = F u`. -/
noncomputable def sig (F : ℝ → ℝ) (u : ℝ) : ℝ := Classical.epsilon (fun t => t < 0 ∧ F t = F u)

namespace Conv
variable {F : ℝ → ℝ} (hF : Conv F)
include hF

theorem sig_spec {u : ℝ} (hu : 0 < u) : sig F u < 0 ∧ F (sig F u) = F u :=
  Classical.epsilon_spec (p := fun t => t < 0 ∧ F t = F u) (by
    obtain ⟨t, h1, h2⟩ := hF.exists_neg hu; exact ⟨t, h1, h2⟩)

theorem sig_eq {u t : ℝ} (hu : 0 < u) (ht : t < 0) (h : F t = F u) : sig F u = t :=
  hF.neg_unique (hF.sig_spec hu).1 ht (by rw [(hF.sig_spec hu).2, h])

theorem sig_analytic {u : ℝ} (hu : 0 < u) : AnalyticAt ℝ (sig F) u := by
  set t0 := sig F u with ht0
  obtain ⟨ht0neg, ht0F⟩ := hF.sig_spec hu
  have hd : deriv F t0 ≠ 0 := (hF.neg t0 ht0neg).ne
  have hsd := (hF.ana t0).hasStrictDerivAt
  set r := hsd.localInverse _ _ _ hd with hr
  have hra : AnalyticAt ℝ r (F t0) := (hF.ana t0).analyticAt_localInverse hd
  have hrt0 : r (F t0) = t0 := HasStrictFDerivAt.localInverse_apply_image ..
  have hFu : AnalyticAt ℝ (fun x => r (F x)) u := by
    have : AnalyticAt ℝ r (F u) := by rw [← ht0F]; exact hra
    exact this.comp (hF.ana u)
  refine hFu.congr ?_
  -- r (F x) = sig F x near u
  have hcont : ContinuousAt (fun x => r (F x)) u := hFu.continuousAt
  have hval : r (F u) = t0 := by rw [← ht0F]; exact hrt0
  have e1 : ∀ᶠ x in 𝓝 u, r (F x) < 0 := by
    have : Tendsto (fun x => r (F x)) (𝓝 u) (𝓝 t0) := by rw [← hval]; exact hcont.tendsto
    exact this.eventually (gt_mem_nhds ht0neg)
  have e2 : ∀ᶠ y in 𝓝 (F t0), F (r y) = y := HasStrictDerivAt.eventually_right_inverse ..
  have e3 : ∀ᶠ x in 𝓝 u, F (r (F x)) = F x := by
    have : Tendsto F (𝓝 u) (𝓝 (F t0)) := by rw [ht0F]; exact (hF.cont.tendsto u)
    exact this.eventually e2
  have e4 : ∀ᶠ x in 𝓝 u, 0 < x := lt_mem_nhds hu
  filter_upwards [e1, e3, e4] with x h1 h3 h4
  exact (hF.sig_eq h4 h1 h3).symm

theorem sig_neg {u : ℝ} (hu : 0 < u) : sig F u < 0 := (hF.sig_spec hu).1
theorem F_sig {u : ℝ} (hu : 0 < u) : F (sig F u) = F u := (hF.sig_spec hu).2

theorem sig_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt (sig F) (deriv F u / deriv F (sig F u)) u := by
  have hs := (hF.sig_analytic hu).differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun x => F (sig F x)) (deriv F (sig F u) * deriv (sig F) u) u :=
    HasDerivAt.comp u (hF.differentiable (sig F u)).hasDerivAt hs
  have hc2 : HasDerivAt (fun x => F (sig F x)) (deriv F u) u := by
    have : (fun x => F (sig F x)) =ᶠ[𝓝 u] F :=
      (lt_mem_nhds hu).mono fun x hx => hF.F_sig hx
    exact (hF.differentiable u).hasDerivAt.congr_of_eventuallyEq this
  have h := hc.unique hc2
  have hne : deriv F (sig F u) ≠ 0 := (hF.neg _ (hF.sig_neg hu)).ne
  rw [show deriv F u / deriv F (sig F u) = deriv (sig F) u by field_simp; linarith]
  exact hs

theorem sig_tendsto : Tendsto (sig F) atTop atBot := by
  rw [tendsto_atBot]
  intro M
  -- F is bounded above on [min M 0 , 0]; F(sig u) = F u → ∞
  set M' := min M (-1) with hM'
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := M') (b := 0)).exists_bound_of_continuousOn
    hF.cont.continuousOn
  have hev : ∀ᶠ u in atTop, C < F u := hF.top.eventually (eventually_gt_atTop C)
  filter_upwards [hev, eventually_gt_atTop 0] with u hu hu0
  by_contra hcon
  push Not at hcon
  have hneg := hF.sig_neg hu0
  have hmem : sig F u ∈ Icc M' 0 := ⟨le_trans (min_le_left _ _) hcon.le, hneg.le⟩
  have := hC _ hmem
  rw [hF.F_sig hu0, Real.norm_eq_abs] at this
  linarith [le_abs_self (F u)]

theorem sig_tendsto_zero : Tendsto (sig F) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm : 0 < min ε 1 / 2 := by have := lt_min hε one_pos; linarith
  have h1 : F (-(min ε 1 / 2)) > 1 := hF.one_lt_neg (by linarith)
  have hc : ∀ᶠ u in 𝓝 (0:ℝ), F u < F (-(min ε 1 / 2)) := by
    have := hF.cont.continuousAt (x := 0)
    exact this.eventually (gt_mem_nhds (by rw [hF.zero]; linarith) : ∀ᶠ y in 𝓝 (F 0), y < F (-(min ε 1 / 2)))
  have hc' : ∀ᶠ u in 𝓝[>] (0:ℝ), F u < F (-(min ε 1 / 2)) := eventually_nhdsWithin_of_eventually_nhds hc
  filter_upwards [hc', self_mem_nhdsWithin] with u hu hu0
  have hu0' : 0 < u := hu0
  have hneg := hF.sig_neg hu0'
  rw [Real.dist_eq, sub_zero, abs_of_neg hneg]
  by_contra hcon
  push Not at hcon
  have hle : sig F u ≤ -(min ε 1 / 2) := by
    have : min ε 1 / 2 < ε := by
      have := min_le_left ε 1; linarith
    linarith
  have := hF.strictAntiOn.antitoneOn (show sig F u ∈ Iic 0 from hneg.le)
    (show -(min ε 1 / 2) ∈ Iic 0 from by
      show -(min ε 1 / 2) ≤ 0
      linarith) hle
  rw [hF.F_sig hu0'] at this
  linarith

theorem sig_ratio {g : ℝ → ℝ} (hg : ContinuousAt g 0) (hg0 : 0 < g 0)
    (hFg : ∀ t, F t = 1 + t ^ 2 * g t) :
    Tendsto (fun u => -(sig F u) / u) (𝓝[>] 0) (𝓝 1) := by
  have hσ := hF.sig_tendsto_zero
  have h1 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun u => g (sig F u)) (𝓝[>] 0) (𝓝 (g 0)) := hg.tendsto.comp hσ
  have h3 : Tendsto (fun u => g u / g (sig F u)) (𝓝[>] 0) (𝓝 1) := by
    have := h1.div h2 hg0.ne'
    rwa [div_self hg0.ne'] at this
  have h4 : Tendsto (fun u => Real.sqrt (g u / g (sig F u))) (𝓝[>] 0) (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp h3
    rw [Real.sqrt_one] at this
    exact this
  refine h4.congr' ?_
  have hpos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < g (sig F u) :=
    h2.eventually (lt_mem_nhds hg0)
  filter_upwards [hpos, self_mem_nhdsWithin] with u hgs hu
  have hu' : 0 < u := hu
  have hneg := hF.sig_neg hu'
  have hFeq : sig F u ^ 2 * g (sig F u) = u ^ 2 * g u := by
    have := hF.F_sig hu'
    rw [hFg, hFg u] at this; linarith
  have hsq : (-(sig F u) / u) ^ 2 = g u / g (sig F u) := by
    field_simp; linarith
  rw [← hsq, Real.sqrt_sq (div_nonneg (by linarith) hu'.le)]

end Conv
end JeffriesDiceTournaments.Ties
end SolTiesFile0

section SolTiesFile1

open Filter Topology Set MeasureTheory intervalIntegral

namespace JeffriesDiceTournaments.Ties

/-- Real kernel on the real line: `2 e^{(1-β)t} / (e^t - 1)`. -/
noncomputable def kbR (β t : ℝ) : ℝ := 2 * Real.exp ((1 - β) * t) / (Real.exp t - 1)

/-- The symmetrized kernel `kbR t + kbR (-t)`. -/
noncomputable def jjR (β t : ℝ) : ℝ := kbR β t + kbR β (-t)

theorem exp_sub_one_ne {t : ℝ} (ht : t ≠ 0) : Real.exp t - 1 ≠ 0 := by
  intro h
  have : Real.exp t = Real.exp 0 := by rw [Real.exp_zero]; linarith
  exact ht (Real.exp_injective this)

theorem jjR_eq {β t : ℝ} (ht : t ≠ 0) :
    jjR β t = 2 * (Real.exp ((1 - β) * t) - Real.exp (β * t)) / (Real.exp t - 1) := by
  unfold jjR kbR
  have h1 := exp_sub_one_ne ht
  have h2 : Real.exp (-t) - 1 ≠ 0 := exp_sub_one_ne (neg_ne_zero.mpr ht)
  have e1 : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
  have e2 : Real.exp ((1 - β) * (-t)) = Real.exp (β * t) / Real.exp t := by
    rw [show (1 - β) * (-t) = β * t - t by ring, Real.exp_sub]
  have e3 : Real.exp ((1 - β) * t) * Real.exp (β * t) = Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  have hE : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  rw [e2, e1]
  have h3 : (Real.exp t)⁻¹ - 1 = -(Real.exp t - 1) / Real.exp t := by field_simp; ring
  rw [h3]
  field_simp
  ring

theorem jjR_pos {β t : ℝ} (hβ : β < 1 / 2) (ht : 0 < t) : 0 < jjR β t := by
  rw [jjR_eq ht.ne']
  have h1 : 0 < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht.ne']
  have h2 : Real.exp (β * t) < Real.exp ((1 - β) * t) := Real.exp_lt_exp.mpr (by nlinarith)
  positivity

theorem jjR_neg {β t : ℝ} (hβ : 1 / 2 < β) (ht : 0 < t) : jjR β t < 0 := by
  rw [jjR_eq ht.ne']
  have h1 : 0 < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht.ne']
  have h2 : Real.exp ((1 - β) * t) < Real.exp (β * t) := Real.exp_lt_exp.mpr (by nlinarith)
  apply div_neg_of_neg_of_pos _ h1
  linarith

theorem jjR_bound {β t : ℝ} (h0 : 0 < β) (h1 : β < 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |jjR β t| ≤ 4 * Real.exp 1 := by
  rw [jjR_eq ht0.ne']
  have hd : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have hdpos : 0 < Real.exp t - 1 := lt_of_lt_of_le ht0 hd
  have hx : |(1 - 2 * β) * t| ≤ 1 := by
    rw [abs_mul, abs_of_pos ht0]
    have : |1 - 2 * β| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |1 - 2 * β| * t ≤ 1 * 1 := mul_le_mul this ht1 ht0.le zero_le_one
      _ = 1 := one_mul 1
  have hexp := Real.abs_exp_sub_one_le hx
  have hnum : Real.exp ((1 - β) * t) - Real.exp (β * t) =
      Real.exp (β * t) * (Real.exp ((1 - 2 * β) * t) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  rw [hnum, abs_div, abs_mul, abs_mul, abs_of_pos hdpos, abs_two, abs_of_pos (Real.exp_pos _)]
  have hb : Real.exp (β * t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by nlinarith)
  have habs : |1 - 2 * β| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hxa : |Real.exp ((1 - 2 * β) * t) - 1| ≤ 2 * t := by
    refine hexp.trans ?_
    rw [abs_mul, abs_of_pos ht0] at *
    nlinarith [abs_nonneg (1 - 2 * β)]
  rw [div_le_iff₀ hdpos]
  have : 2 * (Real.exp (β * t) * |Real.exp ((1 - 2 * β) * t) - 1|) ≤
      2 * (Real.exp 1 * (2 * t)) :=
    by gcongr
  calc _ ≤ 2 * (Real.exp 1 * (2 * t)) := this
    _ = 4 * Real.exp 1 * t := by ring
    _ ≤ 4 * Real.exp 1 * (Real.exp t - 1) := by gcongr

theorem continuousAt_kbR (β : ℝ) {t : ℝ} (ht : t ≠ 0) : ContinuousAt (kbR β) t := by
  unfold kbR
  exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.div
    (Real.continuous_exp.sub continuous_const).continuousAt (exp_sub_one_ne ht)

theorem continuousAt_jjR (β : ℝ) {t : ℝ} (ht : t ≠ 0) : ContinuousAt (jjR β) t := by
  unfold jjR
  exact (continuousAt_kbR β ht).add
    ((continuousAt_kbR β (neg_ne_zero.mpr ht)).comp (continuous_neg.continuousAt))

theorem measurable_jjR (β : ℝ) : Measurable (jjR β) := by
  unfold jjR kbR
  fun_prop

theorem jjR_intervalIntegrable {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {u : ℝ} (hu : 0 ≤ u) :
    IntervalIntegrable (jjR β) volume 0 u := by
  have hA : IntervalIntegrable (jjR β) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Measure.integrableOn_of_bounded (M := 4 * Real.exp 1) (by simp)
      (measurable_jjR β).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht => by
      rw [Real.norm_eq_abs]; exact jjR_bound h0 h1 ht.1 ht.2
  have hB : ∀ M : ℝ, 1 ≤ M → IntervalIntegrable (jjR β) volume 1 M := by
    intro M hM
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hM] at ht
    exact (continuousAt_jjR β (by linarith [ht.1])).continuousWithinAt
  by_cases hu1 : u ≤ 1
  · exact hA.mono_set (by rw [uIcc_of_le hu, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hu1)
  · push Not at hu1
    exact hA.trans (hB u hu1.le)

/-- Primitive of the symmetrized kernel from `0`. -/
noncomputable def Jf (β u : ℝ) : ℝ := ∫ t in (0:ℝ)..u, jjR β t

theorem Jf_hasDerivAt {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (Jf β) (jjR β u) u := by
  unfold Jf
  refine intervalIntegral.integral_hasDerivAt_right
    (jjR_intervalIntegrable h0 h1 hu.le) ?_ (continuousAt_jjR β hu.ne')
  exact (measurable_jjR β).stronglyMeasurable.stronglyMeasurableAtFilter

theorem Jf_small {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |Jf β u| ≤ 4 * Real.exp 1 * u := by
  unfold Jf
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u)
    (f := jjR β) (C := 4 * Real.exp 1) (fun t ht => by
      rw [uIoc_of_le hu0] at ht
      rw [Real.norm_eq_abs]; exact jjR_bound h0 h1 ht.1 (ht.2.trans hu1))
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ u - 0)] at this
  simpa [mul_comm] using this

theorem Jf_tendsto_zero {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    Tendsto (Jf β) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC : 0 < 4 * Real.exp 1 := by positivity
  have : ∀ᶠ u in 𝓝[>] (0:ℝ), u < min 1 (ε / (4 * Real.exp 1)) :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (lt_min one_pos (by positivity)))
  filter_upwards [this, self_mem_nhdsWithin] with u hu hu0
  have hu0' : 0 < u := hu0
  have hu1 : u < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : u < ε / (4 * Real.exp 1) := lt_of_lt_of_le hu (min_le_right _ _)
  rw [Real.dist_eq, sub_zero]
  calc |Jf β u| ≤ 4 * Real.exp 1 * u := Jf_small h0 h1 hu0'.le hu1.le
    _ < ε := by rwa [lt_div_iff₀ hC, mul_comm] at hu2

theorem Jf_mono_pos {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (hβ : β < 1 / 2) {u : ℝ} (hu : 1 ≤ u) :
    Jf β 1 ≤ Jf β u := by
  unfold Jf
  have hI := jjR_intervalIntegrable h0 h1 (zero_le_one.trans hu)
  have hA : IntervalIntegrable (jjR β) volume 0 1 := jjR_intervalIntegrable h0 h1 zero_le_one
  have hB : IntervalIntegrable (jjR β) volume 1 u := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hu] at ht
    exact (continuousAt_jjR β (by linarith [ht.1])).continuousWithinAt
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hA hB
  have : 0 ≤ ∫ t in (1:ℝ)..u, jjR β t := by
    apply intervalIntegral.integral_nonneg hu
    intro t ht
    exact (jjR_pos hβ (by linarith [ht.1])).le
  linarith

theorem Jf_one_pos {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (hβ : β < 1 / 2) : 0 < Jf β 1 := by
  unfold Jf
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (jjR_intervalIntegrable h0 h1 zero_le_one)
  · intro t ht; exact jjR_pos hβ ht.1
  · exact zero_lt_one

end JeffriesDiceTournaments.Ties
end SolTiesFile1

section SolTiesFile2

open Filter Topology Set MeasureTheory intervalIntegral

namespace JeffriesDiceTournaments.Ties

theorem kbR_intervalIntegrable_neg (β : ℝ) {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    IntervalIntegrable (kbR β) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have : t < 0 := by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at ht; linarith [ht.2]
    · rw [uIcc_of_ge h] at ht; linarith [ht.2]
  exact (continuousAt_kbR β this.ne).continuousWithinAt

/-- Primitive of the kernel on the negative half-line. -/
noncomputable def Pn (β x : ℝ) : ℝ := ∫ t in (-1:ℝ)..x, kbR β t

theorem Pn_hasDerivAt (β : ℝ) {x : ℝ} (hx : x < 0) : HasDerivAt (Pn β) (kbR β x) x := by
  unfold Pn
  refine intervalIntegral.integral_hasDerivAt_right
    (kbR_intervalIntegrable_neg β (by norm_num) hx) ?_ (continuousAt_kbR β hx.ne)
  have : Measurable (kbR β) := by unfold kbR; fun_prop
  exact this.stronglyMeasurable.stronglyMeasurableAtFilter

theorem integral_kbR_eq (β : ℝ) {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    ∫ t in a..b, kbR β t = Pn β b - Pn β a := by
  unfold Pn
  have := intervalIntegral.integral_add_adjacent_intervals
    (kbR_intervalIntegrable_neg β (by norm_num : (-1:ℝ) < 0) ha) (kbR_intervalIntegrable_neg β ha hb)
  linarith

/-- The constant-in-`u` combination. -/
noncomputable def Aab (F : ℝ → ℝ) (β u : ℝ) : ℝ := Jf β u + Pn β (-u) - Pn β (sig F u)

theorem Aab_hasDerivAt {F : ℝ → ℝ} (hF : Conv F) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {u : ℝ}
    (hu : 0 < u) :
    HasDerivAt (Aab F β) (kbR β u - kbR β (sig F u) * (deriv F u / deriv F (sig F u))) u := by
  have hJ := Jf_hasDerivAt h0 h1 hu
  have hP1 : HasDerivAt (fun x => Pn β (-x)) (kbR β (-u) * (-1)) u := by
    have := (Pn_hasDerivAt β (by linarith : -u < 0))
    exact HasDerivAt.comp u this (hasDerivAt_neg u)
  have hP2 : HasDerivAt (fun x => Pn β (sig F x))
      (kbR β (sig F u) * (deriv F u / deriv F (sig F u))) u :=
    HasDerivAt.comp u (Pn_hasDerivAt β (hF.sig_neg hu)) (hF.sig_hasDerivAt hu)
  have := (hJ.add hP1).sub hP2
  refine this.congr_deriv ?_
  have : jjR β u = kbR β u + kbR β (-u) := rfl
  rw [this]; ring

theorem Aab_deriv_zero {F : ℝ → ℝ} (hF : Conv F) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {u : ℝ}
    (hu : 0 < u)
    (hQ : kbR β u / deriv F u = kbR β (sig F u) / deriv F (sig F u)) :
    deriv (Aab F β) u = 0 := by
  rw [(Aab_hasDerivAt hF h0 h1 hu).deriv]
  have h1' : deriv F u ≠ 0 := (hF.pos u hu).ne'
  have h2' : deriv F (sig F u) ≠ 0 := (hF.neg _ (hF.sig_neg hu)).ne
  have : kbR β (sig F u) = kbR β u / deriv F u * deriv F (sig F u) := by
    rw [hQ]; field_simp
  rw [this]; field_simp; ring

theorem Aab_const {F : ℝ → ℝ} (hF : Conv F) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hQ : ∀ u, 0 < u → kbR β u / deriv F u = kbR β (sig F u) / deriv F (sig F u))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Aab F β x = Aab F β y := by
  refine IsOpen.is_const_of_deriv_eq_zero (f := Aab F β) (isOpen_Ioi (a := (0:ℝ)))
    (convex_Ioi 0).isPreconnected ?_ ?_ (show x ∈ Ioi (0:ℝ) from hx) (show y ∈ Ioi (0:ℝ) from hy)
  · intro u hu
    exact (Aab_hasDerivAt hF h0 h1 hu).differentiableAt.differentiableWithinAt
  · intro u hu
    exact Aab_deriv_zero hF h0 h1 hu (hQ u hu)

theorem Aab_tendsto_zero {F : ℝ → ℝ} (hF : Conv F) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    {M r : ℝ} (hr : 0 < r) (hM : ∀ t : ℝ, -r ≤ t → t < 0 → |kbR β t - 2 / t| ≤ M)
    {g : ℝ → ℝ} (hg : ContinuousAt g 0) (hg0 : 0 < g 0) (hFg : ∀ t, F t = 1 + t ^ 2 * g t) :
    Tendsto (Aab F β) (𝓝[>] 0) (𝓝 0) := by
  have hσ := hF.sig_tendsto_zero
  have hratio := hF.sig_ratio hg hg0 hFg
  -- the three pieces
  have hJ := Jf_tendsto_zero h0 h1
  have hlog : Tendsto (fun u => -2 * Real.log (-(sig F u) / u)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at this
    simpa using this.const_mul (-2)
  have hE : Tendsto (fun u => M * |-u - sig F u|) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun u : ℝ => -u - sig F u) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun u : ℝ => -u) (𝓝[>] 0) (𝓝 0) := by
        simpa using (continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
      simpa using this.sub hσ
    simpa using (h2.abs).const_mul M
  -- error term
  have hsq : ∀ᶠ u in 𝓝[>] (0:ℝ), |Aab F β u - (Jf β u + -2 * Real.log (-(sig F u) / u))| ≤
      M * |-u - sig F u| := by
    have hs1 : ∀ᶠ u in 𝓝[>] (0:ℝ), -r < sig F u :=
      hσ.eventually (lt_mem_nhds (by linarith))
    have hs2 : ∀ᶠ u in 𝓝[>] (0:ℝ), u < r :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hr)
    filter_upwards [hs1, hs2, self_mem_nhdsWithin] with u hu1 hu2 hu0
    have hu0' : 0 < u := hu0
    have hneg := hF.sig_neg hu0'
    have hnu : -u < 0 := by linarith
    have hsplit : Aab F β u = Jf β u + ∫ t in (sig F u)..(-u), kbR β t := by
      rw [integral_kbR_eq β hneg hnu]; unfold Aab; ring
    have hint1 : IntervalIntegrable (fun t => kbR β t - 2 / t) volume (sig F u) (-u) := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      have : t < 0 := by
        rcases le_total (sig F u) (-u) with h | h
        · rw [uIcc_of_le h] at ht; linarith [ht.2]
        · rw [uIcc_of_ge h] at ht; linarith [ht.2]
      exact ((continuousAt_kbR β this.ne).sub (continuousAt_const.div continuousAt_id this.ne)).continuousWithinAt
    have hint2 : IntervalIntegrable (fun t : ℝ => 2 / t) volume (sig F u) (-u) := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      have : t < 0 := by
        rcases le_total (sig F u) (-u) with h | h
        · rw [uIcc_of_le h] at ht; linarith [ht.2]
        · rw [uIcc_of_ge h] at ht; linarith [ht.2]
      exact (continuousAt_const.div continuousAt_id this.ne).continuousWithinAt
    have hdecomp : ∫ t in (sig F u)..(-u), kbR β t =
        (∫ t in (sig F u)..(-u), (kbR β t - 2 / t)) + ∫ t in (sig F u)..(-u), 2 / t := by
      rw [← intervalIntegral.integral_add hint1 hint2]
      congr 1; funext t; ring
    have hlogint : ∫ t in (sig F u)..(-u), 2 / t = -2 * Real.log (-(sig F u) / u) := by
      have : ∀ t : ℝ, 2 / t = 2 * (1 / t) := fun t => by ring
      simp_rw [this]
      rw [intervalIntegral.integral_const_mul, integral_one_div_of_neg hneg hnu]
      have : -u / sig F u = (-(sig F u) / u)⁻¹ := by
        field_simp
      rw [this, Real.log_inv]; ring
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := sig F u) (b := -u)
      (f := fun t => kbR β t - 2 / t) (C := M) (fun t ht => by
        have htt : t < 0 ∧ -r ≤ t := by
          rcases le_total (sig F u) (-u) with h | h
          · rw [uIoc_of_le h] at ht; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
          · rw [uIoc_of_ge h] at ht; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [Real.norm_eq_abs]; exact hM t htt.2 htt.1)
    rw [hsplit, hdecomp, hlogint]
    have : Jf β u + ((∫ t in (sig F u)..(-u), (kbR β t - 2 / t)) + -2 * Real.log (-(sig F u) / u)) -
        (Jf β u + -2 * Real.log (-(sig F u) / u)) = ∫ t in (sig F u)..(-u), (kbR β t - 2 / t) := by ring
    rw [this]
    exact hbd
  have hmain : Tendsto (fun u => Jf β u + -2 * Real.log (-(sig F u) / u)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hJ.add hlog
  have herr : Tendsto (fun u => Aab F β u - (Jf β u + -2 * Real.log (-(sig F u) / u)))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hE
    filter_upwards [hsq] with u hu
    rwa [Real.norm_eq_abs]
  have := herr.add hmain
  simpa using this

theorem analyticAt_kbR (β : ℝ) {t : ℝ} (ht : t ≠ 0) : AnalyticAt ℝ (kbR β) t := by
  unfold kbR
  have h1 : AnalyticAt ℝ (fun t : ℝ => 2 * Real.exp ((1 - β) * t)) t :=
    analyticAt_const.mul (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id))
  have h2 : AnalyticAt ℝ (fun t : ℝ => Real.exp t - 1) t :=
    analyticAt_rexp.sub analyticAt_const
  exact h1.div h2 (exp_sub_one_ne ht)

theorem Q_all {F : ℝ → ℝ} (hF : Conv F) {β : ℝ}
    (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), kbR β u / deriv F u = kbR β (sig F u) / deriv F (sig F u)) :
    ∀ u, 0 < u → kbR β u / deriv F u = kbR β (sig F u) / deriv F (sig F u) := by
  obtain ⟨ε, hε0, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hloc
  have hε : 0 < ε := hε0
  set G : ℝ → ℝ := fun u => kbR β u / deriv F u - kbR β (sig F u) / deriv F (sig F u) with hG
  have hana : AnalyticOnNhd ℝ G (Ioi 0) := by
    intro u hu
    have hu' : 0 < u := hu
    have hFd : ∀ x, AnalyticAt ℝ (deriv F) x := fun x => (hF.ana x).deriv
    have hs := hF.sig_analytic hu'
    have hneg := hF.sig_neg hu'
    refine ((analyticAt_kbR β hu'.ne').div (hFd u) (hF.pos u hu').ne').sub ?_
    exact ((analyticAt_kbR β hneg.ne).comp hs).div ((hFd _).comp hs) (hF.neg _ hneg).ne
  have hzero : G =ᶠ[𝓝 (ε / 2)] 0 := by
    have : Ioo 0 ε ∈ 𝓝 (ε / 2) := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [this] with u hu
    simp only [hG, Pi.zero_apply]
    rw [hsub hu]; ring
  have := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (show ε / 2 ∈ Ioi (0:ℝ) from by simp; linarith) hzero
  intro u hu
  have := this (show u ∈ Ioi (0:ℝ) from hu)
  simp only [hG, Pi.zero_apply] at this
  linarith

theorem kbR_bound_neg {β t : ℝ} (_hβ : β ≤ 1) (ht : t ≤ -1) :
    |kbR β t| ≤ 4 * Real.exp ((1 - β) * t) := by
  unfold kbR
  have hlt : Real.exp t < 1 := by
    have := Real.exp_lt_exp.mpr (show t < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hhalf : Real.exp t ≤ 1 / 2 := by
    have h1 : Real.exp t ≤ Real.exp (-1) := Real.exp_le_exp.mpr ht
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have := Real.add_one_le_exp (1:ℝ)
      rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      norm_num; linarith
    linarith
  have hden : 1 / 2 ≤ |Real.exp t - 1| := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  have hpos : 0 < |Real.exp t - 1| := by linarith
  rw [abs_div, abs_mul, abs_two, abs_of_pos (Real.exp_pos _), div_le_iff₀ hpos]
  have := Real.exp_pos ((1 - β) * t)
  nlinarith

theorem tail_int {β : ℝ} (h1 : β < 1) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ -1) :
    |∫ t in a..b, kbR β t| ≤ 4 / (1 - β) * Real.exp ((1 - β) * b) := by
  have hc : 0 < 1 - β := by linarith
  have ha : a < 0 := by linarith
  have hint := kbR_intervalIntegrable_neg β ha (by linarith : b < 0)
  have hd : ∀ t : ℝ, HasDerivAt (fun t => 4 / (1 - β) * Real.exp ((1 - β) * t))
      (4 * Real.exp ((1 - β) * t)) t := by
    intro t
    have h := ((hasDerivAt_id t).const_mul (1 - β)).exp
    have := h.const_mul (4 / (1 - β))
    refine this.congr_deriv ?_
    simp; field_simp
  have hcont : Continuous (fun t : ℝ => 4 * Real.exp ((1 - β) * t)) := by fun_prop
  have hI : ∫ t in a..b, 4 * Real.exp ((1 - β) * t) =
      4 / (1 - β) * Real.exp ((1 - β) * b) - 4 / (1 - β) * Real.exp ((1 - β) * a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hcont.intervalIntegrable _ _)
  calc |∫ t in a..b, kbR β t| ≤ ∫ t in a..b, |kbR β t| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, 4 * Real.exp ((1 - β) * t) := by
        apply intervalIntegral.integral_mono_on hab hint.abs (hcont.intervalIntegrable _ _)
        intro t ht
        exact kbR_bound_neg h1.le (by linarith [ht.2])
    _ ≤ _ := by
        rw [hI]
        have : 0 ≤ 4 / (1 - β) * Real.exp ((1 - β) * a) := by positivity
        linarith

theorem jjR_symm (β t : ℝ) : jjR (1 - β) t = - jjR β t := by
  by_cases ht : t = 0
  · subst ht; simp [jjR, kbR]
  · rw [jjR_eq ht, jjR_eq ht]
    rw [show (1 - (1 - β)) * t = β * t by ring, show (1 - β) * t = (1 - β) * t from rfl,
      show β * t = β * t from rfl]
    have : Real.exp (β * t) - Real.exp ((1 - β) * t) = -(Real.exp ((1 - β) * t) - Real.exp (β * t)) := by ring
    rw [show 2 * (Real.exp (β * t) - Real.exp ((1 - β) * t)) / (Real.exp t - 1) =
      -(2 * (Real.exp ((1 - β) * t) - Real.exp (β * t)) / (Real.exp t - 1)) by
        rw [this]; ring]

theorem Jf_symm (β u : ℝ) : Jf (1 - β) u = - Jf β u := by
  unfold Jf
  rw [← intervalIntegral.integral_neg]
  congr 1; funext t; exact jjR_symm β t

theorem Jf_abs_ge {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (hne : β ≠ 1 / 2) :
    ∃ m : ℝ, 0 < m ∧ ∀ u : ℝ, 1 ≤ u → m ≤ |Jf β u| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨Jf β 1, Jf_one_pos h0 h1 hlt, fun u hu => ?_⟩
    rw [abs_of_pos (lt_of_lt_of_le (Jf_one_pos h0 h1 hlt) (Jf_mono_pos h0 h1 hlt hu))]
    exact Jf_mono_pos h0 h1 hlt hu
  · have h0' : 0 < 1 - β := by linarith
    have h1' : 1 - β < 1 := by linarith
    have hlt : 1 - β < 1 / 2 := by linarith
    refine ⟨Jf (1 - β) 1, Jf_one_pos h0' h1' hlt, fun u hu => ?_⟩
    have hm := Jf_mono_pos h0' h1' hlt hu
    have hs : Jf β u = -Jf (1 - β) u := by have := Jf_symm β u; linarith
    rw [hs, abs_neg, abs_of_pos (lt_of_lt_of_le (Jf_one_pos h0' h1' hlt) hm)]
    exact hm

/-- Global contradiction: a local reflection symmetry of `kbR / F'` cannot hold for `β ∉ {0, 1/2, 1}`. -/
theorem global_contra {F : ℝ → ℝ} (hF : Conv F) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hne : β ≠ 1 / 2) {M r : ℝ} (hr : 0 < r)
    (hM : ∀ t : ℝ, -r ≤ t → t < 0 → |kbR β t - 2 / t| ≤ M)
    {g : ℝ → ℝ} (hg : ContinuousAt g 0) (hg0 : 0 < g 0) (hFg : ∀ t, F t = 1 + t ^ 2 * g t)
    (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), kbR β u / deriv F u = kbR β (sig F u) / deriv F (sig F u)) :
    False := by
  have hQ := Q_all hF hloc
  have hconst : ∀ u, 0 < u → Aab F β u = Aab F β 1 := fun u hu =>
    Aab_const hF h0 h1 hQ hu one_pos
  have hlim := Aab_tendsto_zero hF h0 h1 hr hM hg hg0 hFg
  have hzero : Aab F β 1 = 0 := by
    have h2 : Tendsto (Aab F β) (𝓝[>] 0) (𝓝 (Aab F β 1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hconst u hu).symm
    exact tendsto_nhds_unique h2 hlim
  have hA0 : ∀ u, 0 < u → Aab F β u = 0 := fun u hu => by rw [hconst u hu, hzero]
  obtain ⟨m, hm, hJm⟩ := Jf_abs_ge h0 h1 hne
  set c := 1 - β with hc
  have hcpos : 0 < c := by linarith
  have hT : Tendsto (fun u => 4 / c * (Real.exp (-c * u) + Real.exp (c * sig F u))) atTop (𝓝 0) := by
    have e1 : Tendsto (fun u : ℝ => Real.exp (-c * u)) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      exact tendsto_id.const_mul_atTop_of_neg (by linarith)
    have e2 : Tendsto (fun u => Real.exp (c * sig F u)) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      exact (hF.sig_tendsto).const_mul_atBot hcpos
    simpa using (e1.add e2).const_mul (4 / c)
  have hev1 : ∀ᶠ u in atTop, 4 / c * (Real.exp (-c * u) + Real.exp (c * sig F u)) < m :=
    hT.eventually (gt_mem_nhds hm)
  have hev2 : ∀ᶠ u in atTop, sig F u ≤ -1 := hF.sig_tendsto.eventually (eventually_le_atBot (-1))
  obtain ⟨u, h1', h2', h3'⟩ := (hev1.and (hev2.and (eventually_ge_atTop (1:ℝ)))).exists
  have hu0 : 0 < u := by linarith
  have hneg := hF.sig_neg hu0
  have hdiff : |Pn β (-u) - Pn β (sig F u)| ≤ 4 / c * (Real.exp (-c * u) + Real.exp (c * sig F u)) := by
    have hI : ∫ t in (sig F u)..(-u), kbR β t = Pn β (-u) - Pn β (sig F u) :=
      integral_kbR_eq β hneg (by linarith)
    rw [← hI]
    have hpos1 := Real.exp_pos (-c * u)
    have hpos2 := Real.exp_pos (c * sig F u)
    rcases le_total (sig F u) (-u) with h | h
    · have := tail_int (β := β) (by linarith) h (by linarith)
      have e : (1 - β) * (-u) = -c * u := by rw [hc]; ring
      rw [e] at this
      refine this.trans ?_
      have : 0 ≤ 4 / c * Real.exp (c * sig F u) := by positivity
      nlinarith
    · rw [intervalIntegral.integral_symm, abs_neg]
      have := tail_int (β := β) (by linarith) h (by linarith [hF.sig_neg hu0] : sig F u ≤ -1)
      have e : (1 - β) * (sig F u) = c * sig F u := by rw [hc]
      rw [e] at this
      refine this.trans ?_
      have : 0 ≤ 4 / c * Real.exp (-c * u) := by positivity
      nlinarith
  have hA : Aab F β u = Jf β u + (Pn β (-u) - Pn β (sig F u)) := by unfold Aab; ring
  have hJ := hJm u h3'
  have := hA0 u hu0
  rw [hA] at this
  have h5 : |Jf β u| = |Pn β (-u) - Pn β (sig F u)| := by
    have : Jf β u = -(Pn β (-u) - Pn β (sig F u)) := by linarith
    rw [this, abs_neg]
  linarith

end JeffriesDiceTournaments.Ties
end SolTiesFile2

section SolTiesFile3

/-!
# Jeffries dice ties: pole part of the kernel in the coordinate

`exists_divisor`, `pole_part` (`K(s v) s'(v) = 2/v + Γ(v)` with `Γ` analytic when
`K = 2/u + k`), the kernel `Kc u = (e^u+1)/(e^u-1) = coth(u/2)` and `Kc_pole`
(`Kc u = 2/u + k u`, `k` analytic).
-/

open Complex Filter Topology

namespace JeffriesDiceTournaments.Ties

/-- Divide an analytic function vanishing at `0` by `v`. -/
theorem exists_divisor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q 0 ∧ q 0 = deriv f 0 ∧ ∀ v, f v = v * q v := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨dslope f 0, hp.has_fpower_series_dslope_fslope.analyticAt, ?_, fun v => ?_⟩
  · rw [dslope_same]
  · have a := sub_smul_dslope f 0 v
    simp only [sub_zero, smul_eq_mul, h0] at a
    linear_combination -a

/-- Pole part of `K(s v) s'(v)`: if `K = 2/u + k` with `k` analytic and `s` is an analytic
change of variable with `s 0 = 0`, `s'(0) ≠ 0`, then `K(s v) s'(v) = 2/v + Γ(v)` with `Γ` analytic. -/
theorem pole_part {s k : ℂ → ℂ} (hs : AnalyticAt ℂ s 0) (hs0 : s 0 = 0) (hs1 : deriv s 0 ≠ 0)
    (hk : AnalyticAt ℂ k 0) :
    ∃ Γ : ℂ → ℂ, AnalyticAt ℂ Γ 0 ∧ ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 →
      (2 / s v + k (s v)) * deriv s v = 2 / v + Γ v := by
  obtain ⟨q, hq, hq0, hsq⟩ := exists_divisor hs hs0
  have hq0' : q 0 ≠ 0 := by rw [hq0]; exact hs1
  have hqne : ∀ᶠ v in 𝓝 (0:ℂ), q v ≠ 0 := hq.continuousAt.eventually_ne hq0'
  have hderiv : ∀ᶠ v in 𝓝 (0:ℂ), deriv s v = q v + v * deriv q v := by
    have : ∀ᶠ v in 𝓝 (0:ℂ), s =ᶠ[𝓝 v] fun x => x * q x := by
      exact Eventually.of_forall (fun v => Eventually.of_forall (fun x => hsq x))
    filter_upwards [hq.eventually_analyticAt] with v hv
    have h1 : HasDerivAt (fun x => x * q x) (1 * q v + v * deriv q v) v :=
      (hasDerivAt_id v).mul hv.differentiableAt.hasDerivAt
    have : s = fun x => x * q x := funext hsq
    rw [this, h1.deriv]; ring
  refine ⟨fun v => 2 * deriv q v / q v + k (s v) * deriv s v, ?_, ?_⟩
  · have hdq : AnalyticAt ℂ (deriv q) 0 := hq.deriv
    have hds : AnalyticAt ℂ (deriv s) 0 := hs.deriv
    exact ((analyticAt_const.mul hdq).div hq hq0').add ((hk.comp_of_eq hs hs0).mul hds)
  · filter_upwards [hqne, hderiv] with v hv hd hv0
    rw [hd, hsq v]
    have : (v * q v) ≠ 0 := mul_ne_zero hv0 hv
    field_simp
    ring

/-- The kernel `coth (u/2) = (e^u + 1)/(e^u - 1)`. -/
noncomputable def Kc (u : ℂ) : ℂ := (Complex.exp u + 1) / (Complex.exp u - 1)

/-- `Kc u = 2/u + k u` with `k` analytic at `0`. -/
theorem Kc_pole : ∃ k : ℂ → ℂ, AnalyticAt ℂ k 0 ∧ ∀ u : ℂ, u ≠ 0 → Complex.exp u ≠ 1 →
    Kc u = 2 / u + k u := by
  have hexp : AnalyticAt ℂ (fun u : ℂ => Complex.exp u - 1) 0 :=
    (analyticAt_cexp).sub analyticAt_const
  obtain ⟨E, hE, hE0, hEu⟩ := exists_divisor hexp (by simp)
  have hE0' : E 0 = 1 := by
    rw [hE0]
    have : deriv (fun u : ℂ => Complex.exp u - 1) 0 = 1 := by
      have := ((Complex.hasDerivAt_exp 0).sub_const 1).deriv
      simp
    exact this
  have hN : AnalyticAt ℂ (fun u : ℂ => Complex.exp u + 1 - 2 * E u) 0 :=
    ((analyticAt_cexp).add analyticAt_const).sub (analyticAt_const.mul hE)
  obtain ⟨M, hM, -, hMu⟩ := exists_divisor hN (by simp [hE0']; norm_num)
  have hEne : E 0 ≠ 0 := by rw [hE0']; norm_num
  refine ⟨fun u => M u / E u, hM.div hE hEne, fun u hu hu1 => ?_⟩
  have h1 : Complex.exp u - 1 = u * E u := hEu u
  have h2 : Complex.exp u + 1 - 2 * E u = u * M u := hMu u
  have hne : Complex.exp u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hEu0 : E u ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact hne h1
  unfold Kc
  rw [h1]
  have : Complex.exp u + 1 = 2 * E u + u * M u := by linear_combination h2
  rw [this]
  field_simp

end JeffriesDiceTournaments.Ties
end SolTiesFile3

section SolTiesFile4

/-!
# Jeffries dice: easy parts of the recurrence obstruction (`ties.md`)

Namespace `JeffriesDiceTournaments.Ties`. The law of a bounded integer variable is `p : ℤ → ℝ`
with finite support `S`, `p ≥ 0`, `∑ p = 1`. `imbalance S p n` is the quantity
`Pr(S_n > 0) - Pr(S_n < 0)` (definition identical to the Prove2Me mission definition) and `E S p n g`
is `𝔼 g(S_n)`, with `E_succ` the convolution recursion.

Proved here (no analysis beyond exponential moments):
* `imbalance_eq_zero_of_symm`: a symmetric law has imbalance `0` for every `n`;
* `eventually_imbalance_pos` / `eventually_imbalance_neg`: nonzero mean gives eventually a
  fixed nonzero sign;
* `symm_of_mgf_even`: `F(u) = F(-u)` for all real `u` forces `p z = p (-z)`;
* `infinite_ties_of_hardStep`: the mission statement follows from `HardStep`, the precise statement
  that a mean-zero nonsymmetric law has eventually nonvanishing imbalance.

`HardStep` (the analytic core of `ties.md`) is proved in `TiesHardStep.lean` as `hardStep`, which
gives the unconditional `jeffries_dice_ties` there; the proof is spread over the other `Ties*.lean`
modules. This file only contains the elementary reductions.
-/

namespace JeffriesDiceTournaments.Ties

/-- Expectation of `g (S_n)` for the sum of `n` independent copies of the law `p` on `S`. -/
noncomputable def E (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) (g : ℤ → ℝ) : ℝ :=
  ∑ f : Fin n → ↥S, (∏ i, p (f i)) * g (∑ i, (f i : ℤ))

theorem E_zero (S : Finset ℤ) (p : ℤ → ℝ) (g : ℤ → ℝ) : E S p 0 g = g 0 := by
  simp [E]

theorem E_succ (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) (g : ℤ → ℝ) :
    E S p (n + 1) g = ∑ z ∈ S, p z * E S p n (fun m => g (z + m)) := by
  unfold E
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ↥S)).sum_comp, Fintype.sum_prod_type]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [Fin.consEquiv, Fin.prod_univ_succ, Fin.sum_univ_succ, mul_assoc]



section
variable {S : Finset ℤ} {p : ℤ → ℝ}

theorem E_const_mul (n : ℕ) (c : ℝ) (g : ℤ → ℝ) :
    E S p n (fun m => c * g m) = c * E S p n g := by
  unfold E
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

theorem E_add (n : ℕ) (g h : ℤ → ℝ) :
    E S p n (fun m => g m + h m) = E S p n g + E S p n h := by
  unfold E
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => by ring

theorem E_const (hs : ∑ z ∈ S, p z = 1) (n : ℕ) (c : ℝ) :
    E S p n (fun _ => c) = c := by
  induction n with
  | zero => simp [E]
  | succ n ih =>
    rw [E_succ]
    simp only [ih]
    rw [← Finset.sum_mul, hs, one_mul]

theorem E_mono (hn : ∀ z, 0 ≤ p z) (n : ℕ) {g h : ℤ → ℝ} (hgh : ∀ m, g m ≤ h m) :
    E S p n g ≤ E S p n h := by
  unfold E
  refine Finset.sum_le_sum fun f _ => ?_
  exact mul_le_mul_of_nonneg_left (hgh _) (Finset.prod_nonneg fun i _ => hn _)

/-- Moment generating function. -/
noncomputable def mgf (S : Finset ℤ) (p : ℤ → ℝ) (u : ℝ) : ℝ := ∑ z ∈ S, p z * Real.exp (u * z)

theorem E_exp (n : ℕ) (u : ℝ) :
    E S p n (fun m => Real.exp (u * m)) = mgf S p u ^ n := by
  induction n with
  | zero => simp [E]
  | succ n ih =>
    rw [E_succ]
    have h : ∀ z ∈ S, p z * E S p n (fun m => Real.exp (u * ((z + m : ℤ) : ℝ))) =
        (p z * Real.exp (u * z)) * mgf S p u ^ n := by
      intro z _
      have : (fun m : ℤ => Real.exp (u * ((z + m : ℤ) : ℝ))) =
          fun m : ℤ => Real.exp (u * z) * Real.exp (u * m) := by
        funext m; rw [← Real.exp_add]; push_cast; ring_nf
      rw [this, E_const_mul, ih]; ring
    rw [Finset.sum_congr rfl h, ← Finset.sum_mul, pow_succ, mul_comm]
    rfl


theorem sum_neg_T (T : Finset ℤ) (hT : ∀ z, -z ∈ T ↔ z ∈ T) (f : ℤ → ℝ) :
    ∑ z ∈ T, f (-z) = ∑ z ∈ T, f z :=
  Finset.sum_equiv (Equiv.neg ℤ) (fun z => by simpa using (hT z).symm) (fun z _ => rfl)

theorem mem_symmHull (S : Finset ℤ) (z : ℤ) :
    -z ∈ S ∪ S.image (fun z => -z) ↔ z ∈ S ∪ S.image (fun z => -z) := by
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨a, ha, h⟩)
    · exact Or.inr ⟨-z, h, by simp⟩
    · exact Or.inl (by rw [← neg_inj.mp h]; exact ha)
  · rintro (h | ⟨a, ha, h⟩)
    · exact Or.inr ⟨z, h, rfl⟩
    · exact Or.inl (by rw [← h]; simpa using ha)

theorem sum_neg_reindex (hs : ∀ z ∉ S, p z = 0) (hsym : ∀ z, p z = p (-z)) (f : ℤ → ℝ) :
    ∑ z ∈ S, p z * f (-z) = ∑ z ∈ S, p z * f z := by
  classical
  set T : Finset ℤ := S ∪ S.image (fun z => -z) with hT
  have h1 : ∑ z ∈ S, p z * f (-z) = ∑ z ∈ T, p z * f (-z) := by
    refine Finset.sum_subset Finset.subset_union_left fun z _ hz => by rw [hs z hz]; simp
  have h2 : ∑ z ∈ S, p z * f z = ∑ z ∈ T, p z * f z := by
    refine Finset.sum_subset Finset.subset_union_left fun z _ hz => by rw [hs z hz]; simp
  rw [h1, h2]
  refine Finset.sum_equiv (Equiv.neg ℤ) ?_ ?_
  · intro z
    simp only [hT, Finset.mem_union, Finset.mem_image, Equiv.neg_apply]
    constructor
    · rintro (h | ⟨a, ha, rfl⟩)
      · exact Or.inr ⟨z, h, rfl⟩
      · exact Or.inl (by simpa using ha)
    · rintro (h | ⟨a, ha, h⟩)
      · exact Or.inr ⟨-z, h, by simp⟩
      · exact Or.inl (by rw [← neg_inj.mp h]; exact ha)
  · intro z _
    simp [← hsym]

theorem E_neg (hs : ∀ z ∉ S, p z = 0) (hsym : ∀ z, p z = p (-z)) (n : ℕ) :
    ∀ g : ℤ → ℝ, E S p n (fun m => g (-m)) = E S p n g := by
  induction n with
  | zero => intro g; simp [E]
  | succ n ih =>
    intro g
    rw [E_succ, E_succ]
    have h : ∀ z ∈ S, p z * E S p n (fun m => g (-(z + m))) =
        p z * E S p n (fun m => g (-z + m)) := by
      intro z _
      have := ih (fun m => g (-z + m))
      rw [← this]
      congr 2
      funext m; congr 1; ring
    rw [Finset.sum_congr rfl h]
    exact sum_neg_reindex hs hsym (fun z => E S p n (fun m => g (z + m)))


/-- The imbalance of the written statement (copied verbatim from the mission definitions). -/
noncomputable def imbalance (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) : ℝ :=
  ∑ f : Fin n → ↥S, (∏ i, p (f i)) *
    let z : ℤ := ∑ i, (f i : ℤ)
    if 0 < z then 1 else if z < 0 then -1 else 0

/-- Sign of an integer as a real number. -/
def sgnZ (z : ℤ) : ℝ := if 0 < z then 1 else if z < 0 then -1 else 0

theorem imbalance_eq_E (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) :
    imbalance S p n = E S p n sgnZ := rfl

theorem sgnZ_neg (z : ℤ) : sgnZ (-z) = - sgnZ z := by
  unfold sgnZ
  rcases lt_trichotomy z 0 with h | h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le]

/-- A symmetric law has vanishing imbalance for every roll count. -/
theorem imbalance_eq_zero_of_symm (hs : ∀ z ∉ S, p z = 0) (hsym : ∀ z, p z = p (-z)) (n : ℕ) :
    imbalance S p n = 0 := by
  have h := E_neg hs hsym n sgnZ
  have h2 : E S p n (fun m => sgnZ (-m)) = - E S p n sgnZ := by
    have := E_const_mul (S := S) (p := p) n (-1) sgnZ
    rw [← neg_one_mul, ← this]
    congr 1; funext m; rw [sgnZ_neg]; ring
  rw [imbalance_eq_E]; linarith

theorem sgnZ_ge (l : ℝ) (hl : 0 < l) (m : ℤ) : 1 - 2 * Real.exp (-l * m) ≤ sgnZ m := by
  unfold sgnZ
  rcases lt_trichotomy m 0 with h | h | h
  · have : 1 ≤ Real.exp (-l * m) := by
      apply Real.one_le_exp
      have : (m : ℝ) < 0 := by exact_mod_cast h
      nlinarith
    simp only [neg_mul] at this ⊢
    simp [h, not_lt.mpr h.le]; linarith
  · subst h; simp
  · have : 0 ≤ Real.exp (-l * m) := (Real.exp_pos _).le
    simp only [neg_mul] at this ⊢
    simp [h]; linarith

theorem imbalance_ge (hn : ∀ z, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1) {l : ℝ} (hl : 0 < l) (n : ℕ) :
    1 - 2 * mgf S p (-l) ^ n ≤ imbalance S p n := by
  have h1 : E S p n (fun m => 1 + (-2) * Real.exp (-l * m)) = 1 + (-2) * mgf S p (-l) ^ n := by
    rw [E_add, E_const hsum, E_const_mul, E_exp]
  have h2 := E_mono (S := S) (p := p) hn n
    (g := fun m => 1 + (-2) * Real.exp (-l * m)) (h := sgnZ)
    (fun m => by have := sgnZ_ge l hl m; linarith)
  rw [h1] at h2
  rw [imbalance_eq_E]; linarith

theorem mgf_nonneg (hn : ∀ z, 0 ≤ p z) (u : ℝ) : 0 ≤ mgf S p u :=
  Finset.sum_nonneg fun z _ => mul_nonneg (hn z) (Real.exp_pos _).le

theorem mgf_zero (hsum : ∑ z ∈ S, p z = 1) : mgf S p 0 = 1 := by simp [mgf, hsum]

theorem hasDerivAt_mgf : HasDerivAt (mgf S p) (∑ z ∈ S, z * p z) 0 := by
  have : ∀ z ∈ S, HasDerivAt (fun u : ℝ => p z * Real.exp (u * z)) (z * p z) 0 := by
    intro z _
    have h := ((hasDerivAt_id (0:ℝ)).mul_const (z:ℝ)).exp.const_mul (p z)
    exact h.congr_deriv (by simp; ring)
  exact (HasDerivAt.fun_sum this).congr_deriv (by simp)

theorem exists_lt_one_of_deriv_neg {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) (h0 : f 0 = 1)
    (hd : d < 0) : ∃ t : ℝ, 0 < t ∧ f t < 1 := by
  have h1 := h.tendsto_slope_zero_right
  have h2 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), t⁻¹ • (f (0 + t) - f 0) < 0 :=
    h1.eventually (gt_mem_nhds hd)
  have h3 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht0⟩ := (h2.and h3).exists
  refine ⟨t, ht0, ?_⟩
  simp only [zero_add, smul_eq_mul, h0] at ht
  have : f t - 1 < 0 := by
    by_contra hc; push Not at hc
    have := mul_nonneg (inv_nonneg.mpr ht0.le) hc; linarith
  linarith


theorem eventually_imbalance_pos (hn : ∀ z, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1)
    (hμ : 0 < ∑ z ∈ S, z * p z) : ∀ᶠ n in Filter.atTop, 0 < imbalance S p n := by
  have hd : HasDerivAt (fun t => mgf S p (-t)) (-(∑ z ∈ S, z * p z)) 0 := by
    have h0 : HasDerivAt (mgf S p) (∑ z ∈ S, z * p z) (-(0:ℝ)) := by
      simpa using hasDerivAt_mgf (S := S) (p := p)
    exact (h0.comp (0:ℝ) (hasDerivAt_neg (0:ℝ))).congr_deriv (by simp)
  obtain ⟨t, ht, hlt⟩ := exists_lt_one_of_deriv_neg hd (by simpa using mgf_zero hsum)
    (by linarith)
  have hF0 := mgf_nonneg hn (S := S) (-t)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hF0 hlt
  have hev : ∀ᶠ n in Filter.atTop, mgf S p (-t) ^ n < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hev] with n hn'
  have := imbalance_ge hn hsum ht n
  linarith

theorem sgnZ_le (l : ℝ) (hl : 0 < l) (m : ℤ) : sgnZ m ≤ -1 + 2 * Real.exp (l * m) := by
  unfold sgnZ
  rcases lt_trichotomy m 0 with h | h | h
  · have : 0 ≤ Real.exp (l * m) := (Real.exp_pos _).le
    simp [h, not_lt.mpr h.le]; linarith
  · subst h; simp
  · have : 1 ≤ Real.exp (l * m) := by
      apply Real.one_le_exp
      have : (0:ℝ) < m := by exact_mod_cast h
      nlinarith
    simp [h]; linarith

theorem imbalance_le (hn : ∀ z, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1) {l : ℝ} (hl : 0 < l) (n : ℕ) :
    imbalance S p n ≤ -1 + 2 * mgf S p l ^ n := by
  have h1 : E S p n (fun m => -1 + 2 * Real.exp (l * m)) = -1 + 2 * mgf S p l ^ n := by
    rw [E_add, E_const hsum, E_const_mul, E_exp]
  have h2 := E_mono (S := S) (p := p) hn n
    (g := sgnZ) (h := fun m => -1 + 2 * Real.exp (l * m))
    (fun m => sgnZ_le l hl m)
  rw [h1] at h2
  rw [imbalance_eq_E]; linarith

theorem eventually_imbalance_neg (hn : ∀ z, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1)
    (hμ : ∑ z ∈ S, z * p z < 0) : ∀ᶠ n in Filter.atTop, imbalance S p n < 0 := by
  obtain ⟨t, ht, hlt⟩ := exists_lt_one_of_deriv_neg (hasDerivAt_mgf (S := S) (p := p))
    (mgf_zero hsum) hμ
  have hF0 := mgf_nonneg hn (S := S) t
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hF0 hlt
  have hev : ∀ᶠ n in Filter.atTop, mgf S p t ^ n < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hev] with n hn'
  have := imbalance_le hn hsum ht n
  linarith

/-- Vanishing exponential polynomial with integer frequencies has vanishing coefficients. -/
theorem coeff_eq_zero_of_exp_sum (T : Finset ℤ) (c : ℤ → ℝ)
    (h : ∀ u : ℝ, ∑ z ∈ T, c z * Real.exp (u * z) = 0) : ∀ z ∈ T, c z = 0 := by
  by_contra hcon
  push Not at hcon
  set T' := T.filter (fun z => c z ≠ 0) with hT'
  have hne : T'.Nonempty := by
    obtain ⟨z, hz, hz0⟩ := hcon
    exact ⟨z, by simp [hT', hz, hz0]⟩
  set M := T'.max' hne with hM
  have hMmem : M ∈ T' := Finset.max'_mem _ _
  have hM0 : c M ≠ 0 := (Finset.mem_filter.mp hMmem).2
  have hMT : M ∈ T := (Finset.mem_filter.mp hMmem).1
  have hzero : ∀ z ∈ T, M < z → c z = 0 := by
    intro z hz hlt
    by_contra hc
    have : z ∈ T' := by simp [hT', hz, hc]
    have := Finset.le_max' T' z this
    omega
  have hlim : Filter.Tendsto (fun u : ℝ => ∑ z ∈ T, c z * Real.exp (u * ((z:ℝ) - M)))
      Filter.atTop (nhds (c M)) := by
    have : c M = ∑ z ∈ T, (if z = M then c M else 0) := by simp [hMT]
    rw [this]
    refine tendsto_finsetSum _ fun z hz => ?_
    by_cases hzM : z = M
    · subst hzM; simp
    · rcases lt_or_gt_of_ne hzM with hlt | hgt
      · simp only [hzM, ite_false]
        have hneg : ((z:ℝ) - M) < 0 := by
          have : (z:ℝ) < M := by exact_mod_cast hlt
          linarith
        have h1 : Filter.Tendsto (fun u : ℝ => u * ((z:ℝ) - M)) Filter.atTop Filter.atBot :=
          Filter.Tendsto.atTop_mul_const_of_neg hneg Filter.tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (c z)
      · simp [hzM, hzero z hz hgt]
  have hzero' : ∀ u : ℝ, ∑ z ∈ T, c z * Real.exp (u * ((z:ℝ) - M)) = 0 := by
    intro u
    have : ∑ z ∈ T, c z * Real.exp (u * ((z:ℝ) - M)) =
        Real.exp (-(u * M)) * ∑ z ∈ T, c z * Real.exp (u * z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [this, h u, mul_zero]
  have hf : (fun u : ℝ => ∑ z ∈ T, c z * Real.exp (u * ((z:ℝ) - M))) = fun _ => 0 := funext hzero'
  rw [hf] at hlim
  exact hM0 (tendsto_nhds_unique hlim tendsto_const_nhds)

theorem symm_of_mgf_even (hs : ∀ z ∉ S, p z = 0) (h : ∀ u, mgf S p u = mgf S p (-u)) :
    ∀ z, p z = p (-z) := by
  classical
  set T : Finset ℤ := S ∪ S.image (fun z => -z) with hT
  have hsub : ∀ f : ℤ → ℝ, ∑ z ∈ S, p z * f z = ∑ z ∈ T, p z * f z := fun f =>
    Finset.sum_subset Finset.subset_union_left fun z _ hz => by rw [hs z hz]; simp
  have key : ∀ u : ℝ, ∑ z ∈ T, (p z - p (-z)) * Real.exp (u * z) = 0 := by
    intro u
    have e1 := hsub (fun z => Real.exp (u * z))
    have e3 := hsub (fun z => Real.exp (-u * z))
    have h' := h u
    unfold mgf at h'
    simp only [sub_mul, Finset.sum_sub_distrib]
    have e4 : ∑ z ∈ T, p (-z) * Real.exp (u * z) = ∑ z ∈ T, p z * Real.exp (-u * z) := by
      have := sum_neg_T T (mem_symmHull S) (fun z => p (-z) * Real.exp (u * z))
      rw [← this]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [neg_neg, Int.cast_neg]
      ring_nf
    rw [e4, ← e1, ← e3]; linarith
  intro z
  by_cases hz : z ∈ T
  · exact sub_eq_zero.mp (coeff_eq_zero_of_exp_sum T (fun z => p z - p (-z)) key z hz)
  · have h1 : p z = 0 := hs z fun h => hz (Finset.mem_union_left _ h)
    have h2 : p (-z) = 0 := hs (-z) fun h' => hz (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨-z, h', by simp⟩))
    rw [h1, h2]


theorem finite_zeros_of_eventually_ne
    (h : ∀ᶠ n in Filter.atTop, imbalance S p n ≠ 0) :
    {n : ℕ | 0 < n ∧ imbalance S p n = 0}.Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  refine (Set.finite_lt_nat N).subset fun n hn => ?_
  by_contra hc
  exact hN n (not_lt.mp hc) hn.2

/-- The analytic theorem of `ties.md` (proved as `hardStep`): a mean-zero, nonsymmetric bounded integer law
has eventually nonvanishing imbalance. -/
def HardStep : Prop :=
  ∀ (S : Finset ℤ) (p : ℤ → ℝ), (∀ z, 0 ≤ p z) → (∀ z ∉ S, p z = 0) → ∑ z ∈ S, p z = 1 →
    ∑ z ∈ S, z * p z = 0 → (∃ z, p z ≠ p (-z)) →
    ∀ᶠ n in Filter.atTop, imbalance S p n ≠ 0

/-- The mission statement, assuming the hard step. -/
theorem infinite_ties_of_hardStep (H : HardStep) (S : Finset ℤ) (p : ℤ → ℝ)
    (hn : ∀ z, 0 ≤ p z) (hs : ∀ z ∉ S, p z = 0) (ht : ∑ z ∈ S, p z = 1)
    (hi : {n : ℕ | 0 < n ∧ imbalance S p n = 0}.Infinite) :
    (∀ z, p z = p (-z)) ∧ ∀ n : ℕ, 0 < n → imbalance S p n = 0 := by
  have hsymm : ∀ z, p z = p (-z) := by
    by_contra hc
    push Not at hc
    rcases lt_trichotomy (∑ z ∈ S, z * p z) 0 with hμ | hμ | hμ
    · exact hi (finite_zeros_of_eventually_ne
        ((eventually_imbalance_neg hn ht hμ).mono fun n h => h.ne))
    · exact hi (finite_zeros_of_eventually_ne (H S p hn hs ht hμ hc))
    · exact hi (finite_zeros_of_eventually_ne
        ((eventually_imbalance_pos hn ht hμ).mono fun n h => h.ne'))
  exact ⟨hsymm, fun n _ => imbalance_eq_zero_of_symm hs hsymm n⟩

end

end JeffriesDiceTournaments.Ties
end SolTiesFile4

section SolTiesFile5

/-!
# Jeffries dice ties: exact real-variable formula for the imbalance

Namespace `JeffriesDiceTournaments.Ties`. `Tt m θ` is the trigonometric polynomial equal to
`sin (m θ) cot (θ/2)` for `sin (θ/2) ≠ 0` (`Tt_eq`); `∫_0^π Tt m = π` for `m ≥ 1`
(`integral_Tt`). `imbalance_eq_integral` gives `imbalance S p n = (1/π) ∫_0^π E[Z(S_n,θ)] dθ`, and
`E_Z_eq` rewrites the integrand as `cot (θ/2) · 𝔼 sin (S_n θ)`. This is the first step of the
principal-value formula of `ties.md` (no folding is needed, since `S_n` is integer valued).
The asymptotic analysis is in the later `Ties*.lean` modules; `HardStep` is `hardStep` in `TiesHardStep.lean`.
-/

namespace JeffriesDiceTournaments.Ties

/-- Trigonometric polynomial equal to `sin (m θ) * cot (θ / 2)` for `θ ∈ (0, 2π)`. -/
noncomputable def Tt : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, θ => Tt m θ + Real.cos (m * θ) + Real.cos ((m + 1) * θ)

theorem Tt_eq (m : ℕ) (θ : ℝ) (h : Real.sin (θ / 2) ≠ 0) :
    Real.sin (m * θ) * (Real.cos (θ / 2) / Real.sin (θ / 2)) = Tt m θ := by
  induction m with
  | zero => simp [Tt]
  | succ m ih =>
    rw [Tt, ← ih]
    have e1 : ((m + 1 : ℕ) : ℝ) * θ = m * θ + θ := by push_cast; ring
    have e2 : θ = 2 * (θ / 2) := by ring
    set x := θ / 2 with hx
    have hθ : θ = 2 * x := e2
    rw [e1, Real.sin_add]
    have e3 : ((m : ℝ) + 1) * θ = m * θ + θ := by ring
    rw [e3, Real.cos_add]
    have s2 : Real.sin θ = 2 * Real.sin x * Real.cos x := by rw [hθ, Real.sin_two_mul]
    have c2 : Real.cos θ = 2 * Real.cos x ^ 2 - 1 := by rw [hθ, Real.cos_two_mul]
    rw [s2, c2]
    field_simp
    have := Real.sin_sq_add_cos_sq x
    linear_combination (2 * Real.sin (m * θ) * Real.cos x) * this

theorem integral_cos_nat (j : ℕ) (hj : 1 ≤ j) :
    ∫ θ in (0:ℝ)..Real.pi, Real.cos (j * θ) = 0 := by
  have hj' : (j : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hj']
  simp [integral_cos, Real.sin_nat_mul_pi]

theorem integral_Tt (m : ℕ) (hm : 1 ≤ m) : ∫ θ in (0:ℝ)..Real.pi, Tt m θ = Real.pi := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h : (fun θ : ℝ => Tt 1 θ) = fun θ => 1 + Real.cos θ := by
      funext θ; simp [Tt]
    simp only [h]
    rw [intervalIntegral.integral_add (by simp) (by simp)]
    simp
  | succ m hm ih =>
    have h : (fun θ : ℝ => Tt (m+1) θ) =
        fun θ => Tt m θ + Real.cos (m * θ) + Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
      funext θ; simp [Tt]
    have hc : ∀ j : ℕ, Continuous (fun θ : ℝ => Real.cos (j * θ)) := fun j => by fun_prop
    have ht : ∀ k : ℕ, Continuous (fun θ : ℝ => Tt k θ) := by
      intro k; induction k with
      | zero => simp [Tt]; fun_prop
      | succ k ih => simp only [Tt]; have := hc k; have := hc (k+1); fun_prop
    rw [h, intervalIntegral.integral_add, intervalIntegral.integral_add, ih,
      integral_cos_nat m hm, integral_cos_nat (m+1) (by omega)]
    · simp
    all_goals first
      | exact (ht _).intervalIntegrable _ _
      | exact (hc _).intervalIntegrable _ _
      | exact ((ht _).add (hc _)).intervalIntegrable _ _


/-- `Z z θ = sin (z θ) cot (θ / 2)` as a trigonometric polynomial, for every integer `z`. -/
noncomputable def Z (z : ℤ) (θ : ℝ) : ℝ := if 0 ≤ z then Tt z.toNat θ else - Tt (-z).toNat θ

theorem continuous_Tt (k : ℕ) : Continuous (fun θ : ℝ => Tt k θ) := by
  induction k with
  | zero => simp [Tt]; fun_prop
  | succ k ih =>
    simp only [Tt]
    have h1 : Continuous (fun θ : ℝ => Real.cos (k * θ)) := by fun_prop
    have h2 : Continuous (fun θ : ℝ => Real.cos (((k:ℝ) + 1) * θ)) := by fun_prop
    fun_prop

theorem continuous_Z (z : ℤ) : Continuous (Z z) := by
  unfold Z; split_ifs
  · exact continuous_Tt _
  · exact (continuous_Tt _).neg

theorem integral_Z (z : ℤ) : ∫ θ in (0:ℝ)..Real.pi, Z z θ = Real.pi * sgnZ z := by
  unfold Z sgnZ
  rcases lt_trichotomy z 0 with h | h | h
  · have h1 : ¬ (0 ≤ z) := not_le.mpr h
    have h2 : (1:ℕ) ≤ (-z).toNat := by omega
    simp only [h1, ite_false, intervalIntegral.integral_neg, integral_Tt _ h2]
    simp [h, not_lt.mpr h.le]
  · subst h; simp [Tt]
  · have h2 : (1:ℕ) ≤ z.toNat := by omega
    simp [h, h.le, integral_Tt _ h2]

theorem Z_eq (z : ℤ) (θ : ℝ) (h : Real.sin (θ / 2) ≠ 0) :
    Z z θ = Real.sin (z * θ) * (Real.cos (θ / 2) / Real.sin (θ / 2)) := by
  unfold Z
  split_ifs with hz
  · rw [← Tt_eq _ _ h]
    have : ((z.toNat : ℕ) : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hz
    rw [this]
  · rw [← Tt_eq _ _ h]
    have : (((-z).toNat : ℕ) : ℝ) = -z := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -z)
    rw [this]
    have : Real.sin (-(z:ℝ) * θ) = - Real.sin (z * θ) := by rw [← Real.sin_neg]; ring_nf
    rw [this]; ring

/-- Exact real-variable formula for the imbalance (step (b) of the plan):
`imbalance = (1/π) ∫_0^π E[Z(S_n, θ)] dθ`. -/
theorem imbalance_eq_integral (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) :
    imbalance S p n = (1 / Real.pi) * ∫ θ in (0:ℝ)..Real.pi, E S p n (fun m => Z m θ) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : ∀ m : ℤ, sgnZ m = (1 / Real.pi) * ∫ θ in (0:ℝ)..Real.pi, Z m θ := by
    intro m; rw [integral_Z]; field_simp
  rw [imbalance_eq_E]
  unfold E
  simp only [h1]
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [intervalIntegral.integral_const_mul]; ring
  · intro f _
    exact ((continuous_const.mul (continuous_Z _))).intervalIntegrable _ _

/-- The form with the cotangent kernel, valid for `θ` with `sin (θ/2) ≠ 0`. -/
theorem E_Z_eq (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) (θ : ℝ) (h : Real.sin (θ / 2) ≠ 0) :
    E S p n (fun m => Z m θ) =
      (Real.cos (θ / 2) / Real.sin (θ / 2)) * E S p n (fun m => Real.sin (m * θ)) := by
  unfold E
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  beta_reduce
  rw [Z_eq _ _ h]; ring

end JeffriesDiceTournaments.Ties
end SolTiesFile5

section SolTiesFile6

/-!
# Jeffries dice ties: characteristic function and the tail estimate

Namespace `JeffriesDiceTournaments.Ties`.
* `Ec`, `Ec_succ`, `Ec_exp`: complex expectation; `Ec S p n (e^{i θ m}) = phi S p θ ^ n`.
* `E_sin_eq_im`: `E S p n (sin (m θ)) = Im (phi S p θ ^ n)`, so with `E_Z_eq` the imbalance is
  `(1/π) ∫_0^π cot (θ/2) Im φ(θ)^n dθ`.
* `norm_phi_le_one`, `norm_phi_lt_one`: `‖φ‖ ≤ 1`, with strict inequality when two support phases
  differ.
* `exists_phi_bound`: a uniform `ρ < 1` on `[δ, π]` when every `θ` there separates two phases.
* `Aperiodic` (gcd of support differences is 1) and `sep_of_aperiodic`: every `θ ∈ (0, 2π)`
  separates two phases. Hence the tail of the integral is `O(ρ^n)` in the aperiodic case.
The periodic (lattice span `> 1`) case and the local analysis near `θ = 0` are handled in `TiesPeriodic.lean`, `TiesGen.lean` and the later modules.
-/

namespace JeffriesDiceTournaments.Ties

section
variable {S : Finset ℤ} {p : ℤ → ℝ}

/-- Complex-valued expectation `𝔼 g(S_n)`. -/
noncomputable def Ec (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) (g : ℤ → ℂ) : ℂ :=
  ∑ f : Fin n → ↥S, ((∏ i, p (f i) : ℝ) : ℂ) * g (∑ i, (f i : ℤ))

theorem Ec_succ (n : ℕ) (g : ℤ → ℂ) :
    Ec S p (n + 1) g = ∑ z ∈ S, (p z : ℂ) * Ec S p n (fun m => g (z + m)) := by
  unfold Ec
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ↥S)).sum_comp, Fintype.sum_prod_type]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [Fin.consEquiv, Fin.prod_univ_succ, Fin.sum_univ_succ, mul_assoc]

/-- Characteristic function `φ(θ) = 𝔼 e^{i θ X}`. -/
noncomputable def phi (S : Finset ℤ) (p : ℤ → ℝ) (θ : ℝ) : ℂ :=
  ∑ z ∈ S, (p z : ℂ) * Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I)

theorem Ec_exp (θ : ℝ) (n : ℕ) :
    Ec S p n (fun m => Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I)) = phi S p θ ^ n := by
  induction n with
  | zero => simp [Ec]
  | succ n ih =>
    rw [Ec_succ]
    have h : ∀ z ∈ S, (p z : ℂ) * Ec S p n (fun m => Complex.exp ((((z + m : ℤ) : ℝ) * θ : ℝ) *
        Complex.I)) = ((p z : ℂ) * Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I)) * phi S p θ ^ n := by
      intro z _
      have : (fun m : ℤ => Complex.exp ((((z + m : ℤ) : ℝ) * θ : ℝ) * Complex.I)) =
          fun m : ℤ => Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I) *
            Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I) := by
        funext m; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]
      have hmul : ∀ (c : ℂ) (g : ℤ → ℂ), Ec S p n (fun m => c * g m) = c * Ec S p n g := by
        intro c g; unfold Ec; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [hmul, ih]; ring
    rw [Finset.sum_congr rfl h, ← Finset.sum_mul, pow_succ, mul_comm]
    rfl

theorem Ec_im (n : ℕ) (g : ℤ → ℂ) : (Ec S p n g).im = E S p n (fun m => (g m).im) := by
  unfold Ec E
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Complex.im_ofReal_mul]

theorem E_sin_eq_im (n : ℕ) (θ : ℝ) :
    E S p n (fun m => Real.sin (m * θ)) = (phi S p θ ^ n).im := by
  rw [← Ec_exp, Ec_im]
  refine congrArg (E S p n) (funext fun m => ?_)
  exact (Complex.exp_ofReal_mul_I_im _).symm

theorem norm_phi_le_one (hn : ∀ z, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1) (θ : ℝ) :
    ‖phi S p θ‖ ≤ 1 := by
  unfold phi
  refine (norm_sum_le _ _).trans ?_
  have : ∀ z ∈ S, ‖(p z : ℂ) * Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I)‖ = p z := by
    intro z _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hn z)]
  rw [Finset.sum_congr rfl this, hsum]

theorem norm_phi_lt_one (hn : ∀ z, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1) (θ : ℝ)
    {z z' : ℤ} (hz : z ∈ S) (hz' : z' ∈ S) (hpz : p z ≠ 0) (hpz' : p z' ≠ 0)
    (hne : Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I) ≠
      Complex.exp (((z' : ℝ) * θ : ℝ) * Complex.I)) :
    ‖phi S p θ‖ < 1 := by
  unfold phi
  have := norm_sum_lt_of_strictConvexSpace (t := S) (w := p)
    (z := fun z => Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I)) (r := 1)
    (fun i _ => hn i) hsum hz hz' hne hpz hpz'
    (fun i _ => (Complex.norm_exp_ofReal_mul_I _).le)
  simpa [Complex.real_smul] using this


theorem continuous_phi : Continuous (phi S p) := by
  unfold phi; fun_prop

/-- Uniform bound on a compact `θ`-interval away from the points where all phases agree. -/
theorem exists_phi_bound (hn : ∀ z, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1) {δ : ℝ}
    (hδ : δ ≤ Real.pi)
    (hsep : ∀ θ ∈ Set.Icc δ Real.pi, ∃ z ∈ S, ∃ z' ∈ S, p z ≠ 0 ∧ p z' ≠ 0 ∧
      Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I) ≠ Complex.exp (((z' : ℝ) * θ : ℝ) * Complex.I)) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ θ ∈ Set.Icc δ Real.pi, ‖phi S p θ‖ ≤ ρ := by
  obtain ⟨θ0, hθ0, hmax⟩ := (isCompact_Icc (a := δ) (b := Real.pi)).exists_isMaxOn
    (Set.nonempty_Icc.mpr hδ) (continuous_phi (S := S) (p := p)).norm.continuousOn
  obtain ⟨z, hz, z', hz', h1, h2, h3⟩ := hsep θ0 hθ0
  exact ⟨‖phi S p θ0‖, norm_phi_lt_one hn hsum θ0 hz hz' h1 h2 h3, fun θ hθ => hmax hθ⟩

/-- Aperiodicity: the differences of support points have greatest common divisor `1`. -/
def Aperiodic (S : Finset ℤ) (p : ℤ → ℝ) : Prop :=
  ∀ d : ℤ, (∀ z ∈ S, p z ≠ 0 → ∀ z' ∈ S, p z' ≠ 0 → d ∣ z - z') → IsUnit d

theorem sep_of_aperiodic (hsum : ∑ z ∈ S, p z = 1) (hap : Aperiodic S p)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) :
    ∃ z ∈ S, ∃ z' ∈ S, p z ≠ 0 ∧ p z' ≠ 0 ∧
      Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I) ≠ Complex.exp (((z' : ℝ) * θ : ℝ) * Complex.I) := by
  classical
  by_contra hcon
  push Not at hcon
  set T := S.filter (fun z => p z ≠ 0) with hT
  have hTne : T.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have : ∑ z ∈ S, p z = 0 := Finset.sum_eq_zero fun z hz => by
      by_contra hpz
      have : z ∈ T := by simp [hT, hz, hpz]
      simp [hE] at this
    linarith
  obtain ⟨z0, hz0⟩ := hTne
  have hz0' := Finset.mem_filter.mp hz0
  have hper : ∀ z ∈ T, ∃ k : ℤ, ((z : ℝ) - z0) * θ = k * (2 * Real.pi) := by
    intro z hz
    have hz' := Finset.mem_filter.mp hz
    have := hcon z hz'.1 z0 hz0'.1 hz'.2 hz0'.2
    have hexp : Complex.exp ((((z:ℝ) - z0) * θ : ℝ) * Complex.I) = 1 := by
      have e : (((z:ℝ) - z0) * θ : ℝ) * Complex.I =
          (((z:ℝ) * θ : ℝ) * Complex.I) - (((z0:ℝ) * θ : ℝ) * Complex.I) := by push_cast; ring
      rw [e, Complex.exp_sub, this, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simpa using this
  choose! k hk using hper
  obtain ⟨c, hc⟩ := Finset.gcd_eq_sum_mul T (fun z => z - z0)
  set g := T.gcd (fun z => z - z0) with hg
  have hgd : ∀ z ∈ T, g ∣ z - z0 := fun z hz => Finset.gcd_dvd hz
  have hunit : IsUnit g := hap g fun z hz hpz z' hz' hpz' => by
    have a := hgd z (by simp [hT, hz, hpz])
    have b := hgd z' (by simp [hT, hz', hpz'])
    have := dvd_sub a b
    simpa using this
  have hgθ : (g : ℝ) * θ = ((∑ z ∈ T, c z * k z : ℤ) : ℝ) * (2 * Real.pi) := by
    have : (g : ℝ) = ∑ z ∈ T, (((z:ℝ) - z0) * c z) := by
      rw [hc]; push_cast; rfl
    rw [this, Finset.sum_mul]; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [mul_assoc, mul_comm (c z : ℝ) θ, ← mul_assoc, hk z hz]; ring
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (g : ℝ) * θ = m * (2 * Real.pi) := ⟨_, hgθ⟩
  have hpi := Real.pi_pos
  rcases Int.isUnit_iff.mp hunit with hg1 | hg1
  · rw [hg1] at hm
    simp only [Int.cast_one, one_mul] at hm
    have a : (0:ℝ) < m := by nlinarith
    have b : (m:ℝ) < 1 := by nlinarith
    have a' : 0 < m := by exact_mod_cast a
    have b' : m < 1 := by exact_mod_cast b
    omega
  · rw [hg1] at hm
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hm
    have a : (0:ℝ) < -m := by nlinarith
    have b : -(m:ℝ) < 1 := by nlinarith
    have a' : 0 < -m := by exact_mod_cast a
    have b' : -m < 1 := by exact_mod_cast b
    omega

end
end JeffriesDiceTournaments.Ties
end SolTiesFile6

section SolTiesFile7

/-!
# Jeffries dice ties: the analytic coordinate `F = 1 + w²`

`Fcx R q μ u = ∑ q_y e^{(y-μ)u}` (centered moment generating function, complex argument).
`coordinate_for_law`: if `∑ q = 1`, the mean is `μ` and the variance `σ² > 0`, there are functions
`w, s : ℂ → ℂ`, analytic at `0`, with `w 0 = s 0 = 0`, `deriv w 0 = √(σ²/2)`, `F = 1 + w²` everywhere,
`w ∘ s = id` and `s ∘ w = id` near `0` (so `F (s v) = 1 + v²`), and both commute with complex
conjugation near `0` (real Taylor coefficients). Built from `exists_g` (`F = 1 + u² g`),
`wco g u = u √(g u)` and Mathlib's analytic local inverse.
-/

open Complex Filter Topology

namespace JeffriesDiceTournaments.Ties


/-- `F = 1 + u² g` with `g` analytic. -/
theorem exists_g {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 = 1) (h1 : deriv F 0 = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ u, F u = 1 + u ^ 2 * g u := by
  have hA : AnalyticAt ℂ F 0 := (hF.analyticAt 0)
  obtain ⟨p, hp⟩ := hA
  have hp1 := hp.has_fpower_series_dslope_fslope
  have hp2 := hp1.has_fpower_series_dslope_fslope
  refine ⟨dslope (dslope F 0) 0, hp2.analyticAt, fun u => ?_⟩
  have e1 : dslope F 0 0 = 0 := by
    rw [dslope_same]; exact h1
  have a := sub_smul_dslope F 0 u
  have b := sub_smul_dslope (dslope F 0) 0 u
  rw [e1] at b
  simp only [sub_zero, smul_eq_mul, h0] at a b
  linear_combination (-1) * a + (-u) * b

/-- The coordinate `w(u) = u √(g u)`. -/
noncomputable def wco (g : ℂ → ℂ) (u : ℂ) : ℂ := u * g u ^ ((2 : ℂ)⁻¹)

theorem wco_sq (g : ℂ → ℂ) (u : ℂ) : wco g u ^ 2 = u ^ 2 * g u := by
  unfold wco
  have h := Complex.cpow_nat_inv_pow (g u) (n := 2) (by norm_num)
  simp only [Nat.cast_ofNat] at h
  rw [mul_pow, h]

theorem analyticAt_wco {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {c : ℝ} (hc : 0 < c) (hg0 : g 0 = c) :
    AnalyticAt ℂ (wco g) 0 := by
  unfold wco
  refine analyticAt_id.mul (hg.cpow analyticAt_const ?_)
  rw [hg0]; exact Complex.ofReal_mem_slitPlane.mpr hc

theorem wco_zero (g : ℂ → ℂ) : wco g 0 = 0 := by simp [wco]

theorem deriv_wco {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {c : ℝ} (hc : 0 < c) (hg0 : g 0 = c) :
    deriv (wco g) 0 = ((Real.sqrt c : ℝ) : ℂ) := by
  have hh : AnalyticAt ℂ (fun u => g u ^ ((2 : ℂ)⁻¹)) 0 :=
    hg.cpow analyticAt_const (by rw [hg0]; exact Complex.ofReal_mem_slitPlane.mpr hc)
  have hd := (hasDerivAt_id (0:ℂ)).mul hh.differentiableAt.hasDerivAt
  have : deriv (wco g) 0 = 1 * g 0 ^ ((2 : ℂ)⁻¹) + 0 * deriv (fun u => g u ^ ((2 : ℂ)⁻¹)) 0 := by
    exact hd.deriv
  rw [this, hg0]
  have e : ((c:ℂ)) ^ ((2:ℂ)⁻¹) = ((Real.sqrt c : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hc.le]; norm_num
  rw [e]; ring

theorem exists_inverse {w : ℂ → ℂ} (hw : AnalyticAt ℂ w 0) (hw0 : w 0 = 0)
    (hw' : deriv w 0 ≠ 0) :
    ∃ s : ℂ → ℂ, AnalyticAt ℂ s 0 ∧ s 0 = 0 ∧ (∀ᶠ v in 𝓝 0, w (s v) = v) ∧
      (∀ᶠ u in 𝓝 0, s (w u) = u) := by
  have hs := hw.hasStrictDerivAt
  refine ⟨hs.localInverse _ _ _ hw', ?_, ?_, ?_, ?_⟩
  · have := hw.analyticAt_localInverse hw'
    rwa [hw0] at this
  · have : (hs.localInverse _ _ _ hw') (w 0) = 0 := HasStrictFDerivAt.localInverse_apply_image ..
    rwa [hw0] at this
  · have := HasStrictDerivAt.eventually_right_inverse hs hw'
    rwa [hw0] at this
  · have := HasStrictDerivAt.eventually_left_inverse hs hw'
    exact this

/-- Uniqueness of the local inverse among functions continuous at `0` vanishing there. -/
theorem inverse_unique {w s s' : ℂ → ℂ} (hl : ∀ᶠ u in 𝓝 (0:ℂ), s (w u) = u)
    (hs'0 : s' 0 = 0) (hc : ContinuousAt s' 0) (hr : ∀ᶠ v in 𝓝 (0:ℂ), w (s' v) = v) :
    ∀ᶠ v in 𝓝 (0:ℂ), s' v = s v := by
  have h1 : Tendsto s' (𝓝 0) (𝓝 0) := by simpa [hs'0] using hc.tendsto
  filter_upwards [hr, h1.eventually hl] with v hv hv2
  rw [← hv2, hv]

theorem wco_conj {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {c : ℝ} (hc : 0 < c) (hg0 : g 0 = c)
    (hreal : ∀ u, g ((starRingEnd ℂ) u) = (starRingEnd ℂ) (g u)) :
    ∀ᶠ u in 𝓝 (0:ℂ), wco g ((starRingEnd ℂ) u) = (starRingEnd ℂ) (wco g u) := by
  have hslit : ∀ᶠ u in 𝓝 (0:ℂ), g u ∈ Complex.slitPlane := by
    have : g 0 ∈ Complex.slitPlane := by rw [hg0]; exact Complex.ofReal_mem_slitPlane.mpr hc
    exact hg.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds this)
  filter_upwards [hslit] with u hu
  have harg := (Complex.mem_slitPlane_iff_arg.mp hu).1
  unfold wco
  rw [hreal, map_mul, Complex.conj_cpow _ _ harg]
  have : (starRingEnd ℂ) ((2:ℂ)⁻¹) = (2:ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
  rw [this]

theorem inverse_conj {w s : ℂ → ℂ} (hw : ∀ᶠ u in 𝓝 (0:ℂ), w ((starRingEnd ℂ) u) = (starRingEnd ℂ) (w u))
    (hsA : AnalyticAt ℂ s 0) (hs0 : s 0 = 0) (hr : ∀ᶠ v in 𝓝 (0:ℂ), w (s v) = v)
    (hl : ∀ᶠ u in 𝓝 (0:ℂ), s (w u) = u) :
    ∀ᶠ v in 𝓝 (0:ℂ), s ((starRingEnd ℂ) v) = (starRingEnd ℂ) (s v) := by
  set s' : ℂ → ℂ := fun v => (starRingEnd ℂ) (s ((starRingEnd ℂ) v)) with hs'
  have hcont : ContinuousAt s' 0 := by
    have h1 : ContinuousAt (fun v => s ((starRingEnd ℂ) v)) 0 := by
      have : ContinuousAt s ((starRingEnd ℂ) 0) := by simpa using hsA.continuousAt
      exact this.comp (Complex.continuous_conj.continuousAt)
    exact Complex.continuous_conj.continuousAt.comp h1
  have hc : Tendsto (starRingEnd ℂ) (𝓝 (0:ℂ)) (𝓝 0) := by
    simpa using Complex.continuous_conj.tendsto 0
  have hr' : ∀ᶠ v in 𝓝 (0:ℂ), w (s' v) = v := by
    have e1 : ∀ᶠ v in 𝓝 (0:ℂ), w (s ((starRingEnd ℂ) v)) = (starRingEnd ℂ) v := hc.eventually hr
    have e2 : ∀ᶠ v in 𝓝 (0:ℂ), w ((starRingEnd ℂ) (s ((starRingEnd ℂ) v))) =
        (starRingEnd ℂ) (w (s ((starRingEnd ℂ) v))) := by
      have hsc : Tendsto (fun v => s ((starRingEnd ℂ) v)) (𝓝 0) (𝓝 0) := by
        have := hsA.continuousAt.tendsto
        rw [hs0] at this
        exact this.comp hc
      exact hsc.eventually hw
    filter_upwards [e1, e2] with v h1 h2
    simp only [hs']
    rw [h2, h1]; simp
  have := inverse_unique hl (by simp [hs', hs0]) hcont hr'
  filter_upwards [this] with v hv
  simp only [hs'] at hv
  rw [← hv]; simp

theorem g_real {F g : ℂ → ℂ} (hFg : ∀ u, F u = 1 + u ^ 2 * g u)
    (hreal : ∀ u, F ((starRingEnd ℂ) u) = (starRingEnd ℂ) (F u)) {c : ℝ} (hg0 : g 0 = c) (u : ℂ) :
    g ((starRingEnd ℂ) u) = (starRingEnd ℂ) (g u) := by
  by_cases hu : u = 0
  · subst hu; simp [hg0]
  · have h := hreal u
    rw [hFg, hFg, map_add, map_mul, map_pow, map_one] at h
    have hu' : ((starRingEnd ℂ) u) ^ 2 ≠ 0 := pow_ne_zero _ (by simpa using hu)
    have := add_left_cancel h
    exact mul_left_cancel₀ hu' this

/-- The analytic coordinate `w` with `F = 1 + w²` and its local inverse `s`. -/
theorem exists_coordinate {F g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hFg : ∀ u, F u = 1 + u ^ 2 * g u)
    (hreal : ∀ u, F ((starRingEnd ℂ) u) = (starRingEnd ℂ) (F u)) {c : ℝ} (hc : 0 < c)
    (hg0 : g 0 = c) :
    ∃ w s : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ AnalyticAt ℂ s 0 ∧ w 0 = 0 ∧ s 0 = 0 ∧
      deriv w 0 = ((Real.sqrt c : ℝ) : ℂ) ∧ (∀ u, F u = 1 + w u ^ 2) ∧
      (∀ᶠ v in 𝓝 (0:ℂ), w (s v) = v) ∧ (∀ᶠ u in 𝓝 (0:ℂ), s (w u) = u) ∧
      (∀ᶠ v in 𝓝 (0:ℂ), F (s v) = 1 + v ^ 2) ∧
      (∀ᶠ u in 𝓝 (0:ℂ), w ((starRingEnd ℂ) u) = (starRingEnd ℂ) (w u)) ∧
      (∀ᶠ v in 𝓝 (0:ℂ), s ((starRingEnd ℂ) v) = (starRingEnd ℂ) (s v)) := by
  have hw := analyticAt_wco hg hc hg0
  have hd := deriv_wco hg hc hg0
  have hd0 : deriv (wco g) 0 ≠ 0 := by
    rw [hd]; exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  obtain ⟨s, hsA, hs0, hr, hl⟩ := exists_inverse hw (wco_zero g) hd0
  have hwc := wco_conj hg hc hg0 (g_real hFg hreal hg0)
  refine ⟨wco g, s, hw, hsA, wco_zero g, hs0, hd, fun u => ?_, hr, hl, ?_, hwc,
    inverse_conj hwc hsA hs0 hr hl⟩
  · rw [hFg, wco_sq]
  · filter_upwards [hr] with v hv
    rw [hFg, ← wco_sq, hv]



theorem g_zero_eq {F g : ℂ → ℂ} (hFg : ∀ u, F u = 1 + u ^ 2 * g u) (hg : AnalyticAt ℂ g 0) :
    deriv (deriv F) 0 = 2 * g 0 := by
  have hgd : ∀ᶠ u in 𝓝 (0:ℂ), DifferentiableAt ℂ g u := hg.eventually_analyticAt.mono fun u hu => hu.differentiableAt
  have hd1 : ∀ᶠ u in 𝓝 (0:ℂ), deriv F u = 2 * u * g u + u ^ 2 * deriv g u := by
    filter_upwards [hgd] with u hu
    have hF : F = fun u => 1 + u ^ 2 * g u := funext hFg
    rw [hF]
    have h1 : HasDerivAt (fun u : ℂ => u ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have := (h1.mul hu.hasDerivAt).const_add 1
    exact this.deriv
  have hg1 : AnalyticAt ℂ (deriv g) 0 := hg.deriv
  have hgg : DifferentiableAt ℂ g 0 := hg.differentiableAt
  have heq : deriv F =ᶠ[𝓝 0] fun u => 2 * u * g u + u ^ 2 * deriv g u := hd1
  rw [heq.deriv_eq]
  have ha : HasDerivAt (fun u : ℂ => 2 * u) 2 0 := by simpa using (hasDerivAt_id (0:ℂ)).const_mul 2
  have hb : HasDerivAt (fun u : ℂ => u ^ 2) (2 * 0) 0 := by simpa using hasDerivAt_pow 2 (0:ℂ)
  have h3 := (ha.mul hgg.hasDerivAt).add (hb.mul hg1.differentiableAt.hasDerivAt)
  have h4 : deriv (fun u => 2 * u * g u + u ^ 2 * deriv g u) 0 = _ := h3.deriv
  rw [h4]; simp

/-- The centered moment generating function `F(u) = ∑ q_y e^{(y-μ)u}` (complex argument). -/
noncomputable def Fcx (R : Finset ℤ) (q : ℤ → ℝ) (μ : ℝ) (u : ℂ) : ℂ :=
  ∑ y ∈ R, (q y : ℂ) * Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u)

section
variable (R : Finset ℤ) (q : ℤ → ℝ) (μ : ℝ)

theorem hasDerivAt_term (k : ℕ) (y : ℤ) (u : ℂ) :
    HasDerivAt (fun u : ℂ => (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ k *
        Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u))
      ((q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ (k + 1) *
        Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u)) u := by
  have h1 : HasDerivAt (fun u : ℂ => (((y:ℝ) - μ : ℝ) : ℂ) * u) (((y:ℝ) - μ : ℝ) : ℂ) u := by
    simpa using (hasDerivAt_id u).const_mul (((y:ℝ) - μ : ℝ) : ℂ)
  have h2 := (h1.cexp).const_mul ((q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ k)
  convert h2 using 1
  all_goals first | rfl | ring | simp

theorem hasDerivAt_Fcx_iter (k : ℕ) (u : ℂ) :
    HasDerivAt (fun u : ℂ => ∑ y ∈ R, (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ k *
        Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u))
      (∑ y ∈ R, (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ (k + 1) *
        Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u)) u :=
  HasDerivAt.fun_sum fun y _ => hasDerivAt_term q μ k y u

theorem deriv_Fcx_iter (k : ℕ) :
    deriv (fun u : ℂ => ∑ y ∈ R, (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ k *
        Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u)) =
      fun u => ∑ y ∈ R, (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ (k + 1) *
        Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u) :=
  funext fun u => (hasDerivAt_Fcx_iter R q μ k u).deriv

theorem Fcx_eq : Fcx R q μ = fun u => ∑ y ∈ R, (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ 0 *
        Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u) := by
  funext u; simp [Fcx]

theorem differentiable_Fcx : Differentiable ℂ (Fcx R q μ) := by
  intro u
  rw [Fcx_eq]
  exact (hasDerivAt_Fcx_iter R q μ 0 u).differentiableAt

theorem deriv_Fcx_zero : deriv (Fcx R q μ) 0 = ∑ y ∈ R, (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) := by
  rw [Fcx_eq, deriv_Fcx_iter]; simp

theorem deriv_deriv_Fcx_zero :
    deriv (deriv (Fcx R q μ)) 0 = ∑ y ∈ R, (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ 2 := by
  have : deriv (Fcx R q μ) = fun u => ∑ y ∈ R, (q y : ℂ) * (((y:ℝ) - μ : ℝ) : ℂ) ^ (0 + 1) *
        Complex.exp ((((y : ℝ) - μ : ℝ) : ℂ) * u) := by
    rw [Fcx_eq, deriv_Fcx_iter]
  rw [this, deriv_Fcx_iter]; simp

theorem Fcx_zero : Fcx R q μ 0 = ∑ y ∈ R, (q y : ℂ) := by simp [Fcx]

theorem Fcx_conj (u : ℂ) :
    Fcx R q μ ((starRingEnd ℂ) u) = (starRingEnd ℂ) (Fcx R q μ u) := by
  unfold Fcx
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]

end


/-- Coordinates `w, s` with `F = 1 + w²` for the centered moment generating function of a law
with unit mass, mean `μ` and positive variance. -/
theorem coordinate_for_law (R : Finset ℤ) (q : ℤ → ℝ) (μ : ℝ) (hsum : ∑ y ∈ R, q y = 1)
    (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0) (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) :
    ∃ w s : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ AnalyticAt ℂ s 0 ∧ w 0 = 0 ∧ s 0 = 0 ∧
      deriv w 0 = ((Real.sqrt ((∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) / 2) : ℝ) : ℂ) ∧
      (∀ u, Fcx R q μ u = 1 + w u ^ 2) ∧
      (∀ᶠ v in 𝓝 (0:ℂ), w (s v) = v) ∧ (∀ᶠ u in 𝓝 (0:ℂ), s (w u) = u) ∧
      (∀ᶠ v in 𝓝 (0:ℂ), Fcx R q μ (s v) = 1 + v ^ 2) ∧
      (∀ᶠ u in 𝓝 (0:ℂ), w ((starRingEnd ℂ) u) = (starRingEnd ℂ) (w u)) ∧
      (∀ᶠ v in 𝓝 (0:ℂ), s ((starRingEnd ℂ) v) = (starRingEnd ℂ) (s v)) := by
  have h0 : Fcx R q μ 0 = 1 := by rw [Fcx_zero]; exact_mod_cast hsum
  have h1 : deriv (Fcx R q μ) 0 = 0 := by
    rw [deriv_Fcx_zero]; exact_mod_cast hmean
  obtain ⟨g, hg, hFg⟩ := exists_g (differentiable_Fcx R q μ) h0 h1
  have h2 := g_zero_eq hFg hg
  rw [deriv_deriv_Fcx_zero] at h2
  set σ2 := ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2 with hσ
  have hg0 : g 0 = ((σ2 / 2 : ℝ) : ℂ) := by
    have : (2:ℂ) * g 0 = (σ2 : ℂ) := by
      rw [← h2]; simp only [hσ]; push_cast; refine Finset.sum_congr rfl fun y _ => ?_; ring
    push_cast; linear_combination this / 2
  exact exists_coordinate hg hFg (Fcx_conj R q μ) (by positivity) hg0

end JeffriesDiceTournaments.Ties
end SolTiesFile7

section SolTiesFile8

open Complex

namespace JeffriesDiceTournaments.Ties

/-- On the imaginary axis the kernel is the cotangent: `i * coth (iθ/2) = cot (θ/2)`. -/
theorem I_mul_Kc (θ : ℝ) (h : Real.sin (θ / 2) ≠ 0) :
    I * Kc ((θ : ℂ) * I) = ((Real.cos (θ / 2) / Real.sin (θ / 2) : ℝ) : ℂ) := by
  have hs : (Real.sin (θ / 2) : ℂ) ≠ 0 := by exact_mod_cast h
  have e : Complex.exp ((θ:ℂ) * I) = Complex.exp ((θ/2 : ℝ) * I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  set h1 := Complex.exp (((θ/2 : ℝ):ℂ) * I) with hh1
  have hc : h1 = (Real.cos (θ/2) : ℂ) + (Real.sin (θ/2) : ℂ) * I := by
    rw [hh1, Complex.exp_mul_I]; norm_cast
  have hh1ne : h1 ≠ 0 := Complex.exp_ne_zero _
  have hI : I ^ 2 = -1 := Complex.I_sq
  have hpy : (Real.sin (θ/2) : ℂ) ^ 2 + (Real.cos (θ/2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (θ/2)
  have hsq : h1 ^ 2 + 1 = 2 * h1 * (Real.cos (θ/2) : ℂ) := by
    rw [hc]; linear_combination (Real.sin (θ/2) : ℂ) ^ 2 * hI - hpy
  have hsq2 : h1 ^ 2 - 1 = 2 * h1 * ((Real.sin (θ/2) : ℂ) * I) := by
    rw [hc]; linear_combination (-(Real.sin (θ/2) : ℂ) ^ 2) * hI + hpy
  unfold Kc
  rw [e, hsq, hsq2]
  have hI0 : I ≠ 0 := Complex.I_ne_zero
  push_cast
  field_simp

/-- `phi` is the centered moment generating function on the imaginary axis. -/
theorem phi_eq_Fcx (S : Finset ℤ) (p : ℤ → ℝ) (θ : ℝ) :
    phi S p θ = Fcx S p 0 ((θ : ℂ) * I) := by
  unfold phi Fcx
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1; congr 1; push_cast; ring

end JeffriesDiceTournaments.Ties
end SolTiesFile8

section SolTiesFile9

open Complex

namespace JeffriesDiceTournaments.Ties

/-- Algebra of the change of variables `W = -i v`, `Γt(η) = iΓ(iη)`. -/
theorem integrand_algebra {K F v D w' : ℂ} {Γ : ℂ → ℂ} (n : ℕ) (hv : v ≠ 0)
    (hK : K * D = 2 / v + Γ v) (hD : D * w' = 1) (hF : F = 1 + v ^ 2) :
    I * K * F ^ n = (2 / (-I * v) + I * Γ (I * (-I * v))) * w' * (1 - (-I * v) ^ 2) ^ n := by
  have hI : I ^ 2 = -1 := Complex.I_sq
  have h1 : I * (-I * v) = v := by linear_combination (-v) * hI
  have h2 : 1 - (-I * v) ^ 2 = 1 + v ^ 2 := by linear_combination (-(v ^ 2)) * hI
  have h3 : 2 / (-I * v) = I * (2 / v) := by
    have hIv : (-I * v) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hv
    field_simp
    linear_combination (-1) * hI
  have hD0 : D ≠ 0 := by intro h; rw [h, zero_mul] at hD; exact zero_ne_one hD
  have hKw : K = (2 / v + Γ v) * w' := by
    have : K = K * (D * w') := by rw [hD, mul_one]
    rw [this, ← mul_assoc, hK]
  rw [h1, h2, h3, hF, hKw]
  ring

end JeffriesDiceTournaments.Ties
end SolTiesFile9

section SolTiesFile10

/-!
# Jeffries dice ties: the kernel in the coordinate

Pointwise identities for the substitution `v = w u` with local inverse `s`, along the
path `u = iθ`: `inverse_deriv_mul` (`s'(w u) w'(u) = 1`), `kernel_identity`
(`(K(s v) s'(v)) (w'(u) i) = K(iθ) i`), `hasDerivAt_path`.
-/

open Complex Filter Topology

namespace JeffriesDiceTournaments.Ties

/-- The chain-rule consequence of `s (w u) = u` near `u`: `s'(w u) * w'(u) = 1`. -/
theorem inverse_deriv_mul {w s : ℂ → ℂ} {u w' s' : ℂ} (hw : HasDerivAt w w' u)
    (hs : HasDerivAt s s' (w u)) (hinv : ∀ᶠ x in 𝓝 u, s (w x) = x) : s' * w' = 1 := by
  have h1 : HasDerivAt (s ∘ w) (w' * s') u := hs.scomp u hw
  have h2 : HasDerivAt (fun x : ℂ => x) 1 u := hasDerivAt_id u
  have h3 : HasDerivAt (s ∘ w) 1 u := h2.congr_of_eventuallyEq (by
    filter_upwards [hinv] with x hx using hx)
  rw [mul_comm]; exact h1.unique h3

/-- Pointwise kernel identity along the path `θ ↦ w (i θ)`:
`G(v(θ)) v'(θ) = K(iθ) · i` for `G v = K (s v) * s' v`. -/
theorem kernel_identity {w s : ℂ → ℂ} {K : ℂ → ℂ} {θ : ℝ} {w' s' : ℂ}
    (hw : HasDerivAt w w' (θ * I)) (hs : HasDerivAt s s' (w (θ * I)))
    (hinv : ∀ᶠ x in 𝓝 ((θ:ℂ) * I), s (w x) = x) (hinv0 : s (w (θ * I)) = θ * I) :
    (K (s (w (θ * I))) * s') * (w' * I) = K (θ * I) * I := by
  have := inverse_deriv_mul hw hs hinv
  rw [hinv0]
  linear_combination (K (θ * I) * I) * this

/-- Path derivative of `v(θ) = w (i θ)`. -/
theorem hasDerivAt_path {w : ℂ → ℂ} {w' : ℂ} {θ : ℝ} (hw : HasDerivAt w w' (θ * I)) :
    HasDerivAt (fun t : ℝ => w (t * I)) (w' * I) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
  exact (hw.scomp θ h1).congr_deriv (by rw [smul_eq_mul, mul_comm])

end JeffriesDiceTournaments.Ties
end SolTiesFile10

section SolTiesFile11

/-!
# Jeffries dice ties: the path `W θ = -i w (i θ)`

`Wp`, `hasDerivAt_Wp` (`W' θ = w'(iθ)`), `Wp_slope` (`W θ / θ → c` when `w'(0) = c`),
`Wp_tendsto_zero`, `Wp_arg_tendsto` (`arg W → 0`), `Wp_slit` (`W θ ∈ slitPlane` near `0+`).
-/

open Complex Filter Topology Set

namespace JeffriesDiceTournaments.Ties

/-- The path `W θ = -i w (i θ)`. -/
noncomputable def Wp (w : ℂ → ℂ) (θ : ℝ) : ℂ := -I * w (θ * I)

theorem hasDerivAt_Wp {w : ℂ → ℂ} {w' : ℂ} {θ : ℝ} (hw : HasDerivAt w w' (θ * I)) :
    HasDerivAt (Wp w) w' θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
  have h2 := (hw.scomp θ h1).const_mul (-I)
  refine h2.congr_deriv ?_
  rw [smul_eq_mul]; ring_nf; rw [Complex.I_sq]; ring

theorem Wp_slope {w : ℂ → ℂ} {c : ℝ} (hw0 : w 0 = 0) (hw : HasDerivAt w (c : ℂ) 0) :
    Tendsto (fun θ : ℝ => Wp w θ / θ) (𝓝[>] 0) (𝓝 (c:ℂ)) := by
  have h := hasDerivAt_Wp (w := w) (θ := 0) (by simpa using hw)
  have hs := h.tendsto_slope_zero_right
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have : Wp w 0 = 0 := by simp [Wp, hw0]
  simp only [zero_add, this, sub_zero, Complex.real_smul]
  push_cast; ring

/-- Properties of the path near `0+`. -/
theorem Wp_tendsto_zero {w : ℂ → ℂ} (hw0 : w 0 = 0) (hwc : ContinuousAt w 0) :
    Tendsto (Wp w) (𝓝[>] 0) (𝓝 0) := by
  have : ContinuousAt (Wp w) 0 := by
    unfold Wp
    exact continuousAt_const.mul (by
      have h1 : ContinuousAt (fun t : ℝ => (t : ℂ) * I) 0 := by fun_prop
      have := hwc.comp_of_eq h1 (by simp)
      exact this)
  have h0 : Wp w 0 = 0 := by simp [Wp, hw0]
  rw [← h0]
  exact this.tendsto.mono_left nhdsWithin_le_nhds

theorem Wp_arg_tendsto {w : ℂ → ℂ} {c : ℝ} (hc : 0 < c) (hw0 : w 0 = 0) (hw : HasDerivAt w (c : ℂ) 0) :
    Tendsto (fun θ => (Wp w θ).arg) (𝓝[>] 0) (𝓝 0) := by
  have hs := Wp_slope hw0 hw
  have hslit : (c:ℂ) ∈ slitPlane := Or.inl (by simpa using hc)
  have ha := (Complex.continuousAt_arg hslit).tendsto.comp hs
  have h0 : ((c:ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg hc.le
  rw [h0] at ha
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : (0:ℝ) < θ := hθ
  simp only [Function.comp]
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.arg_mul_real (inv_pos.mpr hθ')]

theorem Wp_slit {w : ℂ → ℂ} {c : ℝ} (hc : 0 < c) (hw0 : w 0 = 0) (hw : HasDerivAt w (c : ℂ) 0) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, Wp w θ ∈ slitPlane := by
  have hs := Wp_slope hw0 hw
  have hslit : (c:ℂ) ∈ slitPlane := Or.inl (by simpa using hc)
  have := hs.eventually (isOpen_slitPlane.mem_nhds hslit)
  filter_upwards [this, self_mem_nhdsWithin] with θ h1 hθ
  have hθ' : (0:ℝ) < θ := hθ
  have hθc : (θ:ℂ) ≠ 0 := by exact_mod_cast hθ'.ne'
  have e : Wp w θ = (θ:ℂ) * (Wp w θ / θ) := by field_simp
  rw [e]
  rcases h1 with h1 | h1
  · exact Or.inl (by rw [Complex.re_ofReal_mul]; exact mul_pos hθ' h1)
  · exact Or.inr (by rw [Complex.im_ofReal_mul]; exact mul_ne_zero hθ'.ne' h1)

end JeffriesDiceTournaments.Ties
end SolTiesFile11

section SolTiesFile12

open Complex Filter Topology Set

namespace JeffriesDiceTournaments.Ties

theorem pointwise_eventually (S : Finset ℤ) (p : ℤ → ℝ) {w s k Γ : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hwa : AnalyticAt ℂ w 0) (hsa : AnalyticAt ℂ s 0) (hw0 : w 0 = 0)
    (hwd : deriv w 0 = (c : ℂ))
    (hF : ∀ u, Fcx S p 0 u = 1 + w u ^ 2) (hsw : ∀ᶠ u in 𝓝 (0:ℂ), s (w u) = u)
    (hk : ∀ u : ℂ, u ≠ 0 → Complex.exp u ≠ 1 → Kc u = 2 / u + k u)
    (hpole : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → (2 / s v + k (s v)) * deriv s v = 2 / v + Γ v) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, Wp w θ ∈ slitPlane ∧ HasDerivAt (Wp w) (deriv w ((θ:ℂ) * I)) θ ∧
      ∀ n : ℕ, (Real.cos (θ / 2) / Real.sin (θ / 2)) * (phi S p θ ^ n).im =
        ((2 / Wp w θ + (fun z : ℂ => I * Γ (I * z)) (Wp w θ)) * deriv w ((θ:ℂ) * I) *
          (1 - Wp w θ ^ 2) ^ n).im := by
  have hu : Tendsto (fun θ : ℝ => (θ:ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun θ : ℝ => (θ:ℂ) * I) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hwcont : ContinuousAt w 0 := hwa.continuousAt
  have hv : Tendsto (fun θ : ℝ => w ((θ:ℂ) * I)) (𝓝[>] 0) (𝓝 0) := by
    have := hwcont.tendsto.comp hu
    rwa [hw0] at this
  have hwder : HasDerivAt w (c : ℂ) 0 := by
    have := hwa.differentiableAt.hasDerivAt; rwa [hwd] at this
  have hslit := Wp_slit hc hw0 hwder
  have e1 := hu.eventually hsw
  have e2 := hu.eventually hsw.eventually_nhds
  have e3 := hu.eventually hwa.eventually_analyticAt
  have e4 := hv.eventually hsa.eventually_analyticAt
  have e5 := hv.eventually hpole
  have e6 : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < 2 * Real.pi :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by positivity))
  filter_upwards [hslit, e1, e2, e3, e4, e5, e6, self_mem_nhdsWithin] with θ h1 h2 h3 h4 h5 h6 h7 h8
  have hθ : (0:ℝ) < θ := h8
  have hwd' : HasDerivAt w (deriv w ((θ:ℂ) * I)) ((θ:ℂ) * I) := h4.differentiableAt.hasDerivAt
  refine ⟨h1, hasDerivAt_Wp hwd', fun n => ?_⟩
  set v := w ((θ:ℂ) * I) with hvdef
  have hsd : HasDerivAt s (deriv s v) v := h5.differentiableAt.hasDerivAt
  have hD := inverse_deriv_mul hwd' hsd h3
  have hvne : v ≠ 0 := by
    have : Wp w θ ≠ 0 := slitPlane_ne_zero h1
    intro h0; apply this; simp [Wp, ← hvdef, h0]
  have hsin : Real.sin (θ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith)).ne'
  have hexp : Complex.exp ((θ:ℂ) * I) ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hθI : (θ:ℂ) = 2 * Real.pi * m := by
      exact mul_right_cancel₀ Complex.I_ne_zero (by rw [hm]; ring)
    have hθr : θ = 2 * Real.pi * m := by exact_mod_cast hθI
    have hm0 : (0:ℝ) < m := by
      by_contra hneg; push Not at hneg; nlinarith [Real.pi_pos]
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show (1:ℤ) ≤ m by exact_mod_cast hm0)
    nlinarith [Real.pi_pos]
  have hθne : (θ:ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hθ.ne') Complex.I_ne_zero
  have hK : Kc ((θ:ℂ) * I) = 2 / ((θ:ℂ) * I) + k ((θ:ℂ) * I) := hk _ hθne hexp
  have hpv := h6 hvne
  rw [h2] at hpv
  have hKD : Kc ((θ:ℂ) * I) * deriv s v = 2 / v + Γ v := by rw [hK, ← hpv]
  have halg := integrand_algebra (K := Kc ((θ:ℂ) * I)) (F := Fcx S p 0 ((θ:ℂ) * I)) (D := deriv s v)
    (w' := deriv w ((θ:ℂ) * I)) (Γ := Γ) n hvne hKD hD (by rw [hF])
  have hcot := I_mul_Kc θ hsin
  rw [← phi_eq_Fcx] at halg
  rw [hcot] at halg
  have hW : Wp w θ = -I * v := rfl
  rw [hW]
  rw [← halg]
  rw [Complex.im_ofReal_mul]

end JeffriesDiceTournaments.Ties
end SolTiesFile12

section SolTiesFile13

/-!
# Jeffries dice ties: the local integral along the coordinate path

`rn Γt n η = -2η ∑_{k<n} (1-η²)^k + Γt η (1-η²)^n` is analytic and satisfies
`rn + 2/η = (2/η + Γt η)(1-η²)^n`. With `R` a primitive of `rn` on a ball (Mathlib's
`DifferentiableOn.isExactOn_ball`):
* `exact_path_formula`: `∫_a^b (2/W + Γt W) W' (1-W²)^n dθ = 2 (log W b - log W a) + R (W b) - R (W a)`.
* `arc_primitive`, `real_primitive`: the primitive along an arc `r e^{it}` and along `[0, r]`.
* `im_path_limit`: if `W(θ) → 0` and `arg W(θ) → 0` as `θ → 0+`, then the imaginary part of the
  integral over `[θ0, θ1]` tends, as `θ0 → 0+`, to
  `∫_0^r Im Γt(η) (1-η²)^n dη + Im ∫_0^α (2/τ + Γt τ)(1-τ²)^n (iτ) dt`, `τ = r e^{it}`,
  `r = ‖W θ1‖`, `α = arg W θ1`. The first term is a real Laplace-type integral, the second is
  an arc integral.
-/

open Complex Filter Topology Metric Set

namespace JeffriesDiceTournaments.Ties

/-- The regular part of `(2/η + Γ̃(η)) (1-η²)ⁿ - 2/η`. -/
noncomputable def rn (Γt : ℂ → ℂ) (n : ℕ) (η : ℂ) : ℂ :=
  -2 * η * (∑ k ∈ Finset.range n, (1 - η ^ 2) ^ k) + Γt η * (1 - η ^ 2) ^ n

theorem rn_add_pole (Γt : ℂ → ℂ) (n : ℕ) {η : ℂ} (hη : η ≠ 0) :
    rn Γt n η + 2 / η = (2 / η + Γt η) * (1 - η ^ 2) ^ n := by
  unfold rn
  have h := geom_sum_mul (1 - η ^ 2) n
  have h2 : (∑ k ∈ Finset.range n, (1 - η ^ 2) ^ k) * (-η ^ 2) = (1 - η ^ 2) ^ n - 1 := by
    rw [← h]; ring
  field_simp
  linear_combination 2 * h2

theorem differentiableOn_rn {Γt : ℂ → ℂ} {ρ : ℝ} (hΓ : DifferentiableOn ℂ Γt (ball 0 ρ)) (n : ℕ) :
    DifferentiableOn ℂ (rn Γt n) (ball 0 ρ) := by
  unfold rn
  refine DifferentiableOn.add ?_ (hΓ.mul (by fun_prop))
  exact DifferentiableOn.mul (by fun_prop) (by fun_prop)

/-- Exact value of the path integral of `(2/W + Γ̃(W)) W' (1-W²)ⁿ` along a path in the ball. -/
theorem exact_path_formula {Γt : ℂ → ℂ} {ρ : ℝ} (hΓ : DifferentiableOn ℂ Γt (ball 0 ρ)) (n : ℕ)
    {W W' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hW : ∀ θ ∈ Icc a b, HasDerivAt W (W' θ) θ) (hW' : ContinuousOn W' (Icc a b))
    (hball : ∀ θ ∈ Icc a b, W θ ∈ ball (0:ℂ) ρ) (hslit : ∀ θ ∈ Icc a b, W θ ∈ slitPlane)
    {R : ℂ → ℂ} (hR : ∀ η ∈ ball (0:ℂ) ρ, HasDerivAt R (rn Γt n η) η) :
    ∫ θ in a..b, (2 / W θ + Γt (W θ)) * W' θ * (1 - W θ ^ 2) ^ n =
      2 * (Complex.log (W b) - Complex.log (W a)) + R (W b) - R (W a) := by
  have hderiv : ∀ θ ∈ Icc a b, HasDerivAt (fun θ => 2 * Complex.log (W θ) + R (W θ))
      ((2 / W θ + Γt (W θ)) * W' θ * (1 - W θ ^ 2) ^ n) θ := by
    intro θ hθ
    have h1 := ((hW θ hθ).clog_real (hslit θ hθ)).const_mul 2
    have h2 : HasDerivAt (R ∘ W) (W' θ • rn Γt n (W θ)) θ := (hR _ (hball θ hθ)).scomp θ (hW θ hθ)
    have h3 := h1.add h2
    refine h3.congr_deriv ?_
    have hne : W θ ≠ 0 := slitPlane_ne_zero (hslit θ hθ)
    rw [smul_eq_mul]
    have := rn_add_pole Γt n hne
    calc 2 * (W' θ / W θ) + W' θ * rn Γt n (W θ) = (rn Γt n (W θ) + 2 / W θ) * W' θ := by ring
      _ = ((2 / W θ + Γt (W θ)) * (1 - W θ ^ 2) ^ n) * W' θ := by rw [this]
      _ = _ := by ring
  have hint : IntervalIntegrable (fun θ => (2 / W θ + Γt (W θ)) * W' θ * (1 - W θ ^ 2) ^ n)
      MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hWc : ContinuousOn W (Icc a b) := fun θ hθ => (hW θ hθ).continuousAt.continuousWithinAt
    have hΓc : ContinuousOn (fun θ => Γt (W θ)) (Icc a b) :=
      (hΓ.continuousOn).comp hWc (fun θ hθ => hball θ hθ)
    have hinv : ContinuousOn (fun θ => 2 / W θ) (Icc a b) :=
      continuousOn_const.div hWc (fun θ hθ => slitPlane_ne_zero (hslit θ hθ))
    exact ((hinv.add hΓc).mul hW').mul ((continuousOn_const.sub (hWc.pow 2)).pow n)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => 2 * Complex.log (W θ) + R (W θ))
    (fun θ hθ => hderiv θ (by rwa [Set.uIcc_of_le hab] at hθ)) hint
  rw [this]; ring

theorem im_intervalIntegral {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    (∫ x in a..b, f x).im = ∫ x in a..b, (f x).im := by
  have := Complex.imCLM.intervalIntegral_comp_comm hf
  simpa using this.symm

theorem continuousOn_rn {Γt : ℂ → ℂ} {ρ : ℝ} (hΓ : DifferentiableOn ℂ Γt (ball 0 ρ)) (n : ℕ) :
    ContinuousOn (rn Γt n) (ball 0 ρ) := (differentiableOn_rn hΓ n).continuousOn

/-- Along the arc `τ(t) = r e^{it}` the primitive changes by `∫ rn(τ) i τ dt`. -/
theorem arc_primitive {Γt : ℂ → ℂ} {ρ : ℝ} (hΓ : DifferentiableOn ℂ Γt (ball 0 ρ)) (n : ℕ)
    {R : ℂ → ℂ} (hR : ∀ η ∈ ball (0:ℂ) ρ, HasDerivAt R (rn Γt n η) η) {r : ℝ} (hr : 0 ≤ r)
    (hrρ : r < ρ) (α : ℝ) :
    R (r * Complex.exp (α * Complex.I)) - R r =
      ∫ t in (0:ℝ)..α, rn Γt n (r * Complex.exp (t * Complex.I)) *
        (Complex.I * (r * Complex.exp (t * Complex.I))) := by
  have hτ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (r : ℂ) * Complex.exp (t * Complex.I))
      (Complex.I * (r * Complex.exp (t * Complex.I))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    have h2 := (h1.cexp).const_mul (r : ℂ)
    convert h2 using 1
    all_goals first | rfl | ring | simp
  have hmem : ∀ t : ℝ, (r : ℂ) * Complex.exp (t * Complex.I) ∈ ball (0:ℂ) ρ := by
    intro t
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hr]
    exact hrρ
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) α, HasDerivAt (fun t : ℝ => R ((r : ℂ) * Complex.exp (t * Complex.I)))
      (rn Γt n (r * Complex.exp (t * Complex.I)) * (Complex.I * (r * Complex.exp (t * Complex.I)))) t := by
    intro t _
    have := (hR _ (hmem t)).scomp t (hτ t)
    exact this.congr_deriv (by rw [smul_eq_mul, mul_comm])
  have hcont : Continuous (fun t : ℝ => rn Γt n (r * Complex.exp (t * Complex.I)) *
        (Complex.I * (r * Complex.exp (t * Complex.I)))) := by
    have hc : Continuous (fun t : ℝ => (r : ℂ) * Complex.exp (t * Complex.I)) := by fun_prop
    refine Continuous.mul ?_ (by fun_prop)
    exact (continuousOn_rn hΓ n).comp_continuous hc hmem
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at this
  rw [this]

theorem real_primitive {Γt : ℂ → ℂ} {ρ : ℝ} (hΓ : DifferentiableOn ℂ Γt (ball 0 ρ)) (n : ℕ)
    {R : ℂ → ℂ} (hR : ∀ η ∈ ball (0:ℂ) ρ, HasDerivAt R (rn Γt n η) η) (hR0 : R 0 = 0) {r : ℝ}
    (hr : 0 ≤ r) (hrρ : r < ρ) :
    R (r : ℂ) = ∫ η in (0:ℝ)..r, rn Γt n (η : ℂ) := by
  have hmem : ∀ η ∈ Set.uIcc (0:ℝ) r, (η : ℂ) ∈ ball (0:ℂ) ρ := by
    intro η hη
    rw [Set.uIcc_of_le hr] at hη
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hη.1]
    exact lt_of_le_of_lt hη.2 hrρ
  have hd : ∀ η ∈ Set.uIcc (0:ℝ) r, HasDerivAt (fun η : ℝ => R (η : ℂ)) (rn Γt n (η : ℂ)) η :=
    fun η hη => (hR _ (hmem η hη)).comp_ofReal
  have hcont : ContinuousOn (fun η : ℝ => rn Γt n (η : ℂ)) (Set.uIcc 0 r) :=
    (continuousOn_rn hΓ n).comp Complex.continuous_ofReal.continuousOn hmem
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  simpa [hR0] using this.symm

theorem im_rn_real (Γt : ℂ → ℂ) (n : ℕ) (η : ℝ) :
    (rn Γt n (η : ℂ)).im = (Γt (η : ℂ)).im * (1 - η ^ 2) ^ n := by
  have h1 : (-2 * (η : ℂ) * (∑ k ∈ Finset.range n, (1 - (η : ℂ) ^ 2) ^ k)) =
      ((-2 * η * (∑ k ∈ Finset.range n, (1 - η ^ 2) ^ k) : ℝ) : ℂ) := by push_cast; ring
  have h2 : (1 - (η : ℂ) ^ 2) ^ n = (((1 - η ^ 2) ^ n : ℝ) : ℂ) := by push_cast; ring
  unfold rn
  rw [h1, h2, Complex.add_im, Complex.ofReal_im, Complex.im_mul_ofReal]
  ring

/-- Limit formula for the imaginary part of the local integral. -/
theorem im_path_limit {Γt : ℂ → ℂ} {ρ : ℝ} (hΓ : DifferentiableOn ℂ Γt (ball 0 ρ)) (n : ℕ)
    {W W' : ℝ → ℂ} {θ1 : ℝ} (hθ1 : 0 < θ1)
    (hW : ∀ θ ∈ Ioc 0 θ1, HasDerivAt W (W' θ) θ) (hW' : ContinuousOn W' (Ioc 0 θ1))
    (hball : ∀ θ ∈ Ioc 0 θ1, W θ ∈ ball (0:ℂ) ρ) (hslit : ∀ θ ∈ Ioc 0 θ1, W θ ∈ slitPlane)
    (hW0 : Tendsto W (𝓝[>] 0) (𝓝 0)) (harg : Tendsto (fun θ => (W θ).arg) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun θ0 : ℝ => (∫ θ in θ0..θ1, (2 / W θ + Γt (W θ)) * W' θ * (1 - W θ ^ 2) ^ n).im)
      (𝓝[>] 0)
      (𝓝 ((∫ η in (0:ℝ)..‖W θ1‖, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) +
        (∫ t in (0:ℝ)..(W θ1).arg,
          (2 / (‖W θ1‖ * Complex.exp (t * Complex.I)) +
            Γt (‖W θ1‖ * Complex.exp (t * Complex.I))) *
          (1 - (‖W θ1‖ * Complex.exp (t * Complex.I)) ^ 2) ^ n *
          (Complex.I * (‖W θ1‖ * Complex.exp (t * Complex.I)))).im)) := by
  have hθ1m : θ1 ∈ Ioc 0 θ1 := ⟨hθ1, le_rfl⟩
  have hρ : ‖W θ1‖ < ρ := by simpa using hball θ1 hθ1m
  have hΓ' : DifferentiableOn ℂ (rn Γt n) (ball 0 ρ) := differentiableOn_rn hΓ n
  obtain ⟨R, hR0, hR⟩ := (hΓ'.isExactOn_ball).with_val_at 0 0
  set r := ‖W θ1‖ with hr
  set α := (W θ1).arg with hα
  have hrpos : 0 < r := norm_pos_iff.mpr (slitPlane_ne_zero (hslit θ1 hθ1m))
  have hρpos : 0 < ρ := lt_trans hrpos hρ
  have hW1 : (r : ℂ) * Complex.exp (α * Complex.I) = W θ1 := Complex.norm_mul_exp_arg_mul_I _
  set A : ℝ → ℂ := fun t => (2 / (r * Complex.exp (t * Complex.I)) +
            Γt (r * Complex.exp (t * Complex.I))) *
          (1 - (r * Complex.exp (t * Complex.I)) ^ 2) ^ n *
          (Complex.I * (r * Complex.exp (t * Complex.I))) with hA
  have hmem : ∀ t : ℝ, (r : ℂ) * Complex.exp (t * Complex.I) ∈ ball (0:ℂ) ρ := by
    intro t
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hrpos.le]
    exact hρ
  have hAcont : Continuous A := by
    have hc : Continuous (fun t : ℝ => (r : ℂ) * Complex.exp (t * Complex.I)) := by fun_prop
    have hne : ∀ t : ℝ, (r : ℂ) * Complex.exp (t * Complex.I) ≠ 0 := fun t =>
      mul_ne_zero (by exact_mod_cast hrpos.ne') (Complex.exp_ne_zero _)
    have hΓc : Continuous (fun t : ℝ => Γt (r * Complex.exp (t * Complex.I))) :=
      hΓ.continuousOn.comp_continuous hc hmem
    refine Continuous.mul (Continuous.mul (Continuous.add ?_ hΓc) (by fun_prop)) (by fun_prop)
    exact continuous_const.div hc hne
  have harc : ∀ t : ℝ, rn Γt n (r * Complex.exp (t * Complex.I)) *
      (Complex.I * (r * Complex.exp (t * Complex.I))) = A t - 2 * Complex.I := by
    intro t
    have hne : (r : ℂ) * Complex.exp (t * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hrpos.ne') (Complex.exp_ne_zero _)
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
    have := rn_add_pole Γt n hne
    simp only [hA]
    rw [← this]
    field_simp
    ring
  have hint1 : ∫ t in (0:ℝ)..α, rn Γt n (r * Complex.exp (t * Complex.I)) *
      (Complex.I * (r * Complex.exp (t * Complex.I))) = (∫ t in (0:ℝ)..α, A t) - 2 * Complex.I * α := by
    simp only [harc]
    rw [intervalIntegral.integral_sub (hAcont.intervalIntegrable _ _) (by simp)]
    simp [mul_comm]
    ring
  have hreal : R (r : ℂ) = ∫ η in (0:ℝ)..r, rn Γt n (η : ℂ) :=
    real_primitive hΓ n hR hR0 hrpos.le hρ
  have hrealim : (∫ η in (0:ℝ)..r, rn Γt n (η : ℂ)).im =
      ∫ η in (0:ℝ)..r, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n := by
    have hint : IntervalIntegrable (fun η : ℝ => rn Γt n (η : ℂ)) MeasureTheory.volume 0 r := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (continuousOn_rn hΓ n).comp Complex.continuous_ofReal.continuousOn ?_
      intro η hη
      rw [Set.uIcc_of_le hrpos.le] at hη
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hη.1]
      exact lt_of_le_of_lt hη.2 hρ
    rw [im_intervalIntegral hint]
    simp only [im_rn_real]
  have harcR := arc_primitive hΓ n hR hrpos.le hρ α
  rw [hW1] at harcR
  have hJ : ∀ θ0 ∈ Ioo (0:ℝ) θ1, (∫ θ in θ0..θ1, (2 / W θ + Γt (W θ)) * W' θ * (1 - W θ ^ 2) ^ n).im =
      ((∫ η in (0:ℝ)..r, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) + (∫ t in (0:ℝ)..α, A t).im)
        - 2 * (W θ0).arg - (R (W θ0)).im := by
    intro θ0 hθ0
    have hsub : Icc θ0 θ1 ⊆ Ioc 0 θ1 := fun θ hθ => ⟨lt_of_lt_of_le hθ0.1 hθ.1, hθ.2⟩
    have hex := exact_path_formula hΓ n hθ0.2.le (fun θ hθ => hW θ (hsub hθ))
      (hW'.mono hsub) (fun θ hθ => hball θ (hsub hθ)) (fun θ hθ => hslit θ (hsub hθ)) hR
    rw [hex]
    have hlog : ∀ z : ℂ, (Complex.log z).im = z.arg := fun z => Complex.log_im z
    have hRθ1 : R (W θ1) = R r + ∫ t in (0:ℝ)..α, rn Γt n (r * Complex.exp (t * Complex.I)) *
        (Complex.I * (r * Complex.exp (t * Complex.I))) := by
      linear_combination harcR
    rw [hRθ1, hint1, hreal]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, hlog,
      hrealim, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    simp
    ring
  have hRc : Tendsto (fun θ0 => R (W θ0)) (𝓝[>] 0) (𝓝 0) := by
    have := (hR 0 (mem_ball_self hρpos)).continuousAt.tendsto
    rw [hR0] at this
    exact this.comp hW0
  have hlim : Tendsto (fun θ0 : ℝ => ((∫ η in (0:ℝ)..r, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) +
      (∫ t in (0:ℝ)..α, A t).im) - 2 * (W θ0).arg - (R (W θ0)).im) (𝓝[>] 0)
      (𝓝 (((∫ η in (0:ℝ)..r, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) +
      (∫ t in (0:ℝ)..α, A t).im) - 2 * 0 - (0:ℂ).im)) := by
    refine Tendsto.sub (Tendsto.sub tendsto_const_nhds (harg.const_mul 2)) ?_
    exact (Complex.continuous_im.tendsto 0).comp hRc
  simp only [mul_zero, sub_zero, Complex.zero_im] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hθ1] with θ0 hθ0
  exact (hJ θ0 hθ0).symm

end JeffriesDiceTournaments.Ties
end SolTiesFile13

section SolTiesFile14

/-!
# Jeffries dice ties: segment estimate and exponential smallness

* `norm_one_sub_sq_le`: `‖τ‖ ≤ 1/2`, `|arg τ| ≤ π/6` give `‖1-τ²‖ ≤ 1 - (3/8)‖τ‖²`.
* `arc_integral_bound`: the arc integral of `im_path_limit` is at most
  `|α| (2 + Cg r) (1 - 3r²/8)^n`.
* `geom_lt_laplace`: `K ρⁿ < c / (√n)^(m+1)` for large `n`, `0 ≤ ρ < 1`.
-/

open Complex Filter Topology

namespace JeffriesDiceTournaments.Ties

/-- Segment estimate: for `‖τ‖ ≤ 1/2` and `|arg τ| ≤ π/6`, `‖1 - τ²‖ ≤ 1 - (3/8)‖τ‖²`. -/
theorem norm_one_sub_sq_le (τ : ℂ) (hr : ‖τ‖ ≤ 1 / 2) (ht : |τ.arg| ≤ Real.pi / 6) :
    ‖1 - τ ^ 2‖ ≤ 1 - 3 / 8 * ‖τ‖ ^ 2 := by
  rcases eq_or_ne τ 0 with rfl | h0
  · simp
  have hn : 0 < ‖τ‖ := norm_pos_iff.mpr h0
  have hcos : Real.sqrt 3 / 2 ≤ Real.cos τ.arg := by
    rw [← Real.cos_pi_div_six, ← Real.cos_abs τ.arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ht
  have hc2 : 3 / 4 ≤ Real.cos τ.arg ^ 2 := by
    have : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hre : τ.re = ‖τ‖ * Real.cos τ.arg := by
    rw [Complex.cos_arg h0]; field_simp
  have him : τ.im = ‖τ‖ * Real.sin τ.arg := by
    rw [Complex.sin_arg]; field_simp
  have hsc := Real.sin_sq_add_cos_sq τ.arg
  have hsq : ‖1 - τ ^ 2‖ ^ 2 ≤ (1 - 3 / 8 * ‖τ‖ ^ 2) ^ 2 := by
    have e1 : ‖1 - τ ^ 2‖ ^ 2 = (1 - (τ.re ^ 2 - τ.im ^ 2)) ^ 2 + (2 * τ.re * τ.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [pow_two]; ring
    have e2 : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [e1]
    have hA : τ.re ^ 2 - τ.im ^ 2 ≥ ‖τ‖ ^ 2 / 2 := by
      rw [hre, him]; nlinarith [sq_nonneg ‖τ‖, mul_nonneg (sq_nonneg ‖τ‖) (sub_nonneg.2 hc2)]
    have hB : (1 - (τ.re ^ 2 - τ.im ^ 2)) ^ 2 + (2 * τ.re * τ.im) ^ 2 =
        1 - 2 * (τ.re ^ 2 - τ.im ^ 2) + ‖τ‖ ^ 4 := by
      have e4 : ‖τ‖ ^ 4 = (τ.re ^ 2 + τ.im ^ 2) ^ 2 := by rw [← e2]; ring
      rw [e4]; ring
    rw [hB]
    have hq : ‖τ‖ ^ 2 ≤ 1 / 4 := by nlinarith
    have hr2 : ‖τ‖ ^ 4 ≤ ‖τ‖ ^ 2 / 4 := by nlinarith [sq_nonneg ‖τ‖]
    nlinarith [sq_nonneg ‖τ‖]
  have : 0 ≤ 1 - 3 / 8 * ‖τ‖ ^ 2 := by nlinarith [sq_nonneg ‖τ‖]
  exact le_of_sq_le_sq (by simpa using hsq) this |> fun h => by simpa using h

/-- The arc integral from `im_path_limit` is exponentially small. -/
theorem arc_integral_bound {Γt : ℂ → ℂ} {r Cg α : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2)
    (hα : |α| ≤ Real.pi / 6) (hG : ∀ τ : ℂ, ‖τ‖ = r → ‖Γt τ‖ ≤ Cg) (n : ℕ) :
    Norm.norm (∫ t in (0:ℝ)..α, (2 / (r * Complex.exp (t * Complex.I)) +
            Γt (r * Complex.exp (t * Complex.I))) *
          (1 - (r * Complex.exp (t * Complex.I)) ^ 2) ^ n *
          (Complex.I * (r * Complex.exp (t * Complex.I)))) ≤
      |α| * (2 + Cg * r) * (1 - 3 / 8 * r ^ 2) ^ n := by
  have hbd : ∀ t ∈ Set.uIoc (0:ℝ) α, ‖(2 / (r * Complex.exp (t * Complex.I)) +
            Γt (r * Complex.exp (t * Complex.I))) *
          (1 - (r * Complex.exp (t * Complex.I)) ^ 2) ^ n *
          (Complex.I * (r * Complex.exp (t * Complex.I)))‖ ≤ (2 + Cg * r) * (1 - 3 / 8 * r ^ 2) ^ n := by
    intro t ht
    have hτ : ‖(r : ℂ) * Complex.exp (t * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
    have htabs : |t| ≤ Real.pi / 6 := by
      rcases le_total 0 α with h | h
      · rw [Set.uIoc_of_le h] at ht; rw [abs_of_pos ht.1]; rw [abs_of_nonneg h] at hα; linarith [ht.2]
      · rw [Set.uIoc_of_ge h] at ht; rw [abs_of_nonpos h] at hα; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have harg : |((r : ℂ) * Complex.exp (t * Complex.I)).arg| ≤ Real.pi / 6 := by
      have hmem : t ∈ Set.Ioc (-Real.pi) Real.pi := by
        constructor <;> linarith [Real.pi_pos, abs_le.mp htabs |>.1, abs_le.mp htabs |>.2]
      rw [Complex.arg_real_mul _ hr0, Complex.arg_exp_mul_I]
      rw [(toIocMod_eq_self Real.two_pi_pos).2 (by constructor <;> linarith [hmem.1, hmem.2, Real.pi_pos])]
      exact htabs
    have h1 := norm_one_sub_sq_le _ (by rw [hτ]; exact hr) harg
    rw [hτ] at h1
    have hne : ((r : ℂ) * Complex.exp (t * Complex.I)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hr0.ne') (Complex.exp_ne_zero _)
    have h2 : ‖(1 - ((r : ℂ) * Complex.exp (t * Complex.I)) ^ 2) ^ n‖ ≤ (1 - 3 / 8 * r ^ 2) ^ n := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 n
    have h3 : ‖(2 / ((r : ℂ) * Complex.exp (t * Complex.I)) +
        Γt (r * Complex.exp (t * Complex.I))) * (Complex.I * (r * Complex.exp (t * Complex.I)))‖
          ≤ 2 + Cg * r := by
      have : (2 / ((r : ℂ) * Complex.exp (t * Complex.I)) +
        Γt (r * Complex.exp (t * Complex.I))) * (Complex.I * (r * Complex.exp (t * Complex.I))) =
          2 * Complex.I + Γt (r * Complex.exp (t * Complex.I)) *
            (Complex.I * (r * Complex.exp (t * Complex.I))) := by
        have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
        field_simp
      rw [this]
      calc _ ≤ ‖(2:ℂ) * Complex.I‖ + ‖Γt (r * Complex.exp (t * Complex.I)) *
            (Complex.I * (r * Complex.exp (t * Complex.I)))‖ := norm_add_le _ _
        _ ≤ 2 + Cg * r := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, hτ]
          have := hG _ hτ
          norm_num
          nlinarith
    calc _ = ‖(2 / ((r : ℂ) * Complex.exp (t * Complex.I)) +
        Γt (r * Complex.exp (t * Complex.I))) * (Complex.I * (r * Complex.exp (t * Complex.I)))‖ *
          ‖(1 - ((r : ℂ) * Complex.exp (t * Complex.I)) ^ 2) ^ n‖ := by
          rw [← norm_mul]; congr 1; ring
      _ ≤ (2 + Cg * r) * (1 - 3 / 8 * r ^ 2) ^ n := mul_le_mul h3 h2 (norm_nonneg _)
          (by have := norm_nonneg ((2 / ((r : ℂ) * Complex.exp (t * Complex.I)) +
        Γt (r * Complex.exp (t * Complex.I))) * (Complex.I * (r * Complex.exp (t * Complex.I)))); linarith)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := α) (C := (2 + Cg * r) * (1 - 3 / 8 * r ^ 2) ^ n)
    (f := fun t : ℝ => (2 / ((r : ℂ) * Complex.exp (t * Complex.I)) +
            Γt (r * Complex.exp (t * Complex.I))) *
          (1 - (r * Complex.exp (t * Complex.I)) ^ 2) ^ n *
          (Complex.I * (r * Complex.exp (t * Complex.I)))) hbd
  calc _ ≤ _ := this
    _ = _ := by rw [sub_zero]; ring

/-- A geometric decay beats any fixed power-of-`√n` decay. -/
theorem geom_lt_laplace {ρ K c : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hc : 0 < c) (m : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * ρ ^ n < c / (Real.sqrt n) ^ (m + 1) := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one (m + 1) (r := ρ)
    (by rw [abs_of_nonneg hρ0]; exact hρ)
  have h2 := (ht.const_mul |K|).eventually (gt_mem_nhds (show |K| * 0 < c by simp [hc]))
  obtain ⟨N, hN⟩ := eventually_atTop.mp h2
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hle : Real.sqrt n ≤ n := by
    calc Real.sqrt n ≤ Real.sqrt n * Real.sqrt n := by nlinarith [Real.one_le_sqrt.mpr hn1]
      _ = n := Real.mul_self_sqrt (by linarith)
  have hpow : (Real.sqrt n) ^ (m + 1) ≤ (n:ℝ) ^ (m + 1) := pow_le_pow_left₀ hsq.le hle _
  have hh := hN n (le_trans (le_max_left _ _) hn)
  have hpp : 0 < (Real.sqrt n) ^ (m + 1) := by positivity
  rw [lt_div_iff₀ hpp]
  calc K * ρ ^ n * (Real.sqrt n) ^ (m + 1) ≤ |K| * ρ ^ n * (n:ℝ) ^ (m + 1) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)) hpow hpp.le
          (by positivity)
    _ = |K| * ((n:ℝ) ^ (m + 1) * ρ ^ n) := by ring
    _ < c := by simpa using hh

end JeffriesDiceTournaments.Ties
end SolTiesFile14

section SolTiesFile15

/-!
# Jeffries dice ties: local decomposition

`local_decomposition`: with the path data of `im_path_limit`, a continuous `g` equal to
`Im [(2/W + Γt W) W' (1-W²)^n]` on `(0, θ1]` has
`∫_0^{θ1} g = ∫_0^r Im Γt(η) (1-η²)^n dη + Q`, `|Q| ≤ |α|(2 + Cg r)(1-3r²/8)^n`.
-/

open Complex Filter Topology Metric Set

namespace JeffriesDiceTournaments.Ties

theorem local_decomposition {Γt : ℂ → ℂ} {ρ : ℝ} (hΓ : DifferentiableOn ℂ Γt (ball 0 ρ)) (n : ℕ)
    {W W' : ℝ → ℂ} {θ1 : ℝ} (hθ1 : 0 < θ1)
    (hW : ∀ θ ∈ Ioc 0 θ1, HasDerivAt W (W' θ) θ) (hW' : ContinuousOn W' (Ioc 0 θ1))
    (hball : ∀ θ ∈ Ioc 0 θ1, W θ ∈ ball (0:ℂ) ρ) (hslit : ∀ θ ∈ Ioc 0 θ1, W θ ∈ slitPlane)
    (hW0 : Tendsto W (𝓝[>] 0) (𝓝 0)) (harg : Tendsto (fun θ => (W θ).arg) (𝓝[>] 0) (𝓝 0))
    (hr : ‖W θ1‖ ≤ 1 / 2) (hα : |(W θ1).arg| ≤ Real.pi / 6)
    {Cg : ℝ} (hG : ∀ τ : ℂ, ‖τ‖ = ‖W θ1‖ → ‖Γt τ‖ ≤ Cg)
    {g : ℝ → ℝ} (hg : Continuous g)
    (hgW : ∀ θ ∈ Ioc 0 θ1, g θ = ((2 / W θ + Γt (W θ)) * W' θ * (1 - W θ ^ 2) ^ n).im) :
    ∃ Q : ℝ, |Q| ≤ |(W θ1).arg| * (2 + Cg * ‖W θ1‖) * (1 - 3 / 8 * ‖W θ1‖ ^ 2) ^ n ∧
      (∫ θ in (0:ℝ)..θ1, g θ) =
        (∫ η in (0:ℝ)..‖W θ1‖, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) + Q := by
  have hlim := im_path_limit hΓ n hθ1 hW hW' hball hslit hW0 harg
  set A : ℝ := ∫ η in (0:ℝ)..‖W θ1‖, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n with hA
  set Q : ℝ := (∫ t in (0:ℝ)..(W θ1).arg,
          (2 / (‖W θ1‖ * Complex.exp (t * Complex.I)) +
            Γt (‖W θ1‖ * Complex.exp (t * Complex.I))) *
          (1 - (‖W θ1‖ * Complex.exp (t * Complex.I)) ^ 2) ^ n *
          (Complex.I * (‖W θ1‖ * Complex.exp (t * Complex.I)))).im with hQ
  have hr0 : 0 < ‖W θ1‖ := norm_pos_iff.mpr (slitPlane_ne_zero (hslit θ1 ⟨hθ1, le_rfl⟩))
  refine ⟨Q, ?_, ?_⟩
  · refine (Complex.abs_im_le_norm _).trans ?_
    exact arc_integral_bound hr0 hr hα hG n
  · -- integral identity
    have hsub : ∀ θ0 ∈ Ioo (0:ℝ) θ1, ∫ θ in θ0..θ1, g θ =
        (∫ θ in θ0..θ1, (2 / W θ + Γt (W θ)) * W' θ * (1 - W θ ^ 2) ^ n).im := by
      intro θ0 hθ0
      have hsub : Icc θ0 θ1 ⊆ Ioc 0 θ1 := fun θ hθ => ⟨lt_of_lt_of_le hθ0.1 hθ.1, hθ.2⟩
      have hcont : ContinuousOn (fun θ => (2 / W θ + Γt (W θ)) * W' θ * (1 - W θ ^ 2) ^ n)
          (Icc θ0 θ1) := by
        have hWc : ContinuousOn W (Icc θ0 θ1) := fun θ hθ => (hW θ (hsub hθ)).continuousAt.continuousWithinAt
        have hΓc : ContinuousOn (fun θ => Γt (W θ)) (Icc θ0 θ1) :=
          (hΓ.continuousOn).comp hWc (fun θ hθ => hball θ (hsub hθ))
        have hinv : ContinuousOn (fun θ => 2 / W θ) (Icc θ0 θ1) :=
          continuousOn_const.div hWc (fun θ hθ => slitPlane_ne_zero (hslit θ (hsub hθ)))
        exact ((hinv.add hΓc).mul (hW'.mono hsub)).mul ((continuousOn_const.sub (hWc.pow 2)).pow n)
      rw [im_intervalIntegral (by
        refine ContinuousOn.intervalIntegrable ?_
        rwa [Set.uIcc_of_le hθ0.2.le])]
      refine intervalIntegral.integral_congr (fun θ hθ => ?_)
      rw [Set.uIcc_of_le hθ0.2.le] at hθ
      exact hgW θ (hsub hθ)
    have hlim2 : Tendsto (fun θ0 => ∫ θ in θ0..θ1, g θ) (𝓝[>] 0) (𝓝 (A + Q)) :=
      hlim.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hθ1] with θ0 hθ0
        exact (hsub θ0 hθ0).symm)
    have hcl : Tendsto (fun θ0 => ∫ θ in θ0..θ1, g θ) (𝓝[>] 0) (𝓝 (∫ θ in (0:ℝ)..θ1, g θ)) := by
      have : Continuous (fun θ0 : ℝ => ∫ θ in θ0..θ1, g θ) := by
        have h := intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable (μ := MeasureTheory.volume) a b) θ1
        have e : (fun θ0 : ℝ => ∫ θ in θ0..θ1, g θ) = fun θ0 => -∫ θ in θ1..θ0, g θ := by
          funext θ0; rw [intervalIntegral.integral_symm]
        rw [e]; exact h.neg
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hcl hlim2

end JeffriesDiceTournaments.Ties
end SolTiesFile15

section SolTiesFile16

/-!
# Jeffries dice ties: leading behaviour of `Im Γt` on the reals

`real_analytic_leading`: a real-analytic `h` not eventually zero at `0` satisfies
`|h x - a x^m| ≤ B x^(m+1)` on `[0,r]` with `a ≠ 0`. `im_leading` applies this to
`x ↦ Im (f x)` for a complex-analytic `f`. These give the hypotheses of `laplace_leading`.
-/

open Complex Filter Topology Set

namespace JeffriesDiceTournaments.Ties

/-- Leading behaviour of a real-analytic function that is not identically zero near `0`. -/
theorem real_analytic_leading {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0) (hne : ¬ ∀ᶠ x in 𝓝 (0:ℝ), h x = 0) :
    ∃ (m : ℕ) (a B r : ℝ), a ≠ 0 ∧ 0 < r ∧ 0 ≤ B ∧
      ∀ x ∈ Icc (0:ℝ) r, |h x - a * x ^ m| ≤ B * x ^ (m + 1) := by
  obtain ⟨m, g, hg, hg0, hgeq⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  obtain ⟨K, t, ht, hL⟩ := (hg.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨ε2, hε2, hε2eq⟩ := Metric.eventually_nhds_iff.mp hgeq
  refine ⟨m, g 0, K, min (ε / 2) (ε2 / 2), hg0, by positivity, K.coe_nonneg, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := hx.1
  have hxε : x < ε := by have := hx.2; have := min_le_left (ε/2) (ε2/2); linarith
  have hxε2 : dist x 0 < ε2 := by
    have := hx.2; have := min_le_right (ε/2) (ε2/2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]; linarith
  have h1 := hε2eq hxε2
  simp only [sub_zero, smul_eq_mul] at h1
  have hmem : x ∈ t := hεt (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx0]; exact hxε)
  have h0mem : (0:ℝ) ∈ t := hεt (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_zero]; exact hε)
  have hlip := hL.dist_le_mul x hmem 0 h0mem
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hx0] at hlip
  rw [h1]
  calc |x ^ m * g x - g 0 * x ^ m| = x ^ m * |g x - g 0| := by
        rw [← abs_of_nonneg (pow_nonneg hx0 m), ← abs_mul, abs_of_nonneg (pow_nonneg hx0 m)]; congr 1; ring
    _ ≤ x ^ m * (K * x) := mul_le_mul_of_nonneg_left hlip (pow_nonneg hx0 m)
    _ = K * x ^ (m + 1) := by ring

theorem analyticAt_im_real {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℝ (fun x : ℝ => (f (x : ℂ)).im) 0 := by
  have h1 : AnalyticAt ℝ f ((0:ℝ) : ℂ) := by simpa using hf.restrictScalars (𝕜 := ℝ)
  have h2 : AnalyticAt ℝ (fun x : ℝ => (x : ℂ)) 0 := Complex.ofRealCLM.analyticAt _
  have h3 : AnalyticAt ℝ (fun z : ℂ => z.im) (f ((0:ℝ):ℂ)) := Complex.imCLM.analyticAt _
  exact h3.comp_of_eq (h1.comp_of_eq h2 (by simp)) (by simp)

/-- Leading behaviour of `Im f` on the positive reals. -/
theorem im_leading {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hne : ¬ ∀ᶠ x : ℝ in 𝓝 0, (f (x : ℂ)).im = 0) :
    ∃ (m : ℕ) (a B r : ℝ), a ≠ 0 ∧ 0 < r ∧ 0 ≤ B ∧
      ∀ x ∈ Icc (0:ℝ) r, |(f (x : ℂ)).im - a * x ^ m| ≤ B * x ^ (m + 1) :=
  real_analytic_leading (analyticAt_im_real hf) hne

end JeffriesDiceTournaments.Ties
end SolTiesFile16

section SolTiesFile17

/-!
# Jeffries dice ties: Laplace-type integrals

* `laplace_upper`: `∫_0^r η^m (1-η²)^n dη ≤ C_m / (√n)^(m+1)` for `0 ≤ r ≤ 1`.
* `laplace_lower`: `≥ c_m / (√n)^(m+1)` when `r ≥ 1/(2√n)`.
* `laplace_leading`: if `h(η) = a η^m + O(η^(m+1))` on `[0,r]` with `a ≠ 0`, then
  `a ∫_0^r h(η)(1-η²)^n dη > 0` for all large `n` (the first nonzero coefficient dominates).
-/

open Set MeasureTheory

namespace JeffriesDiceTournaments.Ties

theorem pow_one_sub_le_exp (x : ℝ) (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ Real.exp (-(n * x)) := by
  have h := Real.one_sub_le_exp_neg x
  calc (1 - x) ^ n ≤ (Real.exp (-x)) ^ n := pow_le_pow_left₀ (by linarith) h n
    _ = Real.exp (-(n * x)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem gauss_moment_integrableOn (m : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ m * Real.exp (-(x ^ 2))) (Ioi 0) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (m : ℝ)) (by
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith)).integrableOn (s := Ioi 0)
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast]; ring_nf

/-- Upper bound for the Laplace-type integrals. -/
theorem laplace_upper (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    ∫ η in (0:ℝ)..r, η ^ m * (1 - η ^ 2) ^ n ≤ C / (Real.sqrt n) ^ (m + 1) := by
  set M := ∫ x in Ioi (0:ℝ), x ^ m * Real.exp (-(x ^ 2)) with hM
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi (fun x hx => by
    have : 0 ≤ x := le_of_lt hx
    positivity)
  refine ⟨M, hM0, fun n hn r hr0 hr1 => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set s := Real.sqrt n with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hn'
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn'.le
  -- pointwise bound
  have hpt : ∀ η ∈ Icc (0:ℝ) r, η ^ m * (1 - η ^ 2) ^ n ≤ η ^ m * Real.exp (-(n * η ^ 2)) := by
    intro η hη
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hη.1 _)
    exact pow_one_sub_le_exp (η ^ 2) (by nlinarith [hη.1, hη.2]) n
  have hcont1 : ContinuousOn (fun η : ℝ => η ^ m * (1 - η ^ 2) ^ n) (uIcc 0 r) := by fun_prop
  have hcont2 : Continuous (fun η : ℝ => η ^ m * Real.exp (-(n * η ^ 2))) := by fun_prop
  have h1 : ∫ η in (0:ℝ)..r, η ^ m * (1 - η ^ 2) ^ n ≤
      ∫ η in (0:ℝ)..r, η ^ m * Real.exp (-(n * η ^ 2)) :=
    intervalIntegral.integral_mono_on hr0 (hcont1.intervalIntegrable)
      (hcont2.intervalIntegrable _ _) hpt
  -- substitution
  have h2 : ∫ η in (0:ℝ)..r, η ^ m * Real.exp (-(n * η ^ 2)) =
      (s ^ (m + 1))⁻¹ * ∫ x in (0:ℝ)..(s * r), x ^ m * Real.exp (-(x ^ 2)) := by
    have := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ => x ^ m * Real.exp (-(x ^ 2))) (a := 0) (b := r) hspos.ne'
    simp only [mul_zero] at this
    rw [← hs2]
    have e : ∀ η : ℝ, η ^ m * Real.exp (-(s ^ 2 * η ^ 2)) =
        (s ^ m)⁻¹ * ((s * η) ^ m * Real.exp (-((s * η) ^ 2))) := by
      intro η
      rw [mul_pow, mul_pow]
      have : (s ^ m)⁻¹ * (s ^ m * η ^ m * Real.exp (-(s ^ 2 * η ^ 2))) =
          η ^ m * Real.exp (-(s ^ 2 * η ^ 2)) := by
        field_simp
      rw [← this]
    simp only [e]
    rw [intervalIntegral.integral_const_mul, this, smul_eq_mul, pow_succ]
    field_simp
  have h3 : ∫ x in (0:ℝ)..(s * r), x ^ m * Real.exp (-(x ^ 2)) ≤ M := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    refine setIntegral_mono_set (gauss_moment_integrableOn m) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have : 0 ≤ x := le_of_lt hx
      positivity
    · exact Filter.Eventually.of_forall Ioc_subset_Ioi_self
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ (s ^ (m + 1))⁻¹ * M := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = M / s ^ (m + 1) := by rw [inv_mul_eq_div]

/-- Lower bound for the Laplace-type integrals. -/
theorem laplace_lower (m : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 1 / (2 * Real.sqrt n) ≤ r →
    r ≤ 1 → c / (Real.sqrt n) ^ (m + 1) ≤ ∫ η in (0:ℝ)..r, η ^ m * (1 - η ^ 2) ^ n := by
  refine ⟨(3/4) * (1 / 2) ^ (m + 1) / (m + 1), by positivity, fun n hn r hr hr1 => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set s := Real.sqrt n with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hn'
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn'.le
  set t := 1 / (2 * s) with ht
  have htpos : 0 < t := by positivity
  have htr : t ≤ r := hr
  have hnn : ∀ η ∈ Set.uIcc (0:ℝ) r, 0 ≤ η ^ m * (1 - η ^ 2) ^ n := by
    intro η hη
    rw [Set.uIcc_of_le (htpos.le.trans htr)] at hη
    have : η ^ 2 ≤ 1 := by nlinarith [hη.1, hη.2]
    exact mul_nonneg (pow_nonneg hη.1 _) (pow_nonneg (by linarith) _)
  have hsplit : ∫ η in (0:ℝ)..t, η ^ m * (1 - η ^ 2) ^ n ≤ ∫ η in (0:ℝ)..r, η ^ m * (1 - η ^ 2) ^ n := by
    apply intervalIntegral.integral_mono_interval le_rfl htpos.le htr
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      exact hnn η (by rw [Set.uIcc_of_le (htpos.le.trans htr)]; exact ⟨hη.1.le, hη.2⟩)
    · exact (by fun_prop : ContinuousOn (fun η : ℝ => η ^ m * (1 - η ^ 2) ^ n) (Set.uIcc 0 r)).intervalIntegrable
  have hlow : ∀ η ∈ Set.uIcc (0:ℝ) t, (3/4) * η ^ m ≤ η ^ m * (1 - η ^ 2) ^ n := by
    intro η hη
    rw [Set.uIcc_of_le htpos.le] at hη
    have hη2 : η ^ 2 ≤ t ^ 2 := by nlinarith [hη.1, hη.2]
    have ht2 : (n:ℝ) * t ^ 2 = 1 / 4 := by
      rw [ht, ← hs2]; field_simp; ring
    have hb : 1 + (n:ℝ) * (-(η ^ 2)) ≤ (1 + (-(η ^ 2))) ^ n :=
      one_add_mul_le_pow (by nlinarith [sq_nonneg η, hη2, htpos, hη.2, hr1, htr]) n
    have : (3/4 : ℝ) ≤ (1 - η ^ 2) ^ n := by
      have : (n:ℝ) * η ^ 2 ≤ 1 / 4 := by rw [← ht2]; exact mul_le_mul_of_nonneg_left hη2 hn'.le
      have e : 1 + (-(η ^ 2)) = 1 - η ^ 2 := by ring
      rw [e] at hb; linarith
    calc (3/4) * η ^ m = η ^ m * (3/4) := by ring
      _ ≤ η ^ m * (1 - η ^ 2) ^ n := mul_le_mul_of_nonneg_left this (pow_nonneg hη.1 _)
  have hint : ∫ η in (0:ℝ)..t, (3/4) * η ^ m ≤ ∫ η in (0:ℝ)..t, η ^ m * (1 - η ^ 2) ^ n :=
    intervalIntegral.integral_mono_on htpos.le ((by fun_prop : Continuous fun η : ℝ => (3/4) * η ^ m).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun η : ℝ => η ^ m * (1 - η ^ 2) ^ n).intervalIntegrable _ _)
      (fun η hη => hlow η (by rw [Set.uIcc_of_le htpos.le]; exact hη))
  have hval : ∫ η in (0:ℝ)..t, (3/4) * η ^ m = (3/4) * (t ^ (m + 1) / (m + 1)) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; simp
  have htp : t ^ (m + 1) = (1 / 2) ^ (m + 1) / s ^ (m + 1) := by
    rw [ht, div_pow, div_pow, mul_pow, one_pow]; field_simp
  calc (3/4) * (1 / 2) ^ (m + 1) / (m + 1) / s ^ (m + 1) = (3/4) * (t ^ (m + 1) / (m + 1)) := by
        rw [htp]; field_simp
    _ = _ := hval.symm
    _ ≤ _ := hint
    _ ≤ _ := hsplit

/-- Leading-term Laplace asymptotics: if `h(η) = a η^m + O(η^{m+1})` on `[0,r]`, `a ≠ 0`,
then `∫_0^r h(η) (1-η²)^n dη` has the sign of `a` (in particular is nonzero) for large `n`. -/
theorem laplace_leading {h : ℝ → ℝ} {m : ℕ} {a B r : ℝ} (ha : a ≠ 0) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hcont : ContinuousOn h (Set.Icc 0 r))
    (hB : ∀ η ∈ Set.Icc (0:ℝ) r, |h η - a * η ^ m| ≤ B * η ^ (m + 1)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < a * ∫ η in (0:ℝ)..r, h η * (1 - η ^ 2) ^ n := by
  obtain ⟨c, hc, hlow⟩ := laplace_lower m
  obtain ⟨C, hC0, hup⟩ := laplace_upper (m + 1)
  have hBnn : 0 ≤ B := by
    have := hB (r) ⟨hr0.le, le_rfl⟩
    have hp : 0 < r ^ (m + 1) := pow_pos hr0 _
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans this) hp
  -- need s > max (1/(2r)) (B*C/(|a| c)) ; take N large
  obtain ⟨N, hN⟩ := exists_nat_gt ((max (1 / (2 * r)) (B * C / (|a| * c))) ^ 2)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  set s := Real.sqrt n with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hn'
  have hNn : (N:ℝ) < n := by exact_mod_cast (by omega : N < n)
  have hsgt : max (1 / (2 * r)) (B * C / (|a| * c)) < s := by
    apply Real.lt_sqrt_of_sq_lt
    linarith
  have hs1 : 1 / (2 * r) < s := lt_of_le_of_lt (le_max_left _ _) hsgt
  have hs2 : B * C / (|a| * c) < s := lt_of_le_of_lt (le_max_right _ _) hsgt
  have hrs : 1 / (2 * s) ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < 2 * r)).mp hs1
    nlinarith
  have hlo := hlow n hn1 r hrs hr1
  have hupp := hup n hn1 r hr0.le hr1
  -- difference
  have hcont1 : ContinuousOn (fun η => h η * (1 - η ^ 2) ^ n) (Set.uIcc 0 r) := by
    rw [Set.uIcc_of_le hr0.le]; exact hcont.mul (by fun_prop)
  have hcont2 : Continuous (fun η : ℝ => a * (η ^ m * (1 - η ^ 2) ^ n)) := by fun_prop
  have hcont3 : Continuous (fun η : ℝ => B * (η ^ (m + 1) * (1 - η ^ 2) ^ n)) := by fun_prop
  have hdiff : |(∫ η in (0:ℝ)..r, h η * (1 - η ^ 2) ^ n) -
      ∫ η in (0:ℝ)..r, a * (η ^ m * (1 - η ^ 2) ^ n)| ≤
      ∫ η in (0:ℝ)..r, B * (η ^ (m + 1) * (1 - η ^ 2) ^ n) := by
    rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable) (hcont2.intervalIntegrable _ _)]
    refine (intervalIntegral.abs_integral_le_integral_abs hr0.le).trans ?_
    refine intervalIntegral.integral_mono_on hr0.le ?_ (hcont3.intervalIntegrable _ _) ?_
    · exact ((hcont1.sub hcont2.continuousOn).abs).intervalIntegrable
    · intro η hη
      have h1 := hB η hη
      have h2 : 0 ≤ (1 - η ^ 2) ^ n := pow_nonneg (by nlinarith [hη.1, hη.2]) _
      have : |h η * (1 - η ^ 2) ^ n - a * (η ^ m * (1 - η ^ 2) ^ n)| =
          |h η - a * η ^ m| * (1 - η ^ 2) ^ n := by
        rw [← abs_of_nonneg h2, ← abs_mul]; congr 1; rw [abs_of_nonneg h2]; ring
      rw [this]
      calc |h η - a * η ^ m| * (1 - η ^ 2) ^ n ≤ B * η ^ (m + 1) * (1 - η ^ 2) ^ n :=
            mul_le_mul_of_nonneg_right h1 h2
        _ = _ := by ring
  have hBint : ∫ η in (0:ℝ)..r, B * (η ^ (m + 1) * (1 - η ^ 2) ^ n) ≤ B * (C / s ^ (m + 1 + 1)) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hupp hBnn
  have hamain : ∫ η in (0:ℝ)..r, a * (η ^ m * (1 - η ^ 2) ^ n) =
      a * ∫ η in (0:ℝ)..r, η ^ m * (1 - η ^ 2) ^ n := intervalIntegral.integral_const_mul _ _
  set I := ∫ η in (0:ℝ)..r, η ^ m * (1 - η ^ 2) ^ n
  set J := ∫ η in (0:ℝ)..r, h η * (1 - η ^ 2) ^ n
  have hspm : 0 < s ^ (m + 1) := by positivity
  have hkey : B * (C / s ^ (m + 1 + 1)) < |a| * (c / s ^ (m + 1)) := by
    have e1 : B * (C / s ^ (m + 1 + 1)) = (B * C / s) / s ^ (m + 1) := by
      rw [pow_succ]; field_simp
    have e2 : |a| * (c / s ^ (m + 1)) = (|a| * c) / s ^ (m + 1) := by ring
    rw [e1, e2]
    apply div_lt_div_of_pos_right _ hspm
    rw [div_lt_iff₀ hspos]
    rw [div_lt_iff₀ (by positivity)] at hs2
    linarith
  have hIlow : c / s ^ (m + 1) ≤ I := hlo
  have habs : |a| * (c / s ^ (m + 1)) ≤ |a| * I :=
    mul_le_mul_of_nonneg_left hIlow (abs_nonneg a)
  rw [hamain] at hdiff
  have hd2 : |J - a * I| < |a| * I := by
    calc |J - a * I| ≤ _ := hdiff
      _ ≤ _ := hBint
      _ < |a| * (c / s ^ (m + 1)) := hkey
      _ ≤ |a| * I := habs
  have hIpos : 0 < I := lt_of_lt_of_le (by positivity) hIlow
  -- a * J > 0
  have hlt : |J - a * I| < |a * I| := by rwa [abs_mul, abs_of_pos hIpos]
  have : 0 < a * (a * I) := by
    have hpos : 0 < a * a * I := mul_pos (mul_self_pos.mpr ha) hIpos
    linarith
  have hab : |a * I - J| < |a * I| := by rwa [abs_sub_comm]
  have := (abs_sub_lt_iff.mp hab)
  have hsq : (a * I) * (a * I) > 0 := mul_self_pos.mpr (mul_ne_zero ha hIpos.ne')
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have haI : a * I < 0 := mul_neg_of_neg_of_pos hneg hIpos
    rw [abs_of_neg haI] at this
    nlinarith [this.1, this.2]
  · have haI : 0 < a * I := mul_pos hpos hIpos
    rw [abs_of_pos haI] at this
    nlinarith [this.1, this.2]

end JeffriesDiceTournaments.Ties
end SolTiesFile17

section SolTiesFile18

/-!
# Jeffries dice ties: quantitative leading Laplace term

`laplace_leading_quant`: under the hypotheses of `laplace_leading`,
`c' / (√n)^(m+1) ≤ |∫_0^r h(η)(1-η²)^n dη|` for large `n`.
-/

open Set MeasureTheory

namespace JeffriesDiceTournaments.Ties

/-- Leading-term Laplace asymptotics: if `h(η) = a η^m + O(η^{m+1})` on `[0,r]`, `a ≠ 0`,
then `∫_0^r h(η) (1-η²)^n dη` has the sign of `a` (in particular is nonzero) for large `n`. -/
theorem laplace_leading_quant {h : ℝ → ℝ} {m : ℕ} {a B r : ℝ} (ha : a ≠ 0) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hcont : ContinuousOn h (Set.Icc 0 r))
    (hB : ∀ η ∈ Set.Icc (0:ℝ) r, |h η - a * η ^ m| ≤ B * η ^ (m + 1)) :
    ∃ (N : ℕ) (c' : ℝ), 0 < c' ∧ ∀ n : ℕ, N ≤ n →
      c' / (Real.sqrt n) ^ (m + 1) ≤ |∫ η in (0:ℝ)..r, h η * (1 - η ^ 2) ^ n| := by
  obtain ⟨c, hc, hlow⟩ := laplace_lower m
  obtain ⟨C, hC0, hup⟩ := laplace_upper (m + 1)
  have hBnn : 0 ≤ B := by
    have := hB (r) ⟨hr0.le, le_rfl⟩
    have hp : 0 < r ^ (m + 1) := pow_pos hr0 _
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans this) hp
  -- need s > max (1/(2r)) (B*C/(|a| c)) ; take N large
  obtain ⟨N, hN⟩ := exists_nat_gt ((max (1 / (2 * r)) (2 * B * C / (|a| * c))) ^ 2)
  refine ⟨N + 1, |a| * c / 2, by positivity, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  set s := Real.sqrt n with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hn'
  have hNn : (N:ℝ) < n := by exact_mod_cast (by omega : N < n)
  have hsgt : max (1 / (2 * r)) (2 * B * C / (|a| * c)) < s := by
    apply Real.lt_sqrt_of_sq_lt
    linarith
  have hs1 : 1 / (2 * r) < s := lt_of_le_of_lt (le_max_left _ _) hsgt
  have hs2 : 2 * B * C / (|a| * c) < s := lt_of_le_of_lt (le_max_right _ _) hsgt
  have hrs : 1 / (2 * s) ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < 2 * r)).mp hs1
    nlinarith
  have hlo := hlow n hn1 r hrs hr1
  have hupp := hup n hn1 r hr0.le hr1
  -- difference
  have hcont1 : ContinuousOn (fun η => h η * (1 - η ^ 2) ^ n) (Set.uIcc 0 r) := by
    rw [Set.uIcc_of_le hr0.le]; exact hcont.mul (by fun_prop)
  have hcont2 : Continuous (fun η : ℝ => a * (η ^ m * (1 - η ^ 2) ^ n)) := by fun_prop
  have hcont3 : Continuous (fun η : ℝ => B * (η ^ (m + 1) * (1 - η ^ 2) ^ n)) := by fun_prop
  have hdiff : |(∫ η in (0:ℝ)..r, h η * (1 - η ^ 2) ^ n) -
      ∫ η in (0:ℝ)..r, a * (η ^ m * (1 - η ^ 2) ^ n)| ≤
      ∫ η in (0:ℝ)..r, B * (η ^ (m + 1) * (1 - η ^ 2) ^ n) := by
    rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable) (hcont2.intervalIntegrable _ _)]
    refine (intervalIntegral.abs_integral_le_integral_abs hr0.le).trans ?_
    refine intervalIntegral.integral_mono_on hr0.le ?_ (hcont3.intervalIntegrable _ _) ?_
    · exact ((hcont1.sub hcont2.continuousOn).abs).intervalIntegrable
    · intro η hη
      have h1 := hB η hη
      have h2 : 0 ≤ (1 - η ^ 2) ^ n := pow_nonneg (by nlinarith [hη.1, hη.2]) _
      have : |h η * (1 - η ^ 2) ^ n - a * (η ^ m * (1 - η ^ 2) ^ n)| =
          |h η - a * η ^ m| * (1 - η ^ 2) ^ n := by
        rw [← abs_of_nonneg h2, ← abs_mul]; congr 1; rw [abs_of_nonneg h2]; ring
      rw [this]
      calc |h η - a * η ^ m| * (1 - η ^ 2) ^ n ≤ B * η ^ (m + 1) * (1 - η ^ 2) ^ n :=
            mul_le_mul_of_nonneg_right h1 h2
        _ = _ := by ring
  have hBint : ∫ η in (0:ℝ)..r, B * (η ^ (m + 1) * (1 - η ^ 2) ^ n) ≤ B * (C / s ^ (m + 1 + 1)) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hupp hBnn
  have hamain : ∫ η in (0:ℝ)..r, a * (η ^ m * (1 - η ^ 2) ^ n) =
      a * ∫ η in (0:ℝ)..r, η ^ m * (1 - η ^ 2) ^ n := intervalIntegral.integral_const_mul _ _
  set I := ∫ η in (0:ℝ)..r, η ^ m * (1 - η ^ 2) ^ n
  set J := ∫ η in (0:ℝ)..r, h η * (1 - η ^ 2) ^ n
  have hspm : 0 < s ^ (m + 1) := by positivity
  have hkey : B * (C / s ^ (m + 1 + 1)) ≤ (|a| * c / 2) / s ^ (m + 1) := by
    have e1 : B * (C / s ^ (m + 1 + 1)) = (B * C / s) / s ^ (m + 1) := by
      rw [pow_succ]; field_simp
    rw [e1]
    apply div_le_div_of_nonneg_right _ hspm.le
    rw [div_le_iff₀ hspos]
    rw [div_lt_iff₀ (by positivity)] at hs2
    nlinarith [abs_nonneg a, hc]
  have hIlow : c / s ^ (m + 1) ≤ I := hlo
  have habs : |a| * (c / s ^ (m + 1)) ≤ |a| * I :=
    mul_le_mul_of_nonneg_left hIlow (abs_nonneg a)
  rw [hamain] at hdiff
  have hd2 : |J - a * I| ≤ (|a| * c / 2) / s ^ (m + 1) := hdiff.trans (hBint.trans hkey)
  have hIpos : 0 < I := lt_of_lt_of_le (by positivity) hIlow
  have h3 : |a * I| - |J| ≤ |a * I - J| := abs_sub_abs_le_abs_sub _ _
  rw [abs_sub_comm] at h3
  have h4 : |a * I| = |a| * I := by rw [abs_mul, abs_of_pos hIpos]
  have h5 : |a| * (c / s ^ (m + 1)) = |a| * c / s ^ (m + 1) := by ring
  have h6 : (|a| * c / 2) / s ^ (m + 1) = |a| * c / s ^ (m + 1) / 2 := by ring
  show (|a| * c / 2) / s ^ (m + 1) ≤ |J|
  linarith

end JeffriesDiceTournaments.Ties
end SolTiesFile18

section SolTiesFile19

/-!
# Jeffries dice ties: endgame of the local analysis

`eventually_ne_zero_of_leading`: if `h(η) = a η^m + O(η^(m+1))` on `[0,r]` with `a ≠ 0`
and `E n` is exponentially small, then `∫_0^r h(η)(1-η²)^n dη + E n ≠ 0` for all large `n`.
-/

open Set MeasureTheory Filter

namespace JeffriesDiceTournaments.Ties

theorem eventually_ne_zero_of_leading {h : ℝ → ℝ} {m : ℕ} {a B r : ℝ} (ha : a ≠ 0) (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hcont : ContinuousOn h (Set.Icc 0 r))
    (hB : ∀ η ∈ Set.Icc (0:ℝ) r, |h η - a * η ^ m| ≤ B * η ^ (m + 1))
    (E : ℕ → ℝ) {K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hE : ∀ n, |E n| ≤ K * ρ ^ n) :
    ∀ᶠ n : ℕ in atTop, (∫ η in (0:ℝ)..r, h η * (1 - η ^ 2) ^ n) + E n ≠ 0 := by
  obtain ⟨N, c', hc', hN⟩ := laplace_leading_quant ha hr0 hr1 hcont hB
  obtain ⟨N2, hN2⟩ := geom_lt_laplace (K := K) hρ0 hρ hc' m
  filter_upwards [eventually_ge_atTop (max N N2)] with n hn
  have h1 := hN n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  intro h0
  have : |∫ η in (0:ℝ)..r, h η * (1 - η ^ 2) ^ n| = |E n| := by
    have : (∫ η in (0:ℝ)..r, h η * (1 - η ^ 2) ^ n) = - E n := by linarith
    rw [this, abs_neg]
  have h3 := hE n
  linarith

end JeffriesDiceTournaments.Ties
end SolTiesFile19

section SolTiesFile20

/-!
# Jeffries dice ties: exponentially small tail

`tail_bound`: if every `θ ∈ [δ, π]` separates two support phases, then
`|∫_δ^π cot(θ/2) 𝔼 sin(S_n θ) dθ| ≤ (π-δ)/sin(δ/2) · ρ^n` for some `ρ < 1` and all `n`.
-/

namespace JeffriesDiceTournaments.Ties

section
variable {S : Finset ℤ} {p : ℤ → ℝ}

theorem abs_sin_cot_bound {δ θ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ θ) (h2 : θ ≤ Real.pi) :
    |Real.cos (θ / 2) / Real.sin (θ / 2)| ≤ 1 / Real.sin (δ / 2) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hle : Real.sin (δ / 2) ≤ Real.sin (θ / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [abs_div, abs_of_pos (hs.trans_le hle)]
  calc |Real.cos (θ / 2)| / Real.sin (θ / 2) ≤ 1 / Real.sin (θ / 2) :=
        div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (hs.trans_le hle).le
    _ ≤ 1 / Real.sin (δ / 2) := one_div_le_one_div_of_le hs hle

/-- Tail estimate: away from the phase-agreement points the integral is exponentially small. -/
theorem tail_bound (hn : ∀ z, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1) {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ ≤ Real.pi)
    (hsep : ∀ θ ∈ Set.Icc δ Real.pi, ∃ z ∈ S, ∃ z' ∈ S, p z ≠ 0 ∧ p z' ≠ 0 ∧
      Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I) ≠ Complex.exp (((z' : ℝ) * θ : ℝ) * Complex.I)) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n : ℕ,
      |∫ θ in δ..Real.pi, (Real.cos (θ / 2) / Real.sin (θ / 2)) *
          E S p n (fun m => Real.sin (m * θ))| ≤
        (Real.pi - δ) / Real.sin (δ / 2) * ρ ^ n := by
  obtain ⟨ρ, hρ1, hρ⟩ := exists_phi_bound hn hsum hδπ hsep
  have hρ0 : 0 ≤ ρ := by
    have := hρ Real.pi ⟨hδπ, le_rfl⟩
    exact (norm_nonneg _).trans this
  refine ⟨ρ, hρ0, hρ1, fun n => ?_⟩
  have hs : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := Real.pi)
    (f := fun θ => (Real.cos (θ / 2) / Real.sin (θ / 2)) * E S p n (fun m => Real.sin (m * θ)))
    (C := 1 / Real.sin (δ / 2) * ρ ^ n) (by
      intro θ hθ
      have hθ' : θ ∈ Set.Icc δ Real.pi := by
        rw [Set.uIoc_of_le hδπ] at hθ; exact ⟨hθ.1.le, hθ.2⟩
      rw [norm_mul, E_sin_eq_im, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul (abs_sin_cot_bound hδ hθ'.1 hθ'.2) ?_ (abs_nonneg _)
        (by positivity)
      calc |(phi S p θ ^ n).im| ≤ ‖phi S p θ ^ n‖ := Complex.abs_im_le_norm _
        _ = ‖phi S p θ‖ ^ n := norm_pow _ _
        _ ≤ ρ ^ n := pow_le_pow_left₀ (norm_nonneg _) (hρ θ hθ') n)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hδπ)] at key
  calc _ ≤ _ := key
    _ = _ := by ring

end
end JeffriesDiceTournaments.Ties
end SolTiesFile20

section SolTiesFile21

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace JeffriesDiceTournaments.Ties

theorem exp_ne_one_small {u : ℂ} (hu0 : u ≠ 0) (hu : ‖u‖ < 1) : Complex.exp u ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hu0 hm
  have : ‖u‖ = |(m:ℝ)| * (2 * Real.pi) := by
    rw [hm, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_mul]
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  have h1 : (1:ℝ) ≤ |(m:ℝ)| := by
    have : (1:ℤ) ≤ |m| := Int.one_le_abs hm0
    exact_mod_cast this
  nlinarith [Real.pi_gt_three]

theorem Kc_conj (u : ℂ) : Kc (conj u) = conj (Kc u) := by
  unfold Kc
  rw [map_div₀, map_add, map_sub, ← Complex.exp_conj, map_one]

/-- Derivative of a conjugation-symmetric function. -/
theorem deriv_conj_symm {s : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0)
    (hc : ∀ᶠ v in 𝓝 (0:ℂ), s (conj v) = conj (s v)) :
    ∀ᶠ v in 𝓝 (0:ℂ), deriv s (conj v) = conj (deriv s v) := by
  have hconj : Tendsto (fun v : ℂ => conj v) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_conj.tendsto 0)
  filter_upwards [hsa.eventually_analyticAt, hconj.eventually hc.eventually_nhds] with v hv hcv
  have hd : HasDerivAt s (deriv s v) v := hv.differentiableAt.hasDerivAt
  have h1 := hd.conj_conj
  have h2 : (conj ∘ s ∘ conj) =ᶠ[𝓝 (conj v)] s := by
    filter_upwards [hcv] with x hx
    simp only [Function.comp, hx, Complex.conj_conj]
  exact (h1.congr_of_eventuallyEq h2.symm).deriv

theorem Gamma_conj {s Γ : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0)
    (hc : ∀ᶠ v in 𝓝 (0:ℂ), s (conj v) = conj (s v))
    (hG : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kc (s v) * deriv s v = 2 / v + Γ v) :
    ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Γ (conj v) = conj (Γ v) := by
  have hconj : Tendsto (fun v : ℂ => conj v) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_conj.tendsto 0)
  filter_upwards [hG, hconj.eventually hG, hc, deriv_conj_symm hsa hc] with v h1 h2 h3 h4 hv
  have hv' : conj v ≠ 0 := by simpa using hv
  have e1 := h1 hv
  have e2 := h2 hv'
  rw [h3, h4, Kc_conj] at e2
  have : Γ v = Kc (s v) * deriv s v - 2 / v := by linear_combination -e1
  have h5 : Γ (conj v) = conj (Kc (s v)) * conj (deriv s v) - 2 / conj v := by
    linear_combination -e2
  rw [h5, this]; simp [map_sub, map_mul, map_div₀, map_ofNat]

theorem Gamma_odd {Γ : ℂ → ℂ} (hΓ : AnalyticAt ℂ Γ 0)
    (hΓc : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Γ (conj v) = conj (Γ v))
    (hvan : ∀ᶠ x : ℝ in 𝓝 0, (I * Γ (I * (x : ℂ))).im = 0) :
    ∀ᶠ v in 𝓝 (0:ℂ), Γ (-v) = - Γ v := by
  have hGe : AnalyticAt ℂ (fun v => Γ v + Γ (-v)) 0 :=
    hΓ.add (hΓ.comp_of_eq (analyticAt_id.neg) (by simp))
  have hu : Tendsto (fun x : ℝ => I * (x : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous (fun x : ℝ => I * (x : ℂ)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hzero : ∀ᶠ x : ℝ in 𝓝[≠] 0, Γ (I * (x : ℂ)) + Γ (-(I * (x : ℂ))) = 0 := by
    filter_upwards [hu.eventually hΓc, eventually_nhdsWithin_of_eventually_nhds hvan,
      self_mem_nhdsWithin] with x h1 h2 h3
    have hx : (x:ℂ) ≠ 0 := by exact_mod_cast h3
    have hne : I * (x : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hx
    have e := h1 hne
    have hcj : conj (I * (x : ℂ)) = -(I * (x : ℂ)) := by simp [Complex.conj_ofReal]
    rw [hcj] at e
    rw [e]
    have hre : (Γ (I * (x:ℂ))).re = 0 := by simpa using h2
    apply Complex.ext <;> simp [hre]
  rcases hGe.eventually_eq_zero_or_eventually_ne_zero with h | h
  · filter_upwards [h] with v hv
    simpa using (eq_neg_of_add_eq_zero_right hv)
  · exfalso
    have hu' : Tendsto (fun x : ℝ => I * (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hu, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hx)
    have := (hu'.eventually h).and hzero
    obtain ⟨x, hx1, hx2⟩ := this.exists
    exact hx1 hx2

end JeffriesDiceTournaments.Ties
end SolTiesFile21

section SolTiesFile22

open Complex Filter Topology Set Metric
open scoped ComplexConjugate

namespace JeffriesDiceTournaments.Ties

/-- `N v = exp (s v / 2) - exp (-(s v) / 2)`. -/
noncomputable def Nf (s : ℂ → ℂ) (v : ℂ) : ℂ := Complex.exp (s v / 2) - Complex.exp (-(s v) / 2)

theorem hasDerivAt_Nf {s : ℂ → ℂ} {v : ℂ} (hs : HasDerivAt s (deriv s v) v) :
    HasDerivAt (Nf s) ((Complex.exp (s v / 2) + Complex.exp (-(s v) / 2)) * deriv s v / 2) v := by
  unfold Nf
  have h1 := (hs.div_const 2).cexp
  have h2 := ((hs.neg).div_const 2).cexp
  have := h1.sub h2
  simp only [Pi.neg_apply] at this
  convert this using 1
  all_goals first | rfl | ring | simp

theorem analyticAt_Nf {s : ℂ → ℂ} (hs : AnalyticAt ℂ s 0) : AnalyticAt ℂ (Nf s) 0 := by
  unfold Nf
  have h1 : AnalyticAt ℂ (fun v => s v / 2) 0 := hs.div analyticAt_const (by norm_num)
  have h2 : AnalyticAt ℂ (fun v => -(s v) / 2) 0 := hs.neg.div analyticAt_const (by norm_num)
  exact (analyticAt_cexp.comp h1).sub (analyticAt_cexp.comp h2)

/-- ODE for `N`: `v N'(v) = N(v) (1 + v Γ(v)/2)`. -/
theorem Nf_ode {s Γ : ℂ → ℂ} {v : ℂ} (_hs : HasDerivAt s (deriv s v) v) (hv : v ≠ 0)
    (hex : Complex.exp (s v) ≠ 1)
    (hG : Kc (s v) * deriv s v = 2 / v + Γ v) :
    v * ((Complex.exp (s v / 2) + Complex.exp (-(s v) / 2)) * deriv s v / 2) =
      Nf s v * (1 + v * Γ v / 2) := by
  set E := Complex.exp (s v / 2) with hE
  have hEne : E ≠ 0 := Complex.exp_ne_zero _
  have hinv : Complex.exp (-(s v) / 2) = E⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hsq : Complex.exp (s v) = E ^ 2 := by
    rw [hE, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq] at hex
  have hden : E ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hex
  unfold Kc at hG
  rw [hsq] at hG
  unfold Nf
  rw [hinv]
  rw [← hE]
  have hN : E - E⁻¹ ≠ 0 := by
    intro h
    apply hden
    have : E ^ 2 - 1 = E * (E - E⁻¹) := by field_simp
    rw [this, h, mul_zero]
  field_simp at hG ⊢
  exact hG

/-- Small nonzero values of `s` have `exp (s v) ≠ 1`. -/
theorem exp_s_ne_one {s : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0) (hs0 : s 0 = 0) (hds0 : deriv s 0 ≠ 0) :
    ∀ᶠ v in 𝓝[≠] (0:ℂ), s v ≠ 0 ∧ Complex.exp (s v) ≠ 1 := by
  obtain ⟨q, hqa, hq0, hsq⟩ := exists_divisor hsa hs0
  have hq0' : q 0 ≠ 0 := by rw [hq0]; exact hds0
  have h1 : ∀ᶠ v in 𝓝 (0:ℂ), q v ≠ 0 := hqa.continuousAt.eventually_ne hq0'
  have h2 : ∀ᶠ v in 𝓝 (0:ℂ), ‖s v‖ < 1 := by
    have : Tendsto (fun v => ‖s v‖) (𝓝 0) (𝓝 0) := by
      simpa [hs0] using hsa.continuousAt.norm.tendsto
    exact this.eventually (gt_mem_nhds one_pos)
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with v hq hn hv
  have : s v ≠ 0 := by rw [hsq v]; exact mul_ne_zero hv hq
  exact ⟨this, exp_ne_one_small this hn⟩

theorem R_even {s Γ : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0) (hs0 : s 0 = 0) (hds0 : deriv s 0 ≠ 0)
    (hΓ : AnalyticAt ℂ Γ 0) (hodd : ∀ᶠ v in 𝓝 (0:ℂ), Γ (-v) = -Γ v)
    (hG : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kc (s v) * deriv s v = 2 / v + Γ v) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ R 0 ≠ 0 ∧ (∀ v, Nf s v = v * R v) ∧
      ∀ᶠ v in 𝓝 (0:ℂ), R (-v) = R v := by
  have hN0 : Nf s 0 = 0 := by simp [Nf, hs0]
  obtain ⟨R, hRa, hR0, hNR⟩ := exists_divisor (analyticAt_Nf hsa) hN0
  have hdN0 : deriv (Nf s) 0 = deriv s 0 := by
    have := hasDerivAt_Nf (s := s) (v := 0) hsa.differentiableAt.hasDerivAt
    rw [this.deriv]; simp [hs0]; ring
  have hR0' : R 0 ≠ 0 := by rw [hR0, hdN0]; exact hds0
  refine ⟨R, hRa, hR0', hNR, ?_⟩
  -- the ODE for R on a punctured neighbourhood
  have hex := exp_s_ne_one hsa hs0 hds0
  have hode : ∀ᶠ v in 𝓝[≠] (0:ℂ), deriv R v = R v * Γ v / 2 := by
    filter_upwards [nhdsWithin_le_nhds hsa.eventually_analyticAt,
      nhdsWithin_le_nhds hRa.eventually_analyticAt, nhdsWithin_le_nhds hG, hex,
      self_mem_nhdsWithin] with v hsv hRv hGv hexv hv
    have hs' : HasDerivAt s (deriv s v) v := hsv.differentiableAt.hasDerivAt
    have hR' : HasDerivAt R (deriv R v) v := hRv.differentiableAt.hasDerivAt
    have h1 := hasDerivAt_Nf hs'
    have h2 : HasDerivAt (Nf s) (1 * R v + v * deriv R v) v := by
      have := (hasDerivAt_id v).mul hR'
      have e : Nf s = fun x => id x * R x := funext hNR
      rw [e]; exact this
    have hder := h1.unique h2
    have hode := Nf_ode hs' hv hexv.2 (hGv hv)
    rw [hder, hNR v] at hode
    have hv' : v ≠ 0 := hv
    have : v * (v * deriv R v - v * (R v * Γ v / 2)) = 0 := by linear_combination hode
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hv'
    · have : v * (deriv R v - R v * Γ v / 2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hv'
      · linear_combination h'
  have hodeN : ∀ᶠ v in 𝓝 (0:ℂ), deriv R v = R v * Γ v / 2 := by
    have hd : AnalyticAt ℂ (fun v => deriv R v - R v * Γ v / 2) 0 :=
      hRa.deriv.sub ((hRa.mul hΓ).div analyticAt_const (by norm_num))
    rcases hd.eventually_eq_zero_or_eventually_ne_zero with h | h
    · filter_upwards [h] with v hv; linear_combination hv
    · exfalso
      obtain ⟨v, h1, h2⟩ := (h.and hode).exists
      exact h1 (by linear_combination h2)
  have hRne : ∀ᶠ v in 𝓝 (0:ℂ), R v ≠ 0 := hRa.continuousAt.eventually_ne hR0'
  have hall := hRa.eventually_analyticAt.and (hRne.and (hodeN.and hodd))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  have hneg : ∀ v ∈ ball (0:ℂ) ε, -v ∈ ball (0:ℂ) ε := fun v hv => by
    simpa using hv
  have hder : ∀ v ∈ ball (0:ℂ) ε, HasDerivAt (fun x => R (-x) / R x) 0 v := by
    intro v hv
    obtain ⟨hRv, hRnv, hodev, hoddv⟩ := hball v hv
    obtain ⟨hRv', hRnv', hodev', -⟩ := hball (-v) (hneg v hv)
    have h1 : HasDerivAt R (deriv R v) v := hRv.differentiableAt.hasDerivAt
    have h2 : HasDerivAt R (deriv R (-v)) (-v) := hRv'.differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun x => R (-x)) (deriv R (-v) * (-1)) v :=
      (h2.scomp v (hasDerivAt_neg v)).congr_deriv (by rw [smul_eq_mul]; ring)
    have h4 := h3.div h1 hRnv
    refine h4.congr_deriv ?_
    rw [hodev, hodev', hoddv]
    field_simp
    ring
  have h00 : (0:ℂ) ∈ ball (0:ℂ) ε := mem_ball_self hε
  filter_upwards [ball_mem_nhds (0:ℂ) hε] with v hv
  have := (Metric.isOpen_ball (x := (0:ℂ)) (ε := ε)).is_const_of_deriv_eq_zero
    (f := fun x => R (-x) / R x) (convex_ball (0:ℂ) ε).isPreconnected
    (fun v hv => (hder v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hder v hv).deriv) hv h00
  simp only [neg_zero, div_self hR0'] at this
  have hRv : R v ≠ 0 := (hball v hv).2.1
  field_simp at this
  exact this

theorem s_odd {s Γ : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0) (hs0 : s 0 = 0) (hds0 : deriv s 0 ≠ 0)
    (hΓ : AnalyticAt ℂ Γ 0) (hodd : ∀ᶠ v in 𝓝 (0:ℂ), Γ (-v) = -Γ v)
    (hG : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kc (s v) * deriv s v = 2 / v + Γ v) :
    ∀ᶠ v in 𝓝 (0:ℂ), s (-v) = -s v := by
  obtain ⟨R, hRa, hR0, hNR, hReven⟩ := R_even hsa hs0 hds0 hΓ hodd hG
  have hsmall : ∀ᶠ v in 𝓝 (0:ℂ), ‖s v‖ < 1 / 2 := by
    have : Tendsto (fun v => ‖s v‖) (𝓝 0) (𝓝 0) := by
      simpa [hs0] using hsa.continuousAt.norm.tendsto
    exact this.eventually (gt_mem_nhds (by norm_num))
  have hneg : Tendsto (fun v : ℂ => -v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℂ))
  filter_upwards [hReven, hsmall, hneg.eventually hsmall] with v hR h1 h2
  have hN : Nf s (-v) = -Nf s v := by
    rw [hNR, hNR, hR]; ring
  set X := Complex.exp (s v / 2) with hX
  set Y := Complex.exp (s (-v) / 2) with hY
  have hXne : X ≠ 0 := Complex.exp_ne_zero _
  have hYne : Y ≠ 0 := Complex.exp_ne_zero _
  have hXi : Complex.exp (-(s v) / 2) = X⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hYi : Complex.exp (-(s (-v)) / 2) = Y⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  unfold Nf at hN
  rw [hXi, hYi] at hN
  have hfac : (X + Y) * (X * Y - 1) = 0 := by
    field_simp at hN
    linear_combination hN
  have hXYne : X + Y ≠ 0 := by
    intro h
    have hYX : Y = -X := by linear_combination h
    have h1' : Complex.exp (s (-v) - s v) = 1 := by
      have : Complex.exp (s (-v) - s v) = (Y / X) ^ 2 := by
        rw [div_pow, hX, hY, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
          ← Complex.exp_sub]; congr 1; push_cast; ring
      rw [this, hYX]; field_simp
    have hsm : ‖s (-v) - s v‖ < 1 := by
      calc ‖s (-v) - s v‖ ≤ ‖s (-v)‖ + ‖s v‖ := norm_sub_le _ _
        _ < 1 := by linarith
    have hz : s (-v) - s v = 0 := by
      by_contra hne
      exact exp_ne_one_small hne hsm h1'
    have : Y = X := by
      rw [hX, hY]; congr 1
      have : s (-v) = s v := by linear_combination hz
      rw [this]
    rw [this] at hYX
    have : X = 0 := by linear_combination hYX / 2
    exact hXne this
  have hXY : X * Y = 1 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h hXYne
    · linear_combination h
  have hexp : Complex.exp ((s v + s (-v)) / 2) = 1 := by
    rw [← hXY, hX, hY, ← Complex.exp_add]; congr 1; ring
  have hsm : ‖(s v + s (-v)) / 2‖ < 1 := by
    rw [norm_div]
    have : ‖s v + s (-v)‖ ≤ ‖s v‖ + ‖s (-v)‖ := norm_add_le _ _
    have h2' : ‖(2:ℂ)‖ = 2 := by simp
    rw [h2']; linarith
  have hz : (s v + s (-v)) / 2 = 0 := by
    by_contra hne
    exact exp_ne_one_small hne hsm hexp
  linear_combination 2 * hz

end JeffriesDiceTournaments.Ties
end SolTiesFile22

section SolTiesFile23

/-!
# Jeffries dice ties: the aperiodic centered dichotomy

`aperiodic_dichotomy`: for a finitely supported law `p` with unit mass, mean `0`, positive
variance and aperiodic support, there is an analytic `Γ` at `0` (the regular part of the kernel in
the coordinate `F = 1 + w²`) such that either `Im (i Γ(i x)) = 0` for all small real `x`
(all even Taylor coefficients of `Γt` vanish) or `imbalance S p n ≠ 0` for all large `n`.
-/

open Complex Filter Topology Set Metric

namespace JeffriesDiceTournaments.Ties

/-- Facts about the coordinate inverse `s` and the pole remainder `Γ`. -/
def LocalFacts (S : Finset ℤ) (p : ℤ → ℝ) (s Γ : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ s 0 ∧ s 0 = 0 ∧ deriv s 0 ≠ 0 ∧ AnalyticAt ℂ Γ 0 ∧
    (∀ᶠ v in 𝓝 (0:ℂ), s (starRingEnd ℂ v) = starRingEnd ℂ (s v)) ∧
    (∀ᶠ v in 𝓝 (0:ℂ), Fcx S p 0 (s v) = 1 + v ^ 2) ∧
    (∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kc (s v) * deriv s v = 2 / v + Γ v)

/-- Data of the local analysis: coordinates and the analytic pole remainder `Γ`. -/
theorem local_data (S : Finset ℤ) (p : ℤ → ℝ) (hsum : ∑ z ∈ S, p z = 1)
    (hmean : ∑ z ∈ S, z * p z = 0) (hvar : 0 < ∑ z ∈ S, p z * (z:ℝ) ^ 2) :
    ∃ (w s Γ : ℂ → ℂ) (c : ℝ), 0 < c ∧ AnalyticAt ℂ w 0 ∧ AnalyticAt ℂ Γ 0 ∧ w 0 = 0 ∧
      deriv w 0 = (c : ℂ) ∧
      (∀ᶠ θ : ℝ in 𝓝[>] 0, Wp w θ ∈ slitPlane ∧ HasDerivAt (Wp w) (deriv w ((θ:ℂ) * I)) θ ∧
        ∀ n : ℕ, (Real.cos (θ / 2) / Real.sin (θ / 2)) * (phi S p θ ^ n).im =
          ((2 / Wp w θ + (fun z : ℂ => I * Γ (I * z)) (Wp w θ)) * deriv w ((θ:ℂ) * I) *
            (1 - Wp w θ ^ 2) ^ n).im) ∧ LocalFacts S p s Γ := by
  have hmean' : ∑ y ∈ S, p y * ((y : ℝ) - 0) = 0 := by
    have : ∑ y ∈ S, p y * ((y : ℝ) - 0) = ∑ z ∈ S, (z:ℝ) * p z := by
      refine Finset.sum_congr rfl fun y _ => ?_; ring
    rw [this]; exact_mod_cast hmean
  have hvar' : 0 < ∑ y ∈ S, p y * ((y : ℝ) - 0) ^ 2 := by simpa using hvar
  obtain ⟨w, s, hwa, hsa, hw0, hs0, hwd, hF, hws, hsw, hFs, hwc, hsc⟩ :=
    coordinate_for_law S p 0 hsum hmean' hvar'
  set c := Real.sqrt ((∑ y ∈ S, p y * ((y : ℝ) - 0) ^ 2) / 2) with hcdef
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hwder : HasDerivAt w (c : ℂ) 0 := by
    have := hwa.differentiableAt.hasDerivAt; rwa [hwd] at this
  have hsd : HasDerivAt s (deriv s 0) (w 0) := by
    rw [hw0]; exact hsa.differentiableAt.hasDerivAt
  have hprod := inverse_deriv_mul hwder hsd hsw
  have hds0 : deriv s 0 ≠ 0 := by
    intro h; rw [h, zero_mul] at hprod; exact zero_ne_one hprod
  obtain ⟨k, hka, hkeq⟩ := Kc_pole
  obtain ⟨Γ, hΓa, hpole⟩ := pole_part hsa hs0 hds0 hka
  have hex := exp_s_ne_one hsa hs0 hds0
  have hex' : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → s v ≠ 0 ∧ Complex.exp (s v) ≠ 1 := by
    exact eventually_nhdsWithin_iff.mp hex
  refine ⟨w, s, Γ, c, hc, hwa, hΓa, hw0, hwd,
    pointwise_eventually S p hc hwa hsa hw0 hwd hF hsw hkeq hpole,
    hsa, hs0, hds0, hΓa, hsc, hFs, ?_⟩
  filter_upwards [hpole, hex'] with v h1 h2 hv
  have := h2 hv
  rw [hkeq (s v) this.1 this.2, h1 hv] 

/-- Continuity of the integrand `θ ↦ E[Z(S_n, θ)]`. -/
theorem continuous_EZ (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) :
    Continuous (fun θ : ℝ => E S p n (fun m => Z m θ)) := by
  unfold E
  exact continuous_finsetSum _ (fun f _ => continuous_const.mul (continuous_Z _))

/-- Dichotomy for aperiodic centered laws. -/
theorem aperiodic_dichotomy (S : Finset ℤ) (p : ℤ → ℝ) (hn : ∀ z, 0 ≤ p z)
    (hsum : ∑ z ∈ S, p z = 1) (hmean : ∑ z ∈ S, z * p z = 0)
    (hvar : 0 < ∑ z ∈ S, p z * (z:ℝ) ^ 2) (hap : Aperiodic S p) :
    ∃ s Γ : ℂ → ℂ, LocalFacts S p s Γ ∧
      ((∀ᶠ x : ℝ in 𝓝 0, (I * Γ (I * (x : ℂ))).im = 0) ∨
        ∀ᶠ n : ℕ in atTop, imbalance S p n ≠ 0) := by
  obtain ⟨w, s, Γ, c, hc, hwa, hΓa, hw0, hwd, hev, hfacts⟩ := local_data S p hsum hmean hvar
  refine ⟨s, Γ, hfacts, ?_⟩
  by_cases hvan : ∀ᶠ x : ℝ in 𝓝 0, (I * Γ (I * (x : ℂ))).im = 0
  · exact Or.inl hvan
  refine Or.inr ?_
  set Γt : ℂ → ℂ := fun z => I * Γ (I * z) with hΓtdef
  have hΓt : AnalyticAt ℂ Γt 0 :=
    analyticAt_const.mul (hΓa.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp))
  obtain ⟨m, a, B, r0, ha, hr0, hB0, hbd⟩ := im_leading hΓt hvan
  obtain ⟨ρ0, hρ0, hanal⟩ := hΓt.exists_ball_analyticOnNhd
  have hdiff : DifferentiableOn ℂ Γt (ball 0 ρ0) := hanal.differentiableOn
  have hwder : HasDerivAt w (c : ℂ) 0 := by
    have := hwa.differentiableAt.hasDerivAt; rwa [hwd] at this
  have hW0 := Wp_tendsto_zero hw0 hwa.continuousAt
  have harg := Wp_arg_tendsto hc hw0 hwder
  have hu : Tendsto (fun θ : ℝ => (θ:ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun θ : ℝ => (θ:ℂ) * I) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hW'c : ∀ᶠ θ : ℝ in 𝓝[>] 0, ContinuousAt (fun θ : ℝ => deriv w ((θ:ℂ) * I)) θ := by
    filter_upwards [hu.eventually hwa.deriv.eventually_analyticAt] with θ hθ
    exact ContinuousAt.comp (f := fun θ : ℝ => (θ:ℂ) * I) hθ.continuousAt
      (by fun_prop : Continuous (fun θ : ℝ => (θ:ℂ) * I)).continuousAt
  set rr : ℝ := min ρ0 (min r0 (1 / 2)) with hrr
  have hrrpos : 0 < rr := lt_min hρ0 (lt_min hr0 (by norm_num))
  have e1 : ∀ᶠ θ : ℝ in 𝓝[>] 0, ‖Wp w θ‖ < rr := by
    filter_upwards [hW0.eventually (ball_mem_nhds (0:ℂ) hrrpos)] with θ hθ
    simpa using hθ
  have e2 : ∀ᶠ θ : ℝ in 𝓝[>] 0, |(Wp w θ).arg| ≤ Real.pi / 6 := by
    filter_upwards [harg.eventually (ball_mem_nhds (0:ℝ) (by positivity : 0 < Real.pi / 6))] with θ hθ
    rw [Real.dist_eq, sub_zero] at hθ; exact hθ.le
  have e3 : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < Real.pi :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds Real.pi_pos)
  have hall := hev.and (hW'c.and (e1.and (e2.and e3)))
  obtain ⟨θ1, hθ1pos, hθ1sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hall
  have hθ1 : (0:ℝ) < θ1 := hθ1pos
  have hθ1m : θ1 ∈ Ioc (0:ℝ) θ1 := ⟨hθ1, le_rfl⟩
  have hWd : ∀ θ ∈ Ioc 0 θ1, HasDerivAt (Wp w) (deriv w ((θ:ℂ) * I)) θ :=
    fun θ hθ => (hθ1sub hθ).1.2.1
  have hW'cont : ContinuousOn (fun θ : ℝ => deriv w ((θ:ℂ) * I)) (Ioc 0 θ1) :=
    fun θ hθ => (hθ1sub hθ).2.1.continuousWithinAt
  have hnorm : ∀ θ ∈ Ioc 0 θ1, ‖Wp w θ‖ < rr := fun θ hθ => (hθ1sub hθ).2.2.1
  have hball : ∀ θ ∈ Ioc 0 θ1, Wp w θ ∈ ball (0:ℂ) ρ0 := fun θ hθ => by
    rw [mem_ball_zero_iff]; exact lt_of_lt_of_le (hnorm θ hθ) (min_le_left _ _)
  have hslit : ∀ θ ∈ Ioc 0 θ1, Wp w θ ∈ slitPlane := fun θ hθ => (hθ1sub hθ).1.1
  set r : ℝ := ‖Wp w θ1‖ with hrdef
  have hrpos : 0 < r := norm_pos_iff.mpr (slitPlane_ne_zero (hslit θ1 hθ1m))
  have hrrr : r < rr := hnorm θ1 hθ1m
  have hrρ : r < ρ0 := lt_of_lt_of_le hrrr (min_le_left _ _)
  have hrr0 : r < r0 := lt_of_lt_of_le hrrr ((min_le_right _ _).trans (min_le_left _ _))
  have hrhalf : r ≤ 1 / 2 :=
    (lt_of_lt_of_le hrrr ((min_le_right _ _).trans (min_le_right _ _))).le
  have hα : |(Wp w θ1).arg| ≤ Real.pi / 6 := (hθ1sub hθ1m).2.2.2.1
  have hθ1π : θ1 ≤ Real.pi := (hθ1sub hθ1m).2.2.2.2.le
  obtain ⟨Cg, hCg⟩ := (isCompact_sphere (0:ℂ) r).exists_bound_of_continuousOn
    (hdiff.continuousOn.mono (fun τ hτ => by
      rw [mem_sphere_zero_iff_norm] at hτ
      rw [mem_ball_zero_iff, hτ]; exact hrρ))
  have hG : ∀ τ : ℂ, ‖τ‖ = r → ‖Γt τ‖ ≤ Cg := fun τ hτ => hCg τ (by rwa [mem_sphere_zero_iff_norm])
  have hCg0 : 0 ≤ Cg := le_trans (norm_nonneg _) (hG r (by simp [abs_of_pos hrpos]))
  have hloc : ∀ n : ℕ, ∃ Q : ℝ, |Q| ≤ |(Wp w θ1).arg| * (2 + Cg * r) * (1 - 3 / 8 * r ^ 2) ^ n ∧
      (∫ θ in (0:ℝ)..θ1, E S p n (fun m => Z m θ)) =
        (∫ η in (0:ℝ)..r, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) + Q := by
    intro n
    refine local_decomposition hdiff n hθ1 hWd hW'cont hball hslit hW0 harg hrhalf hα hG
      (continuous_EZ S p n) (fun θ hθ => ?_)
    have hθpos : 0 < θ := hθ.1
    have hsin : Real.sin (θ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith [hθ.2, (hθ1sub hθ1m).2.2.2.2])).ne'
    rw [E_Z_eq S p n θ hsin, E_sin_eq_im]
    exact (hθ1sub hθ).1.2.2 n
  choose Q hQ1 hQ2 using hloc
  have hsep : ∀ θ ∈ Icc θ1 Real.pi, ∃ z ∈ S, ∃ z' ∈ S, p z ≠ 0 ∧ p z' ≠ 0 ∧
      Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I) ≠ Complex.exp (((z' : ℝ) * θ : ℝ) * Complex.I) :=
    fun θ hθ => sep_of_aperiodic hsum hap (lt_of_lt_of_le hθ1 hθ.1)
      (by linarith [hθ.2, Real.pi_pos])
  obtain ⟨ρt, hρt0, hρt1, htail⟩ := tail_bound hn hsum hθ1 hθ1π hsep
  set T : ℕ → ℝ := fun n => ∫ θ in θ1..Real.pi, (Real.cos (θ / 2) / Real.sin (θ / 2)) *
          E S p n (fun m => Real.sin (m * θ)) with hT
  have hdec : ∀ n : ℕ, imbalance S p n = (1 / Real.pi) *
      ((∫ η in (0:ℝ)..r, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) + (Q n + T n)) := by
    intro n
    rw [imbalance_eq_integral]
    congr 1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_EZ S p n).intervalIntegrable (μ := MeasureTheory.volume) 0 θ1)
      ((continuous_EZ S p n).intervalIntegrable (μ := MeasureTheory.volume) θ1 Real.pi)
    rw [← hsplit, hQ2 n]
    have : ∫ θ in θ1..Real.pi, E S p n (fun m => Z m θ) = T n := by
      refine intervalIntegral.integral_congr (fun θ hθ => ?_)
      rw [Set.uIcc_of_le hθ1π] at hθ
      have hsin : Real.sin (θ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
        (by linarith [hθ.2, Real.pi_pos])).ne'
      exact E_Z_eq S p n θ hsin
    rw [this]; ring
  set ρ : ℝ := max (1 - 3 / 8 * r ^ 2) ρt with hρdef
  have hρ0 : 0 ≤ ρ := le_trans hρt0 (le_max_right _ _)
  have hρ1 : ρ < 1 := max_lt (by nlinarith [sq_nonneg r]) hρt1
  have hq0 : 0 ≤ 1 - 3 / 8 * r ^ 2 := by nlinarith [sq_nonneg r]
  have hE : ∀ n : ℕ, |Q n + T n| ≤ (|(Wp w θ1).arg| * (2 + Cg * r) + (Real.pi - θ1) / Real.sin (θ1 / 2)) *
      ρ ^ n := by
    intro n
    have h1 := hQ1 n
    have h2 := htail n
    have h3 : (1 - 3 / 8 * r ^ 2) ^ n ≤ ρ ^ n := pow_le_pow_left₀ hq0 (le_max_left _ _) n
    have h4 : ρt ^ n ≤ ρ ^ n := pow_le_pow_left₀ hρt0 (le_max_right _ _) n
    have hk1 : 0 ≤ |(Wp w θ1).arg| * (2 + Cg * r) := by positivity
    have hk2 : 0 ≤ (Real.pi - θ1) / Real.sin (θ1 / 2) := by
      apply div_nonneg (by linarith)
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).le
    calc |Q n + T n| ≤ |Q n| + |T n| := abs_add_le _ _
      _ ≤ |(Wp w θ1).arg| * (2 + Cg * r) * ρ ^ n + (Real.pi - θ1) / Real.sin (θ1 / 2) * ρ ^ n := by
        apply add_le_add
        · calc |Q n| ≤ |(Wp w θ1).arg| * (2 + Cg * r) * (1 - 3 / 8 * r ^ 2) ^ n := h1
            _ ≤ _ := mul_le_mul_of_nonneg_left h3 hk1
        · calc |T n| ≤ (Real.pi - θ1) / Real.sin (θ1 / 2) * ρt ^ n := h2
            _ ≤ _ := mul_le_mul_of_nonneg_left h4 hk2
      _ = _ := by ring
  have hcont : ContinuousOn (fun η : ℝ => (Γt (η : ℂ)).im) (Icc 0 r) := by
    have : ContinuousOn (fun η : ℝ => Γt (η : ℂ)) (Icc 0 r) :=
      hdiff.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun η hη => by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hη.1]
        exact lt_of_le_of_lt hη.2 hrρ)
    exact Complex.continuous_im.comp_continuousOn this
  have hfin := eventually_ne_zero_of_leading (h := fun η : ℝ => (Γt (η : ℂ)).im) (m := m) (a := a)
    (B := B) (r := r) ha hrpos (by linarith) hcont
    (fun η hη => hbd η ⟨hη.1, le_trans hη.2 hrr0.le⟩) (fun n => Q n + T n) hρ0 hρ1 hE
  filter_upwards [hfin] with n hn
  rw [hdec n]
  exact mul_ne_zero (by positivity) hn

end JeffriesDiceTournaments.Ties
end SolTiesFile23

section SolTiesFile24

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace JeffriesDiceTournaments.Ties

/-- Folded kernel for a threshold with fractional part `β`: `(coth(u/2) + e) e^{-β u}`, `e = [β ≠ 0]`. -/
noncomputable def Kb (β : ℝ) (u : ℂ) : ℂ :=
  (Kc u + (if β ≠ 0 then 1 else 0)) * Complex.exp (-(β : ℂ) * u)

theorem Kb_zero (u : ℂ) : Kb 0 u = Kc u := by simp [Kb]

/-- `Kb β u = 2/u + k u` with `k` analytic at `0`. -/
theorem Kb_pole (β : ℝ) : ∃ k : ℂ → ℂ, AnalyticAt ℂ k 0 ∧ ∀ u : ℂ, u ≠ 0 → Complex.exp u ≠ 1 →
    Kb β u = 2 / u + k u := by
  obtain ⟨k0, hk0, hk0eq⟩ := Kc_pole
  -- k = 2 (e^{-βu} - 1)/u + (k0 + e) e^{-βu}
  have hE : AnalyticAt ℂ (fun u : ℂ => Complex.exp (-(β : ℂ) * u) - 1) 0 :=
    (analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)).sub analyticAt_const
  obtain ⟨q, hq, -, hqeq⟩ := exists_divisor hE (by simp)
  refine ⟨fun u => 2 * q u + (k0 u + (if β ≠ 0 then 1 else 0)) * Complex.exp (-(β : ℂ) * u),
    ?_, fun u hu hu1 => ?_⟩
  · exact (analyticAt_const.mul hq).add ((hk0.add analyticAt_const).mul
      (analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)))
  · unfold Kb
    rw [hk0eq u hu hu1]
    have h := hqeq u
    have key : ∀ (E c : ℂ), E = 1 + u * q u →
        (2 / u + k0 u + c) * E = 2 / u + (2 * q u + (k0 u + c) * E) := by
      intro E c hE
      subst hE
      field_simp
      ring
    exact key _ _ (by linear_combination h)

theorem Kb_conj (β : ℝ) (u : ℂ) : Kb β (conj u) = conj (Kb β u) := by
  unfold Kb
  rw [map_mul, map_add, Kc_conj, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]
  simp only [apply_ite conj, map_one, map_zero]

end JeffriesDiceTournaments.Ties
end SolTiesFile24

section SolTiesFile25

/-!
# Jeffries dice ties: local analysis for a general kernel

`pointwise_eventually_gen` and `local_dichotomy_gen`: for a centered law `(R, q, μ)` of unit mass
and positive variance and a kernel `Kern = 2/u + k(u)` with `k` analytic, if the integrands `g n`
satisfy `g n θ = Im (i Kern(iθ) F(iθ)^n)` for `n ∈ Nset` and `θ ∈ (0, π)`, with an exponentially
small tail `∫_δ^π g n` on `Nset`, then either `Im (i Γ(i x)) = 0` for all small real `x`, or
`Imb n ≠ 0` for all large `n ∈ Nset`.
-/

open Complex Filter Topology Set Metric

namespace JeffriesDiceTournaments.Ties

theorem pointwise_eventually_gen (R : Finset ℤ) (q : ℤ → ℝ) (μ : ℝ) (Kern : ℂ → ℂ)
    {w s k Γ : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hwa : AnalyticAt ℂ w 0) (hsa : AnalyticAt ℂ s 0) (hw0 : w 0 = 0)
    (hwd : deriv w 0 = (c : ℂ))
    (hF : ∀ u, Fcx R q μ u = 1 + w u ^ 2) (hsw : ∀ᶠ u in 𝓝 (0:ℂ), s (w u) = u)
    (hk : ∀ u : ℂ, u ≠ 0 → Complex.exp u ≠ 1 → Kern u = 2 / u + k u)
    (hpole : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → (2 / s v + k (s v)) * deriv s v = 2 / v + Γ v) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, Wp w θ ∈ slitPlane ∧ HasDerivAt (Wp w) (deriv w ((θ:ℂ) * I)) θ ∧
      ∀ n : ℕ, (I * Kern ((θ:ℂ) * I) * Fcx R q μ ((θ:ℂ) * I) ^ n).im =
        ((2 / Wp w θ + (fun z : ℂ => I * Γ (I * z)) (Wp w θ)) * deriv w ((θ:ℂ) * I) *
          (1 - Wp w θ ^ 2) ^ n).im := by
  have hu : Tendsto (fun θ : ℝ => (θ:ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun θ : ℝ => (θ:ℂ) * I) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hwcont : ContinuousAt w 0 := hwa.continuousAt
  have hv : Tendsto (fun θ : ℝ => w ((θ:ℂ) * I)) (𝓝[>] 0) (𝓝 0) := by
    have := hwcont.tendsto.comp hu
    rwa [hw0] at this
  have hwder : HasDerivAt w (c : ℂ) 0 := by
    have := hwa.differentiableAt.hasDerivAt; rwa [hwd] at this
  have hslit := Wp_slit hc hw0 hwder
  have e1 := hu.eventually hsw
  have e2 := hu.eventually hsw.eventually_nhds
  have e3 := hu.eventually hwa.eventually_analyticAt
  have e4 := hv.eventually hsa.eventually_analyticAt
  have e5 := hv.eventually hpole
  have e6 : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < 2 * Real.pi :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by positivity))
  filter_upwards [hslit, e1, e2, e3, e4, e5, e6, self_mem_nhdsWithin] with θ h1 h2 h3 h4 h5 h6 h7 h8
  have hθ : (0:ℝ) < θ := h8
  have hwd' : HasDerivAt w (deriv w ((θ:ℂ) * I)) ((θ:ℂ) * I) := h4.differentiableAt.hasDerivAt
  refine ⟨h1, hasDerivAt_Wp hwd', fun n => ?_⟩
  set v := w ((θ:ℂ) * I) with hvdef
  have hsd : HasDerivAt s (deriv s v) v := h5.differentiableAt.hasDerivAt
  have hD := inverse_deriv_mul hwd' hsd h3
  have hvne : v ≠ 0 := by
    have : Wp w θ ≠ 0 := slitPlane_ne_zero h1
    intro h0; apply this; simp [Wp, ← hvdef, h0]
  have hexp : Complex.exp ((θ:ℂ) * I) ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hθI : (θ:ℂ) = 2 * Real.pi * m := by
      exact mul_right_cancel₀ Complex.I_ne_zero (by rw [hm]; ring)
    have hθr : θ = 2 * Real.pi * m := by exact_mod_cast hθI
    have hm0 : (0:ℝ) < m := by
      by_contra hneg; push Not at hneg; nlinarith [Real.pi_pos]
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show (1:ℤ) ≤ m by exact_mod_cast hm0)
    nlinarith [Real.pi_pos]
  have hθne : (θ:ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hθ.ne') Complex.I_ne_zero
  have hK : Kern ((θ:ℂ) * I) = 2 / ((θ:ℂ) * I) + k ((θ:ℂ) * I) := hk _ hθne hexp
  have hpv := h6 hvne
  rw [h2] at hpv
  have hKD : Kern ((θ:ℂ) * I) * deriv s v = 2 / v + Γ v := by rw [hK, ← hpv]
  have halg := integrand_algebra (K := Kern ((θ:ℂ) * I)) (F := Fcx R q μ ((θ:ℂ) * I))
    (D := deriv s v) (w' := deriv w ((θ:ℂ) * I)) (Γ := Γ) n hvne hKD hD (by rw [hF])
  have hW : Wp w θ = -I * v := rfl
  rw [hW, ← halg]

/-- Facts about the coordinate inverse and the pole remainder, for a general kernel. -/
def LocalFactsG (Kern : ℂ → ℂ) (R : Finset ℤ) (q : ℤ → ℝ) (μ : ℝ) (s Γ : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ s 0 ∧ s 0 = 0 ∧ deriv s 0 ≠ 0 ∧ AnalyticAt ℂ Γ 0 ∧
    (∀ᶠ v in 𝓝 (0:ℂ), s (starRingEnd ℂ v) = starRingEnd ℂ (s v)) ∧
    (∀ᶠ v in 𝓝 (0:ℂ), Fcx R q μ (s v) = 1 + v ^ 2) ∧
    (∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kern (s v) * deriv s v = 2 / v + Γ v) ∧
    ∃ (w : ℂ → ℂ) (c : ℝ), 0 < c ∧ AnalyticAt ℂ w 0 ∧ w 0 = 0 ∧ deriv w 0 = (c : ℂ) ∧
      (∀ u, Fcx R q μ u = 1 + w u ^ 2) ∧ (∀ᶠ v in 𝓝 (0:ℂ), w (s v) = v) ∧
      (∀ᶠ u in 𝓝 (0:ℂ), s (w u) = u) ∧
      (∀ᶠ u in 𝓝 (0:ℂ), w (starRingEnd ℂ u) = starRingEnd ℂ (w u))

/-- Local analysis for a general kernel with principal part `2/u`. -/
theorem local_dichotomy_gen (R : Finset ℤ) (q : ℤ → ℝ) (μ : ℝ) (Kern : ℂ → ℂ)
    (hsum : ∑ y ∈ R, q y = 1) (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0)
    (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2)
    (hkp : ∃ k : ℂ → ℂ, AnalyticAt ℂ k 0 ∧ ∀ u : ℂ, u ≠ 0 → Complex.exp u ≠ 1 →
      Kern u = 2 / u + k u)
    (Imb : ℕ → ℝ) (g : ℕ → ℝ → ℝ) (hgc : ∀ n, Continuous (g n)) (Nset : ℕ → Prop)
    (hgK : ∀ n, Nset n → ∀ (θ : ℝ), 0 < θ → θ < Real.pi →
      g n θ = (I * Kern ((θ:ℂ) * I) * Fcx R q μ ((θ:ℂ) * I) ^ n).im)
    (hImb : ∀ n, Imb n = (1 / Real.pi) * ∫ θ in (0:ℝ)..Real.pi, g n θ)
    (htail : ∀ δ : ℝ, 0 < δ → δ ≤ Real.pi → ∃ ρ K : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ K ∧
      ∀ n, Nset n → |∫ θ in δ..Real.pi, g n θ| ≤ K * ρ ^ n) :
    ∃ s Γ : ℂ → ℂ, LocalFactsG Kern R q μ s Γ ∧
      ((∀ᶠ x : ℝ in 𝓝 0, (I * Γ (I * (x : ℂ))).im = 0) ∨
        ∀ᶠ n : ℕ in atTop, Nset n → Imb n ≠ 0) := by
  classical
  obtain ⟨w, s, hwa, hsa, hw0, hs0, hwd, hF, hws, hsw, hFs, hwc, hsc⟩ :=
    coordinate_for_law R q μ hsum hmean hvar
  set c := Real.sqrt ((∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) / 2) with hcdef
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hwder : HasDerivAt w (c : ℂ) 0 := by
    have := hwa.differentiableAt.hasDerivAt; rwa [hwd] at this
  have hsd : HasDerivAt s (deriv s 0) (w 0) := by
    rw [hw0]; exact hsa.differentiableAt.hasDerivAt
  have hprod := inverse_deriv_mul hwder hsd hsw
  have hds0 : deriv s 0 ≠ 0 := by
    intro h; rw [h, zero_mul] at hprod; exact zero_ne_one hprod
  obtain ⟨k, hka, hkeq⟩ := hkp
  obtain ⟨Γ, hΓa, hpole⟩ := pole_part hsa hs0 hds0 hka
  have hex := exp_s_ne_one hsa hs0 hds0
  have hex' : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → s v ≠ 0 ∧ Complex.exp (s v) ≠ 1 := by
    exact eventually_nhdsWithin_iff.mp hex
  have hev := pointwise_eventually_gen R q μ Kern hc hwa hsa hw0 hwd hF hsw hkeq hpole
  have hfacts : LocalFactsG Kern R q μ s Γ := by
    refine ⟨hsa, hs0, hds0, hΓa, hsc, hFs, ?_, w, c, hc, hwa, hw0, hwd, hF, hws, hsw, hwc⟩
    filter_upwards [hpole, hex'] with v h1 h2 hv
    have := h2 hv
    rw [hkeq (s v) this.1 this.2, h1 hv]
  refine ⟨s, Γ, hfacts, ?_⟩
  by_cases hvan : ∀ᶠ x : ℝ in 𝓝 0, (I * Γ (I * (x : ℂ))).im = 0
  · exact Or.inl hvan
  refine Or.inr ?_
  set Γt : ℂ → ℂ := fun z => I * Γ (I * z) with hΓtdef
  have hΓt : AnalyticAt ℂ Γt 0 :=
    analyticAt_const.mul (hΓa.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp))
  obtain ⟨m, a, B, r0, ha, hr0, hB0, hbd⟩ := im_leading hΓt hvan
  obtain ⟨ρ0, hρ0, hanal⟩ := hΓt.exists_ball_analyticOnNhd
  have hdiff : DifferentiableOn ℂ Γt (ball 0 ρ0) := hanal.differentiableOn
  have hW0 := Wp_tendsto_zero hw0 hwa.continuousAt
  have harg := Wp_arg_tendsto hc hw0 hwder
  have hu : Tendsto (fun θ : ℝ => (θ:ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun θ : ℝ => (θ:ℂ) * I) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hW'c : ∀ᶠ θ : ℝ in 𝓝[>] 0, ContinuousAt (fun θ : ℝ => deriv w ((θ:ℂ) * I)) θ := by
    filter_upwards [hu.eventually hwa.deriv.eventually_analyticAt] with θ hθ
    exact ContinuousAt.comp (f := fun θ : ℝ => (θ:ℂ) * I) hθ.continuousAt
      (by fun_prop : Continuous (fun θ : ℝ => (θ:ℂ) * I)).continuousAt
  set rr : ℝ := min ρ0 (min r0 (1 / 2)) with hrr
  have hrrpos : 0 < rr := lt_min hρ0 (lt_min hr0 (by norm_num))
  have e1 : ∀ᶠ θ : ℝ in 𝓝[>] 0, ‖Wp w θ‖ < rr := by
    filter_upwards [hW0.eventually (ball_mem_nhds (0:ℂ) hrrpos)] with θ hθ
    simpa using hθ
  have e2 : ∀ᶠ θ : ℝ in 𝓝[>] 0, |(Wp w θ).arg| ≤ Real.pi / 6 := by
    filter_upwards [harg.eventually (ball_mem_nhds (0:ℝ) (by positivity : 0 < Real.pi / 6))] with θ hθ
    rw [Real.dist_eq, sub_zero] at hθ; exact hθ.le
  have e3 : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < Real.pi :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds Real.pi_pos)
  have hall := hev.and (hW'c.and (e1.and (e2.and e3)))
  obtain ⟨θ1, hθ1pos, hθ1sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hall
  have hθ1 : (0:ℝ) < θ1 := hθ1pos
  have hθ1m : θ1 ∈ Ioc (0:ℝ) θ1 := ⟨hθ1, le_rfl⟩
  have hWd : ∀ θ ∈ Ioc 0 θ1, HasDerivAt (Wp w) (deriv w ((θ:ℂ) * I)) θ :=
    fun θ hθ => (hθ1sub hθ).1.2.1
  have hW'cont : ContinuousOn (fun θ : ℝ => deriv w ((θ:ℂ) * I)) (Ioc 0 θ1) :=
    fun θ hθ => (hθ1sub hθ).2.1.continuousWithinAt
  have hnorm : ∀ θ ∈ Ioc 0 θ1, ‖Wp w θ‖ < rr := fun θ hθ => (hθ1sub hθ).2.2.1
  have hball : ∀ θ ∈ Ioc 0 θ1, Wp w θ ∈ ball (0:ℂ) ρ0 := fun θ hθ => by
    rw [mem_ball_zero_iff]; exact lt_of_lt_of_le (hnorm θ hθ) (min_le_left _ _)
  have hslit : ∀ θ ∈ Ioc 0 θ1, Wp w θ ∈ slitPlane := fun θ hθ => (hθ1sub hθ).1.1
  set r : ℝ := ‖Wp w θ1‖ with hrdef
  have hrpos : 0 < r := norm_pos_iff.mpr (slitPlane_ne_zero (hslit θ1 hθ1m))
  have hrrr : r < rr := hnorm θ1 hθ1m
  have hrρ : r < ρ0 := lt_of_lt_of_le hrrr (min_le_left _ _)
  have hrr0 : r < r0 := lt_of_lt_of_le hrrr ((min_le_right _ _).trans (min_le_left _ _))
  have hrhalf : r ≤ 1 / 2 :=
    (lt_of_lt_of_le hrrr ((min_le_right _ _).trans (min_le_right _ _))).le
  have hα : |(Wp w θ1).arg| ≤ Real.pi / 6 := (hθ1sub hθ1m).2.2.2.1
  have hθ1π : θ1 < Real.pi := (hθ1sub hθ1m).2.2.2.2
  obtain ⟨Cg, hCg⟩ := (isCompact_sphere (0:ℂ) r).exists_bound_of_continuousOn
    (hdiff.continuousOn.mono (fun τ hτ => by
      rw [mem_sphere_zero_iff_norm] at hτ
      rw [mem_ball_zero_iff, hτ]; exact hrρ))
  have hG : ∀ τ : ℂ, ‖τ‖ = r → ‖Γt τ‖ ≤ Cg := fun τ hτ => hCg τ (by rwa [mem_sphere_zero_iff_norm])
  have hCg0 : 0 ≤ Cg := le_trans (norm_nonneg _) (hG r (by simp [abs_of_pos hrpos]))
  have hloc : ∀ n : ℕ, ∃ Q : ℝ, |Q| ≤ |(Wp w θ1).arg| * (2 + Cg * r) * (1 - 3 / 8 * r ^ 2) ^ n ∧
      (Nset n → (∫ θ in (0:ℝ)..θ1, g n θ) =
        (∫ η in (0:ℝ)..r, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) + Q) := by
    intro n
    by_cases hN : Nset n
    swap
    · refine ⟨0, ?_, fun h => absurd h hN⟩
      rw [abs_zero]
      have : 0 ≤ 1 - 3 / 8 * r ^ 2 := by nlinarith [sq_nonneg r]
      positivity
    have hgW : ∀ θ ∈ Ioc 0 θ1, g n θ = ((2 / Wp w θ + Γt (Wp w θ)) *
        deriv w ((θ:ℂ) * I) * (1 - Wp w θ ^ 2) ^ n).im := by
      intro θ hθ
      have hθpos : 0 < θ := hθ.1
      rw [hgK n hN θ hθpos (lt_of_le_of_lt hθ.2 hθ1π)]
      exact (hθ1sub hθ).1.2.2 n
    obtain ⟨Q, hQa, hQb⟩ := local_decomposition hdiff n hθ1 hWd hW'cont hball hslit hW0 harg
      hrhalf hα hG (hgc n) hgW
    exact ⟨Q, hQa, fun _ => hQb⟩
  choose Q hQ1 hQ2 using hloc
  obtain ⟨ρt, Kt, hρt0, hρt1, hKt, htl⟩ := htail θ1 hθ1 hθ1π.le
  set T : ℕ → ℝ := fun n => if Nset n then ∫ θ in θ1..Real.pi, g n θ else 0 with hT
  have hdec : ∀ n : ℕ, Nset n → Imb n = (1 / Real.pi) *
      ((∫ η in (0:ℝ)..r, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) + (Q n + T n)) := by
    intro n hN
    rw [hImb n]
    congr 1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hgc n).intervalIntegrable (μ := MeasureTheory.volume) 0 θ1)
      ((hgc n).intervalIntegrable (μ := MeasureTheory.volume) θ1 Real.pi)
    rw [← hsplit, hQ2 n hN]
    simp only [hT, hN, ↓reduceIte]; ring
  set ρ : ℝ := max (1 - 3 / 8 * r ^ 2) ρt with hρdef
  have hρ0 : 0 ≤ ρ := le_trans hρt0 (le_max_right _ _)
  have hρ1 : ρ < 1 := max_lt (by nlinarith [sq_nonneg r]) hρt1
  have hq0 : 0 ≤ 1 - 3 / 8 * r ^ 2 := by nlinarith [sq_nonneg r]
  have hE : ∀ n : ℕ, |Q n + T n| ≤ (|(Wp w θ1).arg| * (2 + Cg * r) + Kt) * ρ ^ n := by
    intro n
    have h1 := hQ1 n
    have h3 : (1 - 3 / 8 * r ^ 2) ^ n ≤ ρ ^ n := pow_le_pow_left₀ hq0 (le_max_left _ _) n
    have h4 : ρt ^ n ≤ ρ ^ n := pow_le_pow_left₀ hρt0 (le_max_right _ _) n
    have hk1 : 0 ≤ |(Wp w θ1).arg| * (2 + Cg * r) := by positivity
    have hT' : |T n| ≤ Kt * ρ ^ n := by
      by_cases hN : Nset n
      · simp only [hT, hN, ↓reduceIte]
        exact (htl n hN).trans (mul_le_mul_of_nonneg_left h4 hKt)
      · simp only [hT, hN, ↓reduceIte, abs_zero]
        positivity
    calc |Q n + T n| ≤ |Q n| + |T n| := abs_add_le _ _
      _ ≤ |(Wp w θ1).arg| * (2 + Cg * r) * ρ ^ n + Kt * ρ ^ n := by
        apply add_le_add
        · calc |Q n| ≤ |(Wp w θ1).arg| * (2 + Cg * r) * (1 - 3 / 8 * r ^ 2) ^ n := h1
            _ ≤ _ := mul_le_mul_of_nonneg_left h3 hk1
        · exact hT'
      _ = _ := by ring
  have hcont : ContinuousOn (fun η : ℝ => (Γt (η : ℂ)).im) (Icc 0 r) := by
    have : ContinuousOn (fun η : ℝ => Γt (η : ℂ)) (Icc 0 r) :=
      hdiff.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun η hη => by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hη.1]
        exact lt_of_le_of_lt hη.2 hrρ)
    exact Complex.continuous_im.comp_continuousOn this
  have hfin := eventually_ne_zero_of_leading (h := fun η : ℝ => (Γt (η : ℂ)).im) (m := m) (a := a)
    (B := B) (r := r) ha hrpos (by linarith) hcont
    (fun η hη => hbd η ⟨hη.1, le_trans hη.2 hrr0.le⟩) (fun n => Q n + T n) hρ0 hρ1 hE
  filter_upwards [hfin] with n hn hN
  rw [hdec n hN]
  exact mul_ne_zero (by positivity) hn

end JeffriesDiceTournaments.Ties
end SolTiesFile25

section SolTiesFile26

open Complex Filter Topology Set

namespace JeffriesDiceTournaments.Ties

section RealF
variable (R : Finset ℤ) (q : ℤ → ℝ) (μ : ℝ)

/-- The real centered moment generating function. -/
noncomputable def Fr (t : ℝ) : ℝ := ∑ y ∈ R, q y * Real.exp (((y : ℝ) - μ) * t)
noncomputable def Fr1 (t : ℝ) : ℝ := ∑ y ∈ R, q y * (((y : ℝ) - μ) * Real.exp (((y : ℝ) - μ) * t))
noncomputable def Fr2 (t : ℝ) : ℝ :=
  ∑ y ∈ R, q y * (((y : ℝ) - μ) ^ 2 * Real.exp (((y : ℝ) - μ) * t))

theorem hasDerivAt_exp_lin (b t : ℝ) :
    HasDerivAt (fun t => Real.exp (b * t)) (b * Real.exp (b * t)) t := by
  have := ((hasDerivAt_id t).const_mul b).exp
  simpa [mul_comm] using this

theorem hasDerivAt_Fr (t : ℝ) : HasDerivAt (Fr R q μ) (Fr1 R q μ t) t := by
  unfold Fr Fr1
  have := HasDerivAt.fun_sum (u := R) (A := fun y t => q y * Real.exp (((y : ℝ) - μ) * t))
    (A' := fun y => q y * (((y : ℝ) - μ) * Real.exp (((y : ℝ) - μ) * t)))
    (fun y _ => (hasDerivAt_exp_lin _ t).const_mul (q y))
  simpa using this

theorem hasDerivAt_Fr1 (t : ℝ) : HasDerivAt (Fr1 R q μ) (Fr2 R q μ t) t := by
  unfold Fr1 Fr2
  have := HasDerivAt.fun_sum (u := R) (A := fun y t => q y * (((y : ℝ) - μ) * Real.exp (((y : ℝ) - μ) * t)))
    (A' := fun y => q y * (((y : ℝ) - μ) ^ 2 * Real.exp (((y : ℝ) - μ) * t)))
    (fun y _ => ((hasDerivAt_exp_lin _ t).const_mul (((y : ℝ) - μ))).const_mul (q y) |>.congr_deriv (by ring))
  simpa using this

theorem deriv_Fr (t : ℝ) : deriv (Fr R q μ) t = Fr1 R q μ t := (hasDerivAt_Fr R q μ t).deriv

theorem analyticAt_Fr (t : ℝ) : AnalyticAt ℝ (Fr R q μ) t := by
  unfold Fr
  have : ∀ y ∈ R, AnalyticAt ℝ (fun t : ℝ => q y * Real.exp (((y : ℝ) - μ) * t)) t := fun y _ =>
    analyticAt_const.mul (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id))
  simpa using Finset.analyticAt_fun_sum R this

theorem Fcx_ofReal' (t : ℝ) : Fcx R q μ (t : ℂ) = (Fr R q μ t : ℂ) := by
  unfold Fcx Fr
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  rfl


theorem Fr_zero (hsum : ∑ y ∈ R, q y = 1) : Fr R q μ 0 = 1 := by
  simp [Fr, hsum]

theorem Fr1_zero (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0) : Fr1 R q μ 0 = 0 := by
  simp only [Fr1, mul_zero, Real.exp_zero, mul_one]; exact hmean

theorem Fr2_pos (hn : ∀ z, 0 ≤ q z) (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) (t : ℝ) :
    0 < Fr2 R q μ t := by
  unfold Fr2
  apply Finset.sum_pos'
  · intro y _; have := Real.exp_pos (((y : ℝ) - μ) * t); have := hn y; positivity
  · by_contra hcon
    push Not at hcon
    have h1 : ∀ y ∈ R, q y * ((y : ℝ) - μ) ^ 2 ≤ 0 := by
      intro y hy
      have h := hcon y hy
      have he := Real.exp_pos (((y : ℝ) - μ) * t)
      have : q y * (((y : ℝ) - μ) ^ 2 * Real.exp (((y : ℝ) - μ) * t)) =
          (q y * ((y : ℝ) - μ) ^ 2) * Real.exp (((y : ℝ) - μ) * t) := by ring
      rw [this] at h
      by_contra hh; push Not at hh
      nlinarith [mul_pos hh he]
    linarith [Finset.sum_nonpos h1]

theorem Fr1_neg_pos (hn : ∀ z, 0 ≤ q z) (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0)
    (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) :
    (∀ t, t < 0 → Fr1 R q μ t < 0) ∧ (∀ t, 0 < t → 0 < Fr1 R q μ t) := by
  have hmono : StrictMono (Fr1 R q μ) :=
    strictMono_of_deriv_pos (fun t => by rw [(hasDerivAt_Fr1 R q μ t).deriv]; exact Fr2_pos R q μ hn hvar t)
  have h0 := Fr1_zero R q μ hmean
  exact ⟨fun t ht => by have := hmono ht; rw [h0] at this; exact this,
    fun t ht => by have := hmono ht; rw [h0] at this; exact this⟩

theorem exists_pos_support (hn : ∀ z, 0 ≤ q z) (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0)
    (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) :
    (∃ y ∈ R, 0 < q y ∧ 0 < (y : ℝ) - μ) ∧ (∃ y ∈ R, 0 < q y ∧ (y : ℝ) - μ < 0) := by
  constructor
  · by_contra h
    push Not at h
    have hle : ∀ y ∈ R, q y * ((y : ℝ) - μ) ≤ 0 := by
      intro y hy
      rcases (hn y).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · exact mul_nonpos_of_nonneg_of_nonpos h0.le (h y hy h0)
    have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).mp hmean
    have : ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun y hy => by
        have := hz y hy
        calc q y * ((y : ℝ) - μ) ^ 2 = (q y * ((y : ℝ) - μ)) * ((y : ℝ) - μ) := by ring
          _ = 0 := by rw [this]; ring
    linarith
  · by_contra h
    push Not at h
    have hle : ∀ y ∈ R, 0 ≤ q y * ((y : ℝ) - μ) := by
      intro y hy
      rcases (hn y).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · exact mul_nonneg h0.le (h y hy h0)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hmean
    have : ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun y hy => by
        have := hz y hy
        calc q y * ((y : ℝ) - μ) ^ 2 = (q y * ((y : ℝ) - μ)) * ((y : ℝ) - μ) := by ring
          _ = 0 := by rw [this]; ring
    linarith

theorem Fr_ge_term (hn : ∀ z, 0 ≤ q z) {y : ℤ} (hy : y ∈ R) (t : ℝ) :
    q y * Real.exp (((y : ℝ) - μ) * t) ≤ Fr R q μ t := by
  unfold Fr
  exact Finset.single_le_sum (f := fun y => q y * Real.exp (((y : ℝ) - μ) * t))
    (fun y _ => mul_nonneg (hn y) (Real.exp_pos _).le) hy

theorem conv_Fr (hn : ∀ z, 0 ≤ q z) (hsum : ∑ y ∈ R, q y = 1)
    (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0)
    (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) : Conv (Fr R q μ) := by
  obtain ⟨hneg, hpos⟩ := Fr1_neg_pos R q μ hn hmean hvar
  obtain ⟨⟨yp, hyp, hqp, hbp⟩, ⟨ym, hym, hqm, hbm⟩⟩ := exists_pos_support R q μ hn hmean hvar
  refine ⟨analyticAt_Fr R q μ, Fr_zero R q μ hsum, fun u hu => ?_, fun u hu => ?_, ?_, ?_⟩
  · rw [deriv_Fr]; exact hneg u hu
  · rw [deriv_Fr]; exact hpos u hu
  · refine tendsto_atTop_mono (fun t => Fr_ge_term R q μ hn hyp t) ?_
    refine Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hbp) |>.const_mul_atTop hqp
  · refine tendsto_atTop_mono (fun t => Fr_ge_term R q μ hn hym t) ?_
    refine Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg hbm) |>.const_mul_atTop hqm


theorem deriv_Fcx_ofReal (t : ℝ) : deriv (Fcx R q μ) (t : ℂ) = (Fr1 R q μ t : ℂ) := by
  have hd : HasDerivAt (Fcx R q μ) (deriv (Fcx R q μ) (t : ℂ)) (t : ℂ) :=
    (differentiable_Fcx R q μ (t : ℂ)).hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => Fcx R q μ (y : ℂ)) (deriv (Fcx R q μ) (t : ℂ)) t :=
    hd.comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => ((Fr R q μ y : ℝ) : ℂ)) ((Fr1 R q μ t : ℝ) : ℂ) t :=
    (hasDerivAt_Fr R q μ t).ofReal_comp
  have h3 : (fun y : ℝ => Fcx R q μ (y : ℂ)) = fun y : ℝ => ((Fr R q μ y : ℝ) : ℂ) := by
    funext y; exact Fcx_ofReal' R q μ y
  rw [h3] at h1
  exact h1.unique h2

end RealF

set_option linter.deprecated false in
theorem Kb_ofReal {β : ℝ} (hβ : β ≠ 0) {t : ℝ} (ht : t ≠ 0) : Kb β (t : ℂ) = (kbR β t : ℂ) := by
  unfold Kb Kc kbR
  have h1 : Real.exp t - 1 ≠ 0 := exp_sub_one_ne ht
  have h1' : Complex.exp (t : ℂ) - 1 ≠ 0 := by
    have : ((Real.exp t - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1
    simpa using this
  rw [if_pos hβ]
  push_cast
  have e : Complex.exp ((1 - (β:ℂ)) * t) = Complex.exp t * Complex.exp (-(β:ℂ) * t) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e]
  field_simp
  ring

section Bridge
variable (R : Finset ℤ) (q : ℤ → ℝ) (μ : ℝ)

theorem deriv_Fcx_s {s : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0)
    (hFs : ∀ᶠ v in 𝓝 (0:ℂ), Fcx R q μ (s v) = 1 + v ^ 2) :
    ∀ᶠ v in 𝓝 (0:ℂ), deriv (Fcx R q μ) (s v) * deriv s v = 2 * v := by
  filter_upwards [hsa.eventually_analyticAt, hFs.eventually_nhds] with v hv hFv
  have h1 : HasDerivAt (fun x => Fcx R q μ (s x)) (deriv (Fcx R q μ) (s v) * deriv s v) v :=
    HasDerivAt.comp v (differentiable_Fcx R q μ (s v)).hasDerivAt hv.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun x : ℂ => 1 + x ^ 2) (2 * v) v := by
    have := ((hasDerivAt_pow 2 v).const_add 1)
    simpa using this
  have h3 : HasDerivAt (fun x => Fcx R q μ (s x)) (2 * v) v :=
    h2.congr_of_eventuallyEq hFv
  exact h1.unique h3

theorem Qc_s {β : ℝ} {s Γ : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0)
    (hFs : ∀ᶠ v in 𝓝 (0:ℂ), Fcx R q μ (s v) = 1 + v ^ 2)
    (hK : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kb β (s v) * deriv s v = 2 / v + Γ v) :
    ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 →
      Kb β (s v) / deriv (Fcx R q μ) (s v) = (2 / v + Γ v) / (2 * v) := by
  filter_upwards [deriv_Fcx_s R q μ hsa hFs, hK] with v h1 h2 hv
  have hs' : deriv s v ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact mul_ne_zero two_ne_zero hv h1.symm
  have hF' : deriv (Fcx R q μ) (s v) ≠ 0 := by
    intro h; rw [h, zero_mul] at h1; exact mul_ne_zero two_ne_zero hv h1.symm
  rw [← h2 hv, ← h1]
  field_simp

theorem w_real_pos {w : ℂ → ℂ} {c : ℝ} (hc : 0 < c) (hwd : HasDerivAt w (c : ℂ) 0)
    (hw0 : w 0 = 0) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < (w (u : ℂ)).re := by
  have h1 : HasDerivAt (fun y : ℝ => w (y : ℂ)) (c : ℂ) 0 := by
    have := hwd.comp_ofReal (z := (0:ℝ))
    simpa using this
  have h2 := h1.tendsto_slope_zero_right
  have h3 := (Complex.continuous_re.tendsto _).comp h2
  have h4 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (t⁻¹ • (w ((0 + t : ℝ) : ℂ) - w ((0:ℝ):ℂ))).re := by
    refine h3.eventually (lt_mem_nhds ?_)
    simpa using hc
  filter_upwards [h4, self_mem_nhdsWithin] with t ht ht0
  have ht0' : 0 < t := ht0
  simp only [zero_add, Complex.ofReal_zero, hw0, sub_zero, Complex.real_smul] at ht
  rw [show ((t⁻¹ : ℝ) : ℂ) * w t = ((t⁻¹ : ℝ) : ℂ) * w t from rfl, Complex.re_ofReal_mul] at ht
  exact pos_of_mul_pos_right ht (inv_pos.mpr ht0').le

theorem hloc_of_odd {R : Finset ℤ} {q : ℤ → ℝ} {μ : ℝ} (hn : ∀ z, 0 ≤ q z)
    (hsum : ∑ y ∈ R, q y = 1) (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0)
    (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) {β : ℝ} (h0 : 0 < β)
    {s Γ : ℂ → ℂ} (hf : LocalFactsG (Kb β) R q μ s Γ)
    (hodd : ∀ᶠ v in 𝓝 (0:ℂ), Γ (-v) = -Γ v) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), kbR β u / deriv (Fr R q μ) u =
      kbR β (sig (Fr R q μ) u) / deriv (Fr R q μ) (sig (Fr R q μ) u) := by
  obtain ⟨hsa, hs0, hds0, hΓa, hsc, hFs, hK, w, c, hc, hwa, hw0, hwd, hFw, hws, hsw, hwc⟩ := hf
  have hF := conv_Fr R q μ hn hsum hmean hvar
  have hA := Qc_s R q μ hsa hFs hK
  have hneg : Tendsto (fun v : ℂ => -v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℂ))
  have hev : ∀ᶠ v in 𝓝 (0:ℂ),
      (v ≠ 0 → Kb β (s v) / deriv (Fcx R q μ) (s v) = (2 / v + Γ v) / (2 * v)) ∧
      (-v ≠ 0 → Kb β (s (-v)) / deriv (Fcx R q μ) (s (-v)) = (2 / (-v) + Γ (-v)) / (2 * (-v))) ∧
      Γ (-v) = -Γ v ∧ w (s v) = v ∧ w (s (-v)) = -v ∧ Fcx R q μ (s v) = 1 + v ^ 2 ∧
      Fcx R q μ (s (-v)) = 1 + (-v) ^ 2 ∧ s (starRingEnd ℂ (-v)) = starRingEnd ℂ (s (-v)) := by
    filter_upwards [hA, hneg.eventually hA, hodd, hws, hneg.eventually hws, hFs,
      hneg.eventually hFs, hneg.eventually hsc] with v a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  have hx0 : Tendsto (fun u : ℝ => w (u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have := hwa.continuousAt.tendsto.comp this
    rw [hw0] at this
    exact this
  have hu0 : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hwd' : HasDerivAt w (c : ℂ) 0 := by
    have := hwa.differentiableAt.hasDerivAt; rwa [hwd] at this
  filter_upwards [hx0.eventually hev, hu0.eventually hsw, hu0.eventually hwc,
    w_real_pos hc hwd' hw0, self_mem_nhdsWithin] with u e1 e2 e3 e4 e5
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := e1
  have hu : 0 < u := e5
  set x := w (u : ℂ) with hx
  -- x is real
  have hxc : starRingEnd ℂ x = x := by
    rw [hx, ← e3, Complex.conj_ofReal]
  obtain ⟨xr, hxr⟩ := Complex.conj_eq_iff_real.mp hxc
  have hxpos : 0 < xr := by
    have : x.re = xr := by rw [hxr]; simp
    rw [← this]; exact e4
  have hxne : x ≠ 0 := by rw [hxr]; exact_mod_cast hxpos.ne'
  have hnxne : -x ≠ 0 := neg_ne_zero.mpr hxne
  -- the partner is real
  set y := s (-x) with hy
  have hyc : starRingEnd ℂ y = y := by
    have hcx : starRingEnd ℂ (-x) = -x := by rw [map_neg, hxc]
    rw [hcx] at q8
    exact q8.symm
  obtain ⟨ρ, hρ⟩ := Complex.conj_eq_iff_real.mp hyc
  have hFρ : Fr R q μ ρ = Fr R q μ u := by
    have h1 : Fcx R q μ (ρ : ℂ) = Fcx R q μ (u : ℂ) := by
      rw [← hρ, ← e2]
      have : Fcx R q μ (s x) = 1 + x ^ 2 := q6
      rw [this]
      have := q7; rw [neg_sq] at this; exact this
    rw [Fcx_ofReal', Fcx_ofReal'] at h1
    exact_mod_cast h1
  have hρneg : ρ < 0 := by
    by_contra hcon
    push Not at hcon
    rcases hcon.eq_or_lt with h | h
    · -- ρ = 0
      have := hF.one_lt hu
      rw [← hFρ, ← h, hF.zero] at this
      exact lt_irrefl _ this
    · have : ρ = u := hF.strictMonoOn.injOn (show ρ ∈ Ici 0 from h.le) (show u ∈ Ici 0 from hu.le) hFρ
      have hsx : y = s x := by rw [hρ, this, ← e2]
      have hxx : -x = x := calc -x = w y := q5.symm
        _ = w (s x) := by rw [hsx]
        _ = x := q4
      apply hxne; linear_combination (-1/2 : ℂ) * hxx
  have hsig : sig (Fr R q μ) u = ρ := hF.sig_eq hu hρneg hFρ
  rw [hsig]
  -- the complex relation
  have hrel : Kb β (s x) / deriv (Fcx R q μ) (s x) = Kb β (s (-x)) / deriv (Fcx R q μ) (s (-x)) := by
    rw [q1 hxne, q2 hnxne, q3]
    field_simp
    ring
  rw [e2, ← hy, hρ] at hrel
  have hρne : ρ ≠ 0 := hρneg.ne
  rw [Kb_ofReal h0.ne' hu.ne', Kb_ofReal h0.ne' hρne, deriv_Fcx_ofReal, deriv_Fcx_ofReal] at hrel
  rw [deriv_Fr, deriv_Fr]
  exact_mod_cast hrel

theorem Gamma_conj_gen {Kern : ℂ → ℂ} (hKc : ∀ u, Kern (starRingEnd ℂ u) = starRingEnd ℂ (Kern u))
    {s Γ : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0)
    (hc : ∀ᶠ v in 𝓝 (0:ℂ), s (starRingEnd ℂ v) = starRingEnd ℂ (s v))
    (hG : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kern (s v) * deriv s v = 2 / v + Γ v) :
    ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Γ (starRingEnd ℂ v) = starRingEnd ℂ (Γ v) := by
  have hconj : Tendsto (fun v : ℂ => starRingEnd ℂ v) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_conj.tendsto 0)
  filter_upwards [hG, hconj.eventually hG, hc, deriv_conj_symm hsa hc] with v h1 h2 h3 h4 hv
  have hv' : starRingEnd ℂ v ≠ 0 := by simpa using hv
  have e1 := h1 hv
  have e2 := h2 hv'
  rw [h3, h4, hKc] at e2
  have : Γ v = Kern (s v) * deriv s v - 2 / v := by linear_combination -e1
  have h5 : Γ (starRingEnd ℂ v) = starRingEnd ℂ (Kern (s v)) * starRingEnd ℂ (deriv s v) -
      2 / starRingEnd ℂ v := by
    linear_combination -e2
  rw [h5, this]; simp [map_sub, map_mul, map_div₀, map_ofNat]

theorem exists_g_real {R : Finset ℤ} {q : ℤ → ℝ} {μ : ℝ} {w : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hwa : AnalyticAt ℂ w 0) (hw0 : w 0 = 0) (hwd : deriv w 0 = (c : ℂ))
    (hFw : ∀ u, Fcx R q μ u = 1 + w u ^ 2) :
    ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧ 0 < g 0 ∧ ∀ t, Fr R q μ t = 1 + t ^ 2 * g t := by
  obtain ⟨w1, hw1a, hw10, hw1⟩ := exists_divisor hwa hw0
  refine ⟨fun t => (w1 (t : ℂ) ^ 2).re, ?_, ?_, fun t => ?_⟩
  · have : ContinuousAt (fun t : ℝ => w1 (t : ℂ)) 0 :=
      ContinuousAt.comp (g := w1) (f := fun t : ℝ => (t : ℂ)) (by simpa using hw1a.continuousAt)
        Complex.continuous_ofReal.continuousAt
    exact Complex.continuous_re.continuousAt.comp (this.pow 2)
  · simp only [Complex.ofReal_zero, hw10, hwd]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]; positivity
  · have h := hFw (t : ℂ)
    rw [Fcx_ofReal', hw1] at h
    have h2 := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.add_re, Complex.one_re] at h2
    rw [h2, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem exists_M_r {β : ℝ} (hβ : β ≠ 0) :
    ∃ M r : ℝ, 0 < r ∧ ∀ t : ℝ, -r ≤ t → t < 0 → |kbR β t - 2 / t| ≤ M := by
  obtain ⟨k, hka, hk⟩ := Kb_pole β
  have hev : ∀ᶠ z in 𝓝 (0:ℂ), ‖k z‖ < ‖k 0‖ + 1 :=
    (hka.continuousAt.norm).eventually (gt_mem_nhds (lt_add_one ‖k 0‖))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨‖k 0‖ + 1, r / 2, by positivity, fun t h1 h2 => ?_⟩
  have htne : t ≠ 0 := h2.ne
  have hex : Complex.exp (t : ℂ) ≠ 1 := by
    rw [← Complex.ofReal_exp]
    intro h
    have : Real.exp t = 1 := by exact_mod_cast h
    exact exp_sub_one_ne htne (by linarith)
  have h3 := hk (t : ℂ) (by exact_mod_cast htne) hex
  rw [Kb_ofReal hβ htne] at h3
  have h4 : ((kbR β t - 2 / t : ℝ) : ℂ) = k (t : ℂ) := by push_cast; linear_combination h3
  have hdist : dist (t : ℂ) 0 < r := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h2]; linarith
  have := hball hdist
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h4]
  exact this.le

theorem generic_false {R : Finset ℤ} {q : ℤ → ℝ} {μ : ℝ} (hn : ∀ z, 0 ≤ q z)
    (hsum : ∑ y ∈ R, q y = 1) (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0)
    (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hne : β ≠ 1 / 2) {s Γ : ℂ → ℂ} (hf : LocalFactsG (Kb β) R q μ s Γ)
    (hvan : ∀ᶠ x : ℝ in 𝓝 0, (I * Γ (I * (x : ℂ))).im = 0) : False := by
  have hf' := hf
  obtain ⟨hsa, hs0, hds0, hΓa, hsc, hFs, hK, w, c, hc, hwa, hw0, hwd, hFw, hws, hsw, hwc⟩ := hf'
  have hΓc := Gamma_conj_gen (fun u => Kb_conj β u) hsa hsc hK
  have hodd := Gamma_odd hΓa hΓc hvan
  have hloc := hloc_of_odd hn hsum hmean hvar h0 hf hodd
  obtain ⟨g, hg, hg0, hFg⟩ := exists_g_real (R := R) (q := q) (μ := μ) hc hwa hw0 hwd hFw
  obtain ⟨M, r, hr, hM⟩ := exists_M_r h0.ne'
  exact global_contra (conv_Fr R q μ hn hsum hmean hvar) h0 h1 hne hr hM hg hg0 hFg hloc

end Bridge
end JeffriesDiceTournaments.Ties
end SolTiesFile26

section SolTiesFile27

open Complex Filter Topology Set Metric
open scoped ComplexConjugate

namespace JeffriesDiceTournaments.Ties

/-- Abstract form of `R_even`: any `N` with `N(0)=0`, `N'(0)≠0` and `v N' = N (1 + vΓ/2)`. -/
theorem R_even_abs {N Γ : ℂ → ℂ} (hNa : AnalyticAt ℂ N 0) (hN0 : N 0 = 0)
    (hdN0 : deriv N 0 ≠ 0) (hΓ : AnalyticAt ℂ Γ 0) (hodd : ∀ᶠ v in 𝓝 (0:ℂ), Γ (-v) = -Γ v)
    (hode0 : ∀ᶠ v in 𝓝[≠] (0:ℂ), v * deriv N v = N v * (1 + v * Γ v / 2)) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ R 0 ≠ 0 ∧ (∀ v, N v = v * R v) ∧
      ∀ᶠ v in 𝓝 (0:ℂ), R (-v) = R v := by
  obtain ⟨R, hRa, hR0, hNR⟩ := exists_divisor hNa hN0
  have hR0' : R 0 ≠ 0 := by rw [hR0]; exact hdN0
  refine ⟨R, hRa, hR0', hNR, ?_⟩
  have hode : ∀ᶠ v in 𝓝[≠] (0:ℂ), deriv R v = R v * Γ v / 2 := by
    filter_upwards [nhdsWithin_le_nhds hRa.eventually_analyticAt, hode0,
      self_mem_nhdsWithin] with v hRv hodev hv
    have hR' : HasDerivAt R (deriv R v) v := hRv.differentiableAt.hasDerivAt
    have h2 : HasDerivAt N (1 * R v + v * deriv R v) v := by
      have := (hasDerivAt_id v).mul hR'
      have e : N = fun x => id x * R x := funext hNR
      rw [e]; exact this
    rw [h2.deriv, hNR v] at hodev
    have hv' : v ≠ 0 := hv
    have : v * (v * deriv R v - v * (R v * Γ v / 2)) = 0 := by linear_combination hodev
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hv'
    · have : v * (deriv R v - R v * Γ v / 2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hv'
      · linear_combination h'
  have hodeN : ∀ᶠ v in 𝓝 (0:ℂ), deriv R v = R v * Γ v / 2 := by
    have hd : AnalyticAt ℂ (fun v => deriv R v - R v * Γ v / 2) 0 :=
      hRa.deriv.sub ((hRa.mul hΓ).div analyticAt_const (by norm_num))
    rcases hd.eventually_eq_zero_or_eventually_ne_zero with h | h
    · filter_upwards [h] with v hv; linear_combination hv
    · exfalso
      obtain ⟨v, h1, h2⟩ := (h.and hode).exists
      exact h1 (by linear_combination h2)
  have hRne : ∀ᶠ v in 𝓝 (0:ℂ), R v ≠ 0 := hRa.continuousAt.eventually_ne hR0'
  have hall := hRa.eventually_analyticAt.and (hRne.and (hodeN.and hodd))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  have hneg : ∀ v ∈ ball (0:ℂ) ε, -v ∈ ball (0:ℂ) ε := fun v hv => by
    simpa using hv
  have hder : ∀ v ∈ ball (0:ℂ) ε, HasDerivAt (fun x => R (-x) / R x) 0 v := by
    intro v hv
    obtain ⟨hRv, hRnv, hodev, hoddv⟩ := hball v hv
    obtain ⟨hRv', hRnv', hodev', -⟩ := hball (-v) (hneg v hv)
    have h1 : HasDerivAt R (deriv R v) v := hRv.differentiableAt.hasDerivAt
    have h2 : HasDerivAt R (deriv R (-v)) (-v) := hRv'.differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun x => R (-x)) (deriv R (-v) * (-1)) v :=
      (h2.scomp v (hasDerivAt_neg v)).congr_deriv (by rw [smul_eq_mul]; ring)
    have h4 := h3.div h1 hRnv
    refine h4.congr_deriv ?_
    rw [hodev, hodev', hoddv]
    field_simp
    ring
  have h00 : (0:ℂ) ∈ ball (0:ℂ) ε := mem_ball_self hε
  filter_upwards [ball_mem_nhds (0:ℂ) hε] with v hv
  have := (Metric.isOpen_ball (x := (0:ℂ)) (ε := ε)).is_const_of_deriv_eq_zero
    (f := fun x => R (-x) / R x) (convex_ball (0:ℂ) ε).isPreconnected
    (fun v hv => (hder v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hder v hv).deriv) hv h00
  simp only [neg_zero, div_self hR0'] at this
  have hRv : R v ≠ 0 := (hball v hv).2.1
  field_simp at this
  exact this



/-- The half-shift transform `tanh (s/4)`. -/
noncomputable def Mh (s : ℂ → ℂ) (v : ℂ) : ℂ :=
  (Complex.exp (s v / 2) - 1) / (Complex.exp (s v / 2) + 1)

theorem analyticAt_Mh {s : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0) (hs0 : s 0 = 0) :
    AnalyticAt ℂ (Mh s) 0 := by
  unfold Mh
  have h1 : AnalyticAt ℂ (fun v => Complex.exp (s v / 2)) 0 :=
    analyticAt_cexp.comp (hsa.div analyticAt_const (by norm_num))
  refine (h1.sub analyticAt_const).div (h1.add analyticAt_const) ?_
  simp [hs0]

theorem hasDerivAt_Mh {s : ℂ → ℂ} {v : ℂ} (hs : HasDerivAt s (deriv s v) v)
    (hne : Complex.exp (s v / 2) + 1 ≠ 0) :
    HasDerivAt (Mh s) (Complex.exp (s v / 2) * deriv s v / (Complex.exp (s v / 2) + 1) ^ 2) v := by
  unfold Mh
  have hP := (hs.div_const 2).cexp
  have := (hP.sub_const 1).div (hP.add_const 1) hne
  refine this.congr_deriv ?_
  field_simp
  ring

theorem Mh_ode {s Γ : ℂ → ℂ} {v : ℂ} (_hs : HasDerivAt s (deriv s v) v) (hv : v ≠ 0)
    (hex : Complex.exp (s v) ≠ 1)
    (hG : Kb (1 / 2) (s v) * deriv s v = 2 / v + Γ v) :
    v * (Complex.exp (s v / 2) * deriv s v / (Complex.exp (s v / 2) + 1) ^ 2) =
      Mh s v * (1 + v * Γ v / 2) := by
  set P := Complex.exp (s v / 2) with hP
  have hPne : P ≠ 0 := Complex.exp_ne_zero _
  have hsq : Complex.exp (s v) = P ^ 2 := by
    rw [hP, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq] at hex
  have hden : P ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hex
  have hP1 : P + 1 ≠ 0 := by
    intro h; apply hden
    have : P = -1 := by linear_combination h
    rw [this]; ring
  have hP2 : P - 1 ≠ 0 := by
    intro h; apply hden
    have : P = 1 := by linear_combination h
    rw [this]; ring
  have hinv : Complex.exp (-((1 / 2 : ℝ) : ℂ) * s v) = P⁻¹ := by
    rw [hP, ← Complex.exp_neg]; congr 1; push_cast; ring
  unfold Kb Kc at hG
  rw [hinv, hsq] at hG
  simp only [ne_eq, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, not_false_eq_true, ite_true] at hG
  have hΓ : Γ v = (((P ^ 2 + 1) / (P ^ 2 - 1) + 1) * P⁻¹) * deriv s v - 2 / v := by
    linear_combination -hG
  unfold Mh
  rw [← hP, hΓ]
  field_simp
  ring

theorem s_odd_half {s Γ : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0) (hs0 : s 0 = 0) (hds0 : deriv s 0 ≠ 0)
    (hΓ : AnalyticAt ℂ Γ 0) (hodd : ∀ᶠ v in 𝓝 (0:ℂ), Γ (-v) = -Γ v)
    (hG : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kb (1 / 2) (s v) * deriv s v = 2 / v + Γ v) :
    ∀ᶠ v in 𝓝 (0:ℂ), s (-v) = -s v := by
  have hMa := analyticAt_Mh hsa hs0
  have hM0 : Mh s 0 = 0 := by simp [Mh, hs0]
  have hdM0 : deriv (Mh s) 0 ≠ 0 := by
    have := hasDerivAt_Mh (s := s) (v := 0) hsa.differentiableAt.hasDerivAt (by simp [hs0])
    rw [this.deriv]
    simp [hs0]
    exact hds0
  have hex := exp_s_ne_one hsa hs0 hds0
  have hode : ∀ᶠ v in 𝓝[≠] (0:ℂ), v * deriv (Mh s) v = Mh s v * (1 + v * Γ v / 2) := by
    filter_upwards [nhdsWithin_le_nhds hsa.eventually_analyticAt, nhdsWithin_le_nhds hG, hex,
      self_mem_nhdsWithin] with v hsv hGv hexv hv
    have hs' : HasDerivAt s (deriv s v) v := hsv.differentiableAt.hasDerivAt
    have hv' : v ≠ 0 := hv
    have hP1 : Complex.exp (s v / 2) + 1 ≠ 0 := by
      intro h
      apply hexv.2
      have : Complex.exp (s v / 2) = -1 := by linear_combination h
      have hsq : Complex.exp (s v) = Complex.exp (s v / 2) ^ 2 := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hsq, this]; norm_num
    rw [(hasDerivAt_Mh hs' hP1).deriv]
    exact Mh_ode hs' hv' hexv.2 (hGv hv')
  obtain ⟨R, hRa, hR0, hMR, hReven⟩ := R_even_abs hMa hM0 hdM0 hΓ hodd hode
  have hsmall : ∀ᶠ v in 𝓝 (0:ℂ), ‖s v‖ < 1 / 2 := by
    have : Tendsto (fun v => ‖s v‖) (𝓝 0) (𝓝 0) := by
      simpa [hs0] using hsa.continuousAt.norm.tendsto
    exact this.eventually (gt_mem_nhds (by norm_num))
  have hneg : Tendsto (fun v : ℂ => -v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℂ))
  filter_upwards [hReven, hsmall, hneg.eventually hsmall] with v hR h1 h2
  have hN : Mh s (-v) = -Mh s v := by
    rw [hMR, hMR, hR]; ring
  set X := Complex.exp (s v / 2) with hX
  set Y := Complex.exp (s (-v) / 2) with hY
  have hsqx : ∀ (t : ℂ), ‖t‖ < 1 / 2 → Complex.exp (t / 2) + 1 ≠ 0 := by
    intro t ht h
    have hE : Complex.exp (t / 2) = -1 := by linear_combination h
    have hsq : Complex.exp t = Complex.exp (t / 2) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h1 : Complex.exp t = 1 := by rw [hsq, hE]; norm_num
    have hz : t = 0 := by
      by_contra hne
      exact exp_ne_one_small hne (by linarith) h1
    rw [hz] at hE
    simp at hE
    norm_num at hE
  have hXne : X + 1 ≠ 0 := hsqx _ h1
  have hYne : Y + 1 ≠ 0 := hsqx _ h2
  unfold Mh at hN
  rw [← hX, ← hY] at hN
  have hXY : X * Y = 1 := by
    field_simp at hN
    linear_combination hN / 2
  have hexp : Complex.exp ((s v + s (-v)) / 2) = 1 := by
    rw [← hXY, hX, hY, ← Complex.exp_add]; congr 1; ring
  have hsm : ‖(s v + s (-v)) / 2‖ < 1 := by
    rw [norm_div]
    have : ‖s v + s (-v)‖ ≤ ‖s v‖ + ‖s (-v)‖ := norm_add_le _ _
    have h2' : ‖(2:ℂ)‖ = 2 := by simp
    rw [h2']; linarith
  have hz : (s v + s (-v)) / 2 = 0 := by
    by_contra hne
    exact exp_ne_one_small hne hsm hexp
  linear_combination 2 * hz

end JeffriesDiceTournaments.Ties
end SolTiesFile27

section SolTiesFile28

open Complex Filter Topology Set Metric

namespace JeffriesDiceTournaments.Ties

theorem Fcx_ofReal (S : Finset ℤ) (p : ℤ → ℝ) (u : ℝ) :
    Fcx S p 0 (u : ℂ) = (mgf S p u : ℂ) := by
  unfold Fcx mgf
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 2; ring

/-- If `F` is even near `0` along the values of `s` then it is even everywhere. -/
theorem Fcx_even_of_s_odd (S : Finset ℤ) (p : ℤ → ℝ) {s : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0)
    (hs0 : s 0 = 0) (hds0 : deriv s 0 ≠ 0)
    (hFs : ∀ᶠ v in 𝓝 (0:ℂ), Fcx S p 0 (s v) = 1 + v ^ 2)
    (hodd : ∀ᶠ v in 𝓝 (0:ℂ), s (-v) = -s v) :
    ∀ u : ℂ, Fcx S p 0 u = Fcx S p 0 (-u) := by
  have hD : AnalyticAt ℂ (fun u => Fcx S p 0 u - Fcx S p 0 (-u)) 0 :=
    ((differentiable_Fcx S p 0).analyticAt 0).sub
      (((differentiable_Fcx S p 0).analyticAt (-(0:ℂ))).comp_of_eq (f := fun u : ℂ => -u) analyticAt_id.neg rfl)
  have hneg : Tendsto (fun v : ℂ => -v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℂ))
  have hzero : ∀ᶠ v in 𝓝[≠] (0:ℂ), Fcx S p 0 (s v) - Fcx S p 0 (-s v) = 0 := by
    filter_upwards [nhdsWithin_le_nhds hFs, nhdsWithin_le_nhds hodd,
      nhdsWithin_le_nhds (hneg.eventually hFs)] with v h1 h2 h3
    rw [← h2, h1, h3]; ring
  have hloc : ∀ᶠ u in 𝓝 (0:ℂ), Fcx S p 0 u - Fcx S p 0 (-u) = 0 := by
    rcases hD.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    · exfalso
      have hs' : Tendsto s (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have := hsa.continuousAt.tendsto
          rw [hs0] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [exp_s_ne_one hsa hs0 hds0] with v hv using hv.1
      obtain ⟨v, h1, h2⟩ := ((hs'.eventually h).and hzero).exists
      exact h1 h2
  intro u
  have hglob : ∀ z ∈ (univ : Set ℂ), Fcx S p 0 z - Fcx S p 0 (-z) = 0 := by
    have hAn : AnalyticOnNhd ℂ (fun u => Fcx S p 0 u - Fcx S p 0 (-u)) univ := by
      intro z _
      exact ((differentiable_Fcx S p 0).analyticAt z).sub
        (((differentiable_Fcx S p 0).analyticAt (-z)).comp_of_eq (f := fun u : ℂ => -u) analyticAt_id.neg rfl)
    have := hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ (0:ℂ)) hloc
    exact fun z hz => this hz
  have := hglob u (mem_univ u)
  linear_combination this

/-- Aperiodic centered laws are symmetric or have eventually nonzero imbalance. -/
theorem aperiodic_alternative (S : Finset ℤ) (p : ℤ → ℝ) (hn : ∀ z, 0 ≤ p z)
    (hs : ∀ z ∉ S, p z = 0) (hsum : ∑ z ∈ S, p z = 1) (hmean : ∑ z ∈ S, z * p z = 0)
    (hvar : 0 < ∑ z ∈ S, p z * (z:ℝ) ^ 2) (hap : Aperiodic S p) :
    (∀ z, p z = p (-z)) ∨ ∀ᶠ n : ℕ in atTop, imbalance S p n ≠ 0 := by
  obtain ⟨s, Γ, hfacts, h | h⟩ := aperiodic_dichotomy S p hn hsum hmean hvar hap
  · left
    obtain ⟨hsa, hs0, hds0, hΓ, hsc, hFs, hG⟩ := hfacts
    have hΓc := Gamma_conj hsa hsc hG
    have hodd := Gamma_odd hΓ hΓc h
    have hso := s_odd hsa hs0 hds0 hΓ hodd hG
    have hFe := Fcx_even_of_s_odd S p hsa hs0 hds0 hFs hso
    apply symm_of_mgf_even hs
    intro u
    have := hFe (u : ℂ)
    rw [Fcx_ofReal] at this
    have h2 : Fcx S p 0 (-(u:ℂ)) = (mgf S p (-u) : ℂ) := by
      rw [← Fcx_ofReal]; push_cast; rfl
    rw [h2] at this
    exact_mod_cast this
  · exact Or.inr h

end JeffriesDiceTournaments.Ties
end SolTiesFile28

section SolTiesFile29

open Complex Filter Topology Set

namespace JeffriesDiceTournaments.Ties

/-- If `F` is even near `0` along the values of `s` then it is even everywhere. -/
theorem Fcx_even_of_s_odd_gen (S : Finset ℤ) (p : ℤ → ℝ) (μ : ℝ) {s : ℂ → ℂ} (hsa : AnalyticAt ℂ s 0)
    (hs0 : s 0 = 0) (hds0 : deriv s 0 ≠ 0)
    (hFs : ∀ᶠ v in 𝓝 (0:ℂ), Fcx S p μ (s v) = 1 + v ^ 2)
    (hodd : ∀ᶠ v in 𝓝 (0:ℂ), s (-v) = -s v) :
    ∀ u : ℂ, Fcx S p μ u = Fcx S p μ (-u) := by
  have hD : AnalyticAt ℂ (fun u => Fcx S p μ u - Fcx S p μ (-u)) 0 :=
    ((differentiable_Fcx S p μ).analyticAt 0).sub
      (((differentiable_Fcx S p μ).analyticAt (-(0:ℂ))).comp_of_eq (f := fun u : ℂ => -u) analyticAt_id.neg rfl)
  have hneg : Tendsto (fun v : ℂ => -v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℂ))
  have hzero : ∀ᶠ v in 𝓝[≠] (0:ℂ), Fcx S p μ (s v) - Fcx S p μ (-s v) = 0 := by
    filter_upwards [nhdsWithin_le_nhds hFs, nhdsWithin_le_nhds hodd,
      nhdsWithin_le_nhds (hneg.eventually hFs)] with v h1 h2 h3
    rw [← h2, h1, h3]; ring
  have hloc : ∀ᶠ u in 𝓝 (0:ℂ), Fcx S p μ u - Fcx S p μ (-u) = 0 := by
    rcases hD.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    · exfalso
      have hs' : Tendsto s (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have := hsa.continuousAt.tendsto
          rw [hs0] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [exp_s_ne_one hsa hs0 hds0] with v hv using hv.1
      obtain ⟨v, h1, h2⟩ := ((hs'.eventually h).and hzero).exists
      exact h1 h2
  intro u
  have hglob : ∀ z ∈ (univ : Set ℂ), Fcx S p μ z - Fcx S p μ (-z) = 0 := by
    have hAn : AnalyticOnNhd ℂ (fun u => Fcx S p μ u - Fcx S p μ (-u)) univ := by
      intro z _
      exact ((differentiable_Fcx S p μ).analyticAt z).sub
        (((differentiable_Fcx S p μ).analyticAt (-z)).comp_of_eq (f := fun u : ℂ => -u) analyticAt_id.neg rfl)
    have := hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ (0:ℂ)) hloc
    exact fun z hz => this hz
  have := hglob u (mem_univ u)
  linear_combination this


/-- Evenness of the centered generating function from vanishing of `Re Γ` on the imaginary axis,
for a threshold phase `β = r/d ∈ [0,1)`; impossible unless `β ∈ {0, 1/2}`. -/
theorem even_of_vanishing {R : Finset ℤ} {q : ℤ → ℝ} {μ : ℝ} (hn : ∀ z, 0 ≤ q z)
    (hsum : ∑ y ∈ R, q y = 1) (hmean : ∑ y ∈ R, q y * ((y : ℝ) - μ) = 0)
    (hvar : 0 < ∑ y ∈ R, q y * ((y : ℝ) - μ) ^ 2) {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1)
    {s Γ : ℂ → ℂ} (hf : LocalFactsG (Kb β) R q μ s Γ)
    (hvan : ∀ᶠ x : ℝ in 𝓝 0, (I * Γ (I * (x : ℂ))).im = 0) :
    ∀ u : ℂ, Fcx R q μ u = Fcx R q μ (-u) := by
  have hf' := hf
  obtain ⟨hsa, hs0, hds0, hΓa, hsc, hFs, hK, w, c, hc, hwa, hw0, hwd, hFw, hws, hsw, hwc⟩ := hf'
  have hΓc := Gamma_conj_gen (fun u => Kb_conj β u) hsa hsc hK
  have hodd := Gamma_odd hΓa hΓc hvan
  have hso : ∀ᶠ v in 𝓝 (0:ℂ), s (-v) = -s v := by
    rcases h0.eq_or_lt with hb | hb
    · subst hb
      have hK' : ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → Kc (s v) * deriv s v = 2 / v + Γ v := by
        filter_upwards [hK] with v hv hv0
        have := hv hv0
        rwa [Kb_zero] at this
      exact s_odd hsa hs0 hds0 hΓa hodd hK'
    · by_cases hh : β = 1 / 2
      · subst hh; exact s_odd_half hsa hs0 hds0 hΓa hodd hK
      · exact (generic_false hn hsum hmean hvar hb h1 hh hf hvan).elim
  exact Fcx_even_of_s_odd_gen R q μ hsa hs0 hds0 hFs hso

end JeffriesDiceTournaments.Ties
end SolTiesFile29

section SolTiesFile30

open Filter

namespace JeffriesDiceTournaments.Ties

/-- An asymmetric law has positive second moment. -/
theorem var_pos_of_asymm (S : Finset ℤ) (p : ℤ → ℝ) (hn : ∀ z, 0 ≤ p z)
    (hs : ∀ z ∉ S, p z = 0) (hasymm : ∃ z, p z ≠ p (-z)) :
    0 < ∑ z ∈ S, p z * (z:ℝ) ^ 2 := by
  by_contra hle
  push Not at hle
  have hnn : ∀ z ∈ S, 0 ≤ p z * (z:ℝ) ^ 2 := fun z _ => mul_nonneg (hn z) (sq_nonneg _)
  have hzero : ∀ z ∈ S, p z * (z:ℝ) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hle (Finset.sum_nonneg hnn))
  have hp0 : ∀ z : ℤ, z ≠ 0 → p z = 0 := by
    intro z hz
    by_cases hzS : z ∈ S
    · have := hzero z hzS
      have hz2 : (z:ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hz)
      exact (mul_eq_zero.mp this).resolve_right hz2
    · exact hs z hzS
  obtain ⟨z, hz⟩ := hasymm
  by_cases h0 : z = 0
  · subst h0; simp at hz
  · exact hz (by rw [hp0 z h0, hp0 (-z) (neg_ne_zero.mpr h0)])

/-- The hard step for aperiodic laws. -/
theorem hardStep_aperiodic (S : Finset ℤ) (p : ℤ → ℝ) (hn : ∀ z, 0 ≤ p z)
    (hs : ∀ z ∉ S, p z = 0) (hsum : ∑ z ∈ S, p z = 1) (hmean : ∑ z ∈ S, z * p z = 0)
    (hasymm : ∃ z, p z ≠ p (-z)) (hap : Aperiodic S p) :
    ∀ᶠ n : ℕ in atTop, imbalance S p n ≠ 0 := by
  rcases aperiodic_alternative S p hn hs hsum hmean (var_pos_of_asymm S p hn hs hasymm) hap with
    h | h
  · obtain ⟨z, hz⟩ := hasymm
    exact absurd (h z) hz
  · exact h

end JeffriesDiceTournaments.Ties
end SolTiesFile30

section SolTiesFile31

/-!
# Jeffries dice ties: reduction of the law to span one

`redLaw p a d y = p (a + d y)` on `redSupp S a d`; `E_reduce`:
`E S p n g = E (redSupp S a d) (redLaw p a d) n (fun m => g (n a + d m))` when `d ∣ z - a` on `S`.
Plus nonnegativity, support, total mass and mean of the reduced law.
-/

namespace JeffriesDiceTournaments.Ties

section
variable {S : Finset ℤ} {p : ℤ → ℝ}

/-- The reduced law of `Y = (X - a) / d`. -/
noncomputable def redLaw (p : ℤ → ℝ) (a d : ℤ) : ℤ → ℝ := fun y => p (a + d * y)

/-- Support of the reduced law. -/
def redSupp (S : Finset ℤ) (a d : ℤ) : Finset ℤ := S.image (fun z => (z - a) / d)

theorem E_reduce {a d : ℤ} (hdiv : ∀ z ∈ S, d ∣ z - a) (n : ℕ) :
    ∀ g : ℤ → ℝ, E S p n g = E (redSupp S a d) (redLaw p a d) n (fun m => g (n * a + d * m)) := by
  induction n with
  | zero => intro g; simp [E]
  | succ n ih =>
    intro g
    rw [E_succ, E_succ]
    have hinj : Set.InjOn (fun z => (z - a) / d) (S : Set ℤ) := by
      intro z hz z' hz' h
      have h1 := Int.ediv_mul_cancel (hdiv z hz)
      have h2 := Int.ediv_mul_cancel (hdiv z' hz')
      simp only at h
      rw [h] at h1
      omega
    unfold redSupp
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' : a + d * ((z - a) / d) = z := by
      have := Int.mul_ediv_cancel' (hdiv z hz); omega
    unfold redLaw
    rw [hz', ih]
    congr 2
    funext m
    congr 1
    push_cast
    have : d * ((z - a) / d) = z - a := Int.mul_ediv_cancel' (hdiv z hz)
    nlinarith [this]


theorem redLaw_nonneg (hn : ∀ z, 0 ≤ p z) (a d : ℤ) (y : ℤ) : 0 ≤ redLaw p a d y := hn _

theorem redLaw_zero_outside {a d : ℤ} (hd : d ≠ 0)
    (hs : ∀ z ∉ S, p z = 0) (y : ℤ) (hy : y ∉ redSupp S a d) : redLaw p a d y = 0 := by
  unfold redLaw
  apply hs
  intro hz
  apply hy
  unfold redSupp
  refine Finset.mem_image.mpr ⟨a + d * y, hz, ?_⟩
  have : a + d * y - a = d * y := by ring
  rw [this, Int.mul_ediv_cancel_left _ hd]

theorem redLaw_sum {a d : ℤ} (hdiv : ∀ z ∈ S, d ∣ z - a) :
    ∑ y ∈ redSupp S a d, redLaw p a d y = ∑ z ∈ S, p z := by
  have hinj : Set.InjOn (fun z => (z - a) / d) (S : Set ℤ) := by
    intro z hz z' hz' h
    have h1 := Int.ediv_mul_cancel (hdiv z hz)
    have h2 := Int.ediv_mul_cancel (hdiv z' hz')
    simp only at h
    rw [h] at h1
    omega
  unfold redSupp
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun z hz => ?_
  unfold redLaw
  have := Int.mul_ediv_cancel' (hdiv z hz)
  rw [show a + d * ((z - a) / d) = z by omega]

theorem redLaw_mean {a d : ℤ} (hdiv : ∀ z ∈ S, d ∣ z - a) :
    ∑ y ∈ redSupp S a d, (y : ℝ) * redLaw p a d y =
      ∑ z ∈ S, (((z - a) / d : ℤ) : ℝ) * p z := by
  have hinj : Set.InjOn (fun z => (z - a) / d) (S : Set ℤ) := by
    intro z hz z' hz' h
    have h1 := Int.ediv_mul_cancel (hdiv z hz)
    have h2 := Int.ediv_mul_cancel (hdiv z' hz')
    simp only at h
    rw [h] at h1
    omega
  unfold redSupp
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun z hz => ?_
  unfold redLaw
  have := Int.mul_ediv_cancel' (hdiv z hz)
  rw [show a + d * ((z - a) / d) = z by omega]

end
end JeffriesDiceTournaments.Ties
end SolTiesFile31

section SolTiesFile32

/-!
# Jeffries dice ties: threshold kernels and the reduced law

`W e k θ = Z k θ + e cos (kθ)` has `(1/π)∫_0^π W = sgn k + e [k = 0]` (`integral_W`).
`sgnZ_affine` decomposes `sgn (c + d m)` as `sgn (m + c/d)` plus a tie bonus.
`imbalance_eq_integral_reduced`: if `d ∣ z - a` on the support, then with the reduced law
`redLaw p a d y = p (a + d y)`, `imbalance S p n = (1/π) ∫_0^π 𝔼_Y W_{e_n}(S^Y_n + ⌊na/d⌋, θ) dθ`,
`e_n = [d ∤ na]`. `E_W_eq` writes the integrand as
`cot(θ/2) Im(e^{iqθ} φ^n) + e Re(e^{iqθ} φ^n)` for `sin(θ/2) ≠ 0`.
-/

namespace JeffriesDiceTournaments.Ties

section
variable {S : Finset ℤ} {p : ℤ → ℝ}

/-- Kernel for the sign with a tie bonus `e` at zero: `Z k θ + e cos (kθ)`. -/
noncomputable def W (e : ℝ) (k : ℤ) (θ : ℝ) : ℝ := Z k θ + e * Real.cos (k * θ)

theorem integral_cos_int (k : ℤ) :
    ∫ θ in (0:ℝ)..Real.pi, Real.cos (k * θ) = if k = 0 then Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ite_false]
    have : ∀ j : ℕ, 1 ≤ j → ∫ θ in (0:ℝ)..Real.pi, Real.cos (((j:ℤ) : ℝ) * θ) = 0 := by
      intro j hj; simpa using integral_cos_nat j hj
    rcases lt_or_gt_of_ne hk with h | h
    · have h2 := this (-k).toNat (by omega)
      have e : (((-k).toNat : ℤ) : ℝ) = -(k:ℝ) := by
        have : (((-k).toNat : ℤ)) = -k := Int.toNat_of_nonneg (by omega)
        rw [this]; push_cast; ring
      rw [e] at h2
      simpa [neg_mul, Real.cos_neg] using h2
    · have h2 := this k.toNat (by omega)
      have e : ((k.toNat : ℤ) : ℝ) = (k:ℝ) := by
        have : ((k.toNat : ℤ)) = k := Int.toNat_of_nonneg (by omega)
        rw [this]
      rwa [e] at h2

theorem integral_W (e : ℝ) (k : ℤ) :
    ∫ θ in (0:ℝ)..Real.pi, W e k θ = Real.pi * (sgnZ k + if k = 0 then e else 0) := by
  unfold W
  have hc : Continuous (fun θ : ℝ => Real.cos (k * θ)) := by fun_prop
  rw [intervalIntegral.integral_add ((continuous_Z k).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ : ℝ => e * Real.cos (k * θ)).intervalIntegrable _ _), integral_Z,
    intervalIntegral.integral_const_mul, integral_cos_int]
  split_ifs <;> ring

theorem sgnZ_affine {d : ℤ} (hd : 0 < d) (c m : ℤ) :
    sgnZ (c + d * m) = sgnZ (m + c / d) + (if c % d ≠ 0 ∧ m + c / d = 0 then 1 else 0) := by
  have h1 := Int.emod_add_mul_ediv c d
  have h2 := Int.emod_nonneg c hd.ne'
  have h3 := Int.emod_lt_of_pos c hd
  unfold sgnZ
  set q := c / d
  set b := c % d
  have e : c + d * m = d * (m + q) + b := by rw [← h1]; ring
  rw [e]
  rcases lt_trichotomy (m + q) 0 with h | h | h
  · have : d * (m + q) + b < 0 := by nlinarith
    have : ¬ (0 < d * (m + q) + b) := by omega
    simp [h, this, show ¬ (m + q = 0) by omega, show ¬ (0 < m + q) by omega, 
      show d * (m + q) + b < 0 by nlinarith]
  · rw [h]
    by_cases hb : b = 0
    · simp [hb]
    · have : 0 < b := lt_of_le_of_ne h2 (Ne.symm hb)
      simp [hb, this]
  · have : 0 < d * (m + q) + b := by nlinarith
    simp [h, this, show ¬ (m + q = 0) by omega]


theorem continuous_W (e : ℝ) (k : ℤ) : Continuous (W e k) := by
  unfold W
  have : Continuous (fun θ : ℝ => Real.cos (k * θ)) := by fun_prop
  exact (continuous_Z k).add (continuous_const.mul this)

theorem E_integral_swap (n : ℕ) (f : ℤ → ℝ → ℝ) (hf : ∀ m, Continuous (f m)) :
    E S p n (fun m => ∫ θ in (0:ℝ)..Real.pi, f m θ) =
      ∫ θ in (0:ℝ)..Real.pi, E S p n (fun m => f m θ) := by
  unfold E
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [intervalIntegral.integral_const_mul]
  · intro g _
    exact (continuous_const.mul (hf _)).intervalIntegrable _ _

theorem sgnZ_affine_integral {d : ℤ} (hd : 0 < d) (c m : ℤ) :
    sgnZ (c + d * m) =
      (1 / Real.pi) * ∫ θ in (0:ℝ)..Real.pi,
        W (if c % d ≠ 0 then 1 else 0) (m + c / d) θ := by
  rw [integral_W, sgnZ_affine hd]
  have hpi := Real.pi_ne_zero
  by_cases h1 : c % d ≠ 0 <;> by_cases h2 : m + c / d = 0 <;> simp [h1, h2]

/-- Exact formula for the imbalance after reduction to the span-one law. -/
theorem imbalance_eq_integral_reduced {a d : ℤ} (hd : 0 < d) (hdiv : ∀ z ∈ S, d ∣ z - a) (n : ℕ) :
    imbalance S p n = (1 / Real.pi) * ∫ θ in (0:ℝ)..Real.pi,
      E (redSupp S a d) (redLaw p a d) n
        (fun m => W (if (n * a) % d ≠ 0 then 1 else 0) (m + (n * a) / d) θ) := by
  rw [imbalance_eq_E, E_reduce hdiv]
  have : ∀ m : ℤ, sgnZ (n * a + d * m) = (1 / Real.pi) * ∫ θ in (0:ℝ)..Real.pi,
      W (if (n * a) % d ≠ 0 then 1 else 0) (m + (n * a) / d) θ := fun m =>
    sgnZ_affine_integral hd (n * a) m
  simp only [this]
  have h2 := E_integral_swap (S := redSupp S a d) (p := redLaw p a d) n
    (fun m θ => W (if (n * a) % d ≠ 0 then 1 else 0) (m + (n * a) / d) θ)
    (fun m => continuous_W _ _)
  have h3 : ∀ (g : ℤ → ℝ) (c : ℝ), E (redSupp S a d) (redLaw p a d) n (fun m => c * g m) =
      c * E (redSupp S a d) (redLaw p a d) n g := fun g c => E_const_mul n c g
  rw [h3 _ (1 / Real.pi), h2]


theorem Ec_re (n : ℕ) (g : ℤ → ℂ) : (Ec S p n g).re = E S p n (fun m => (g m).re) := by
  unfold Ec E
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Complex.re_ofReal_mul]

theorem Ec_shift_exp (n : ℕ) (q : ℤ) (θ : ℝ) :
    Ec S p n (fun m => Complex.exp ((((m + q : ℤ) : ℝ) * θ : ℝ) * Complex.I)) =
      Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I) * phi S p θ ^ n := by
  have : (fun m : ℤ => Complex.exp ((((m + q : ℤ) : ℝ) * θ : ℝ) * Complex.I)) =
      fun m : ℤ => Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I) *
        Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I) := by
    funext m; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this, ← Ec_exp]
  unfold Ec
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

theorem E_W_eq (n : ℕ) (e : ℝ) (q : ℤ) (θ : ℝ) (h : Real.sin (θ / 2) ≠ 0) :
    E S p n (fun m => W e (m + q) θ) =
      (Real.cos (θ / 2) / Real.sin (θ / 2)) *
          (Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I) * phi S p θ ^ n).im +
        e * (Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I) * phi S p θ ^ n).re := by
  rw [← Ec_shift_exp, Ec_im, Ec_re]
  unfold E
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  beta_reduce
  unfold W
  rw [Z_eq _ _ h, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
  ring

end
end JeffriesDiceTournaments.Ties
end SolTiesFile32

section SolTiesFile33

/-!
# Jeffries dice ties: span of the support

`span S a = |gcd (z - a)|`; `aperiodic_redLaw`: if the support is all of `S`, `a ∈ S` and `S` has
another point, the reduced law (with `d = span S a`) is `Aperiodic`. `E_filter` shows `E` only
depends on the support.
-/

namespace JeffriesDiceTournaments.Ties

section
variable {S : Finset ℤ} {p : ℤ → ℝ}

theorem E_filter (n : ℕ) : ∀ g : ℤ → ℝ, E S p n g = E (S.filter (fun z => p z ≠ 0)) p n g := by
  induction n with
  | zero => intro g; simp [E]
  | succ n ih =>
    intro g
    rw [E_succ, E_succ]
    rw [Finset.sum_filter_of_ne]
    · exact Finset.sum_congr rfl fun z _ => by rw [ih]
    · intro z _ h
      by_contra hz
      exact h (by rw [hz]; simp)

/-- The span of the support: the absolute value of the gcd of the differences from `a`. -/
def span (S : Finset ℤ) (a : ℤ) : ℤ := |S.gcd (fun z => z - a)|

theorem span_dvd {a : ℤ} (z : ℤ) (hz : z ∈ S) : span S a ∣ z - a := by
  unfold span
  exact (abs_dvd _ _).mpr (Finset.gcd_dvd (f := fun z => z - a) hz)

theorem span_ne_zero {a : ℤ} (hz : ∃ z ∈ S, z ≠ a) : span S a ≠ 0 := by
  obtain ⟨z, hz, hne⟩ := hz
  intro h
  have h0 : S.gcd (fun z => z - a) = 0 := abs_eq_zero.mp h
  have := Finset.gcd_eq_zero_iff.mp h0 z hz
  exact hne (by omega)

theorem aperiodic_redLaw (hS : ∀ z ∈ S, p z ≠ 0) {a : ℤ} (ha : a ∈ S) (hz : ∃ z ∈ S, z ≠ a) :
    Aperiodic (redSupp S a (span S a)) (redLaw p a (span S a)) := by
  intro e he
  set d := span S a with hd
  have hd0 : d ≠ 0 := span_ne_zero hz
  have hdiv : ∀ z ∈ S, d ∣ z - a := fun z hz => span_dvd z hz
  have key : ∀ z ∈ S, e * d ∣ z - a := by
    intro z hz
    have hy : (z - a) / d ∈ redSupp S a d := Finset.mem_image.mpr ⟨z, hz, rfl⟩
    have hy0 : (0:ℤ) ∈ redSupp S a d := Finset.mem_image.mpr ⟨a, ha, by simp⟩
    have h1 : redLaw p a d ((z - a) / d) ≠ 0 := by
      unfold redLaw
      rw [show a + d * ((z - a) / d) = z by have := Int.mul_ediv_cancel' (hdiv z hz); omega]
      exact hS z hz
    have h2 : redLaw p a d 0 ≠ 0 := by unfold redLaw; simpa using hS a ha
    have := he _ hy h1 _ hy0 h2
    obtain ⟨c, hc⟩ := this
    have e1 : z - a = d * ((z - a) / d) := (Int.mul_ediv_cancel' (hdiv z hz)).symm
    refine ⟨c, ?_⟩
    rw [e1]; simp only [sub_zero] at hc; rw [hc]; ring
  have h3 : e * d ∣ S.gcd (fun z => z - a) := Finset.dvd_gcd key
  have h4 : e * d ∣ d := by
    refine h3.trans ?_
    unfold span at hd; rw [hd]
    exact (dvd_abs _ _).mpr dvd_rfl
  obtain ⟨c, hc⟩ := h4
  have : e * c = 1 := by
    have : d * (e * c) = d * 1 := by rw [mul_one]; nth_rewrite 2 [hc]; ring
    exact mul_left_cancel₀ hd0 this
  exact IsUnit.of_mul_eq_one c this

end
end JeffriesDiceTournaments.Ties
end SolTiesFile33

section SolTiesFile34

open Complex Filter Topology Set

namespace JeffriesDiceTournaments.Ties

theorem phi_eq_exp_Fcx (R : Finset ℤ) (q : ℤ → ℝ) (μ θ : ℝ) :
    phi R q θ = Complex.exp (((μ * θ : ℝ) : ℂ) * I) * Fcx R q μ ((θ : ℂ) * I) := by
  unfold phi Fcx
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, mul_comm _ (q y : ℂ), mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem g_form (R : Finset ℤ) (q : ℤ → ℝ) (a d : ℤ) (hd : 0 < d) (n : ℕ) (r : ℤ)
    (hr : (n * a) % d = r) (θ : ℝ) (hs : Real.sin (θ / 2) ≠ 0) :
    E R q n (fun m => W (if (n * a) % d ≠ 0 then 1 else 0) (m + (n * a) / d) θ) =
      (I * Kb ((r : ℝ) / d) ((θ : ℂ) * I) * Fcx R q (-(a : ℝ) / d) ((θ : ℂ) * I) ^ n).im := by
  rw [E_W_eq n _ _ θ hs]
  set F := Fcx R q (-(a : ℝ) / d) ((θ : ℂ) * I) with hF
  set qq : ℤ := (n * a) / d with hqq
  have hdr : (d : ℝ) * qq + r = n * a := by
    have := Int.emod_add_mul_ediv (n * a) d
    rw [hr] at this
    have h2 : ((r + d * qq : ℤ) : ℝ) = ((n * a : ℤ) : ℝ) := by rw [this]
    push_cast at h2; linarith
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hphase : Complex.exp (((qq : ℝ) * θ : ℝ) * I) * phi R q θ ^ n =
      Complex.exp (-(((r : ℝ) / d : ℝ) : ℂ) * ((θ : ℂ) * I)) * F ^ n := by
    rw [phi_eq_exp_Fcx R q (-(a : ℝ) / d) θ, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc,
      ← Complex.exp_add]
    congr 2
    have : (n : ℝ) * (-(a : ℝ) / d) = -(qq : ℝ) - r / d := by
      field_simp; linarith
    have thisC : (n : ℂ) * (-(a : ℂ) / d) = -(qq : ℂ) - (r : ℂ) / d := by exact_mod_cast this
    push_cast
    linear_combination ((θ : ℂ) * I) * thisC
  rw [hphase]
  set X := Complex.exp (-(((r : ℝ) / d : ℝ) : ℂ) * ((θ : ℂ) * I)) * F ^ n with hX
  have hI := I_mul_Kc θ hs
  have hKb : I * Kb ((r : ℝ) / d) ((θ : ℂ) * I) * F ^ n =
      (((Real.cos (θ / 2) / Real.sin (θ / 2) : ℝ) : ℂ) +
        I * (if (r:ℝ) / d ≠ 0 then 1 else 0)) * X := by
    unfold Kb
    rw [hX]
    have : I * ((Kc ((θ : ℂ) * I) + (if (r:ℝ) / d ≠ 0 then 1 else 0)) *
        Complex.exp (-(((r : ℝ) / d : ℝ) : ℂ) * ((θ : ℂ) * I))) * F ^ n =
        (I * Kc ((θ : ℂ) * I) + I * (if (r:ℝ) / d ≠ 0 then 1 else 0)) *
          (Complex.exp (-(((r : ℝ) / d : ℝ) : ℂ) * ((θ : ℂ) * I)) * F ^ n) := by ring
    rw [this, hI]
  rw [hKb]
  have hif : ((if (n * a) % d ≠ 0 then (1:ℝ) else 0)) = if (r:ℝ) / d ≠ 0 then 1 else 0 := by
    rw [hr]
    have : ((r : ℝ) / d ≠ 0) ↔ r ≠ 0 := by
      rw [div_ne_zero_iff]; constructor
      · exact fun h h0 => h.1 (by simp [h0])
      · exact fun h => ⟨by exact_mod_cast h, hd0⟩
    simp only [this]
  rw [hif]
  set e : ℝ := if (r:ℝ) / d ≠ 0 then 1 else 0
  have : ((if (r:ℝ) / d ≠ 0 then (1:ℂ) else 0)) = (e : ℂ) := by
    simp only [e]; split_ifs <;> simp
  rw [this]
  simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem tail_W_bound {R : Finset ℤ} {q : ℤ → ℝ} (hn : ∀ z, 0 ≤ q z) (hsum : ∑ z ∈ R, q z = 1)
    (hap : Aperiodic R q) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    ∃ ρ K : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ K ∧ ∀ (n : ℕ) (e : ℝ) (qq : ℤ), 0 ≤ e → e ≤ 1 →
      |∫ θ in δ..Real.pi, E R q n (fun m => W e (m + qq) θ)| ≤ K * ρ ^ n := by
  obtain ⟨ρ, hρ1, hρ⟩ := exists_phi_bound hn hsum hδπ (fun θ hθ => sep_of_aperiodic hsum hap
    (lt_of_lt_of_le hδ hθ.1) (by linarith [hθ.2, Real.pi_pos]))
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ Real.pi ⟨hδπ, le_rfl⟩)
  have hs : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  refine ⟨ρ, (1 / Real.sin (δ / 2) + 1) * Real.pi, hρ0, hρ1, by positivity, fun n e qq he0 he1 => ?_⟩
  have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := Real.pi)
    (f := fun θ => E R q n (fun m => W e (m + qq) θ))
    (C := (1 / Real.sin (δ / 2) + 1) * ρ ^ n) (by
      intro θ hθ
      have hθ' : θ ∈ Set.Icc δ Real.pi := by
        rw [Set.uIoc_of_le hδπ] at hθ; exact ⟨hθ.1.le, hθ.2⟩
      have hsin : Real.sin (θ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
        (by linarith [hθ'.1]) (by linarith [hθ'.2, Real.pi_pos])).ne'
      rw [E_W_eq n e qq θ hsin, Real.norm_eq_abs]
      have hX : ‖Complex.exp (((qq : ℝ) * θ : ℝ) * Complex.I) * phi R q θ ^ n‖ ≤ ρ ^ n := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hρ θ hθ') n
      have h1 := Complex.abs_im_le_norm (Complex.exp (((qq : ℝ) * θ : ℝ) * Complex.I) * phi R q θ ^ n)
      have h2 := Complex.abs_re_le_norm (Complex.exp (((qq : ℝ) * θ : ℝ) * Complex.I) * phi R q θ ^ n)
      calc _ ≤ |(Real.cos (θ / 2) / Real.sin (θ / 2)) *
            (Complex.exp (((qq : ℝ) * θ : ℝ) * Complex.I) * phi R q θ ^ n).im| +
            |e * (Complex.exp (((qq : ℝ) * θ : ℝ) * Complex.I) * phi R q θ ^ n).re| := abs_add_le _ _
        _ ≤ 1 / Real.sin (δ / 2) * ρ ^ n + 1 * ρ ^ n := by
          apply add_le_add
          · rw [abs_mul]
            exact mul_le_mul (abs_sin_cot_bound hδ hθ'.1 hθ'.2) (h1.trans hX) (abs_nonneg _)
              (by positivity)
          · rw [abs_mul, abs_of_nonneg he0]
            exact mul_le_mul he1 (h2.trans hX) (abs_nonneg _) zero_le_one
        _ = _ := by ring)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hδπ)] at key
  refine key.trans ?_
  have : 0 ≤ (1 / Real.sin (δ / 2) + 1) * ρ ^ n := by positivity
  have hp : Real.pi - δ ≤ Real.pi := by linarith
  calc _ ≤ (1 / Real.sin (δ / 2) + 1) * ρ ^ n * Real.pi := mul_le_mul_of_nonneg_left hp this
    _ = _ := by ring

theorem redLaw_sum_gen {S : Finset ℤ} {p : ℤ → ℝ} {a d : ℤ} (hdiv : ∀ z ∈ S, d ∣ z - a)
    (F : ℤ → ℝ) :
    ∑ y ∈ redSupp S a d, redLaw p a d y * F y = ∑ z ∈ S, p z * F ((z - a) / d) := by
  have hinj : Set.InjOn (fun z => (z - a) / d) (S : Set ℤ) := by
    intro z hz z' hz' h
    have h1 := Int.ediv_mul_cancel (hdiv z hz)
    have h2 := Int.ediv_mul_cancel (hdiv z' hz')
    simp only at h
    rw [h] at h1
    omega
  unfold redSupp
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun z hz => ?_
  unfold redLaw
  have := Int.mul_ediv_cancel' (hdiv z hz)
  rw [show a + d * ((z - a) / d) = z by omega]

theorem periodic_dichotomy {S : Finset ℤ} {p : ℤ → ℝ} (hn : ∀ z, 0 ≤ p z)
    (hsum : ∑ z ∈ S, p z = 1) (hmean : ∑ z ∈ S, (z : ℝ) * p z = 0)
    (hvar : 0 < ∑ z ∈ S, p z * (z : ℝ) ^ 2) (hS : ∀ z ∈ S, p z ≠ 0) {a : ℤ} (ha : a ∈ S)
    (hz : ∃ z ∈ S, z ≠ a) (r : ℤ) :
    ∃ s Γ : ℂ → ℂ, LocalFactsG (Kb ((r : ℝ) / (span S a : ℤ)))
        (redSupp S a (span S a)) (redLaw p a (span S a)) (-(a : ℝ) / (span S a : ℤ)) s Γ ∧
      ((∀ᶠ x : ℝ in 𝓝 0, (I * Γ (I * (x : ℂ))).im = 0) ∨
        ∀ᶠ n : ℕ in atTop, (n * a) % span S a = r → imbalance S p n ≠ 0) := by
  set d := span S a with hd
  have hd0 : d ≠ 0 := span_ne_zero hz
  have hdpos : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd0)
  have hdiv : ∀ z ∈ S, d ∣ z - a := fun z hz => span_dvd z hz
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  have hcast : ∀ z ∈ S, (((z - a) / d : ℤ) : ℝ) = ((z : ℝ) - a) / d := by
    intro z hz
    have := Int.cast_div (α := ℝ) (hdiv z hz) hdR
    simpa using this
  have hsumR : ∑ y ∈ redSupp S a d, redLaw p a d y = 1 := by
    rw [redLaw_sum hdiv]; exact hsum
  have hsumR' : ∑ y ∈ redSupp S a d, redLaw p a d y = 1 := hsumR
  have hmeanR : ∑ y ∈ redSupp S a d, redLaw p a d y * ((y : ℝ) - (-(a : ℝ) / d)) = 0 := by
    rw [redLaw_sum_gen hdiv (fun y => (y : ℝ) - (-(a : ℝ) / d))]
    have : ∀ z ∈ S, p z * ((((z - a) / d : ℤ) : ℝ) - (-(a : ℝ) / d)) = (1 / d) * ((z : ℝ) * p z) := by
      intro z hz; rw [hcast z hz]; field_simp; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hmean, mul_zero]
  have hvarR : 0 < ∑ y ∈ redSupp S a d, redLaw p a d y * ((y : ℝ) - (-(a : ℝ) / d)) ^ 2 := by
    rw [redLaw_sum_gen hdiv (fun y => ((y : ℝ) - (-(a : ℝ) / d)) ^ 2)]
    have : ∀ z ∈ S, p z * ((((z - a) / d : ℤ) : ℝ) - (-(a : ℝ) / d)) ^ 2 =
        (1 / (d : ℝ) ^ 2) * (p z * (z : ℝ) ^ 2) := by
      intro z hz; rw [hcast z hz]; field_simp; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    exact mul_pos (by positivity) hvar
  have hap : Aperiodic (redSupp S a d) (redLaw p a d) := aperiodic_redLaw hS ha hz
  have hsumR2 : ∑ y ∈ redSupp S a d, redLaw p a d y = 1 := hsumR
  have hmeanR2 : ∑ y ∈ redSupp S a d, (redLaw p a d y) * ((y : ℝ) - (-(a : ℝ) / d)) = 0 := hmeanR
  -- reorder products to `q y * (y - μ)` form already; variance likewise
  obtain ⟨s, Γ, hfacts, hres⟩ := local_dichotomy_gen (redSupp S a d) (redLaw p a d)
    (-(a : ℝ) / d) (Kb ((r : ℝ) / d)) hsumR hmeanR hvarR (Kb_pole _)
    (fun n => imbalance S p n)
    (fun n θ => E (redSupp S a d) (redLaw p a d) n
      (fun m => W (if (n * a) % d ≠ 0 then 1 else 0) (m + (n * a) / d) θ))
    (fun n => by
      unfold E
      exact continuous_finsetSum _ (fun f _ => continuous_const.mul (continuous_W _ _)))
    (fun n => (n * a) % d = r)
    (fun n hN θ h0 hπ => by
      refine g_form _ _ a d hdpos n r hN θ ?_
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne')
    (fun n => imbalance_eq_integral_reduced hdpos hdiv n)
    (fun δ hδ hδπ => by
      obtain ⟨ρ, K, h1, h2, h3, h4⟩ := tail_W_bound (fun z => hn _) hsumR hap hδ hδπ
      refine ⟨ρ, K, h1, h2, h3, fun n _ => h4 n _ _ ?_ ?_⟩ <;> split_ifs <;> norm_num)
  exact ⟨s, Γ, hfacts, hres⟩

end JeffriesDiceTournaments.Ties
end SolTiesFile34

section SolTiesFile35

open Complex Filter Topology Set

namespace JeffriesDiceTournaments.Ties

theorem mgf_eq_Fr {S : Finset ℤ} {p : ℤ → ℝ} {a d : ℤ} (hd : d ≠ 0) (hdiv : ∀ z ∈ S, d ∣ z - a)
    (u : ℝ) :
    mgf S p u = Fr (redSupp S a d) (redLaw p a d) (-(a : ℝ) / d) ((d : ℝ) * u) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  unfold Fr mgf
  rw [redLaw_sum_gen hdiv (fun y => Real.exp (((y : ℝ) - (-(a : ℝ) / d)) * ((d : ℝ) * u)))]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hc : (((z - a) / d : ℤ) : ℝ) = ((z : ℝ) - a) / d := by
    have := Int.cast_div (α := ℝ) (hdiv z hz) hdR
    simpa using this
  rw [hc]
  congr 2
  field_simp
  ring

theorem hardStep_core {S : Finset ℤ} {p : ℤ → ℝ} (hn : ∀ z, 0 ≤ p z) (hs : ∀ z ∉ S, p z = 0)
    (hS : ∀ z ∈ S, p z ≠ 0) (hsum : ∑ z ∈ S, p z = 1) (hmean : ∑ z ∈ S, (z : ℝ) * p z = 0)
    (hvar : 0 < ∑ z ∈ S, p z * (z : ℝ) ^ 2) (hasymm : ∃ z, p z ≠ p (-z)) :
    ∀ᶠ n : ℕ in atTop, imbalance S p n ≠ 0 := by
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hsum; simp at hsum
  obtain ⟨a, ha⟩ := hne
  have hz : ∃ z ∈ S, z ≠ a := by
    by_contra h
    push Not at h
    have h1 : ∑ z ∈ S, (z : ℝ) * p z = a * ∑ z ∈ S, p z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z hz => by rw [h z hz]
    rw [hsum, mul_one] at h1
    have ha0 : (a : ℝ) = 0 := by linarith
    have h2 : ∑ z ∈ S, p z * (z : ℝ) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [h z hz, ha0]; ring
    linarith
  set d := span S a with hd
  have hd0 : d ≠ 0 := span_ne_zero hz
  have hdpos : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd0)
  have hdiv : ∀ z ∈ S, d ∣ z - a := fun z hz => span_dvd z hz
  have hsymm_of : ∀ r ∈ Finset.Ico (0:ℤ) d,
      ∀ᶠ n : ℕ in atTop, (n * a) % d = r → imbalance S p n ≠ 0 := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    obtain ⟨s, Γ, hf, h | h⟩ := periodic_dichotomy hn hsum hmean hvar hS ha hz r
    · exfalso
      have hRq : ∀ z, 0 ≤ redLaw p a d z := fun z => hn _
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
      have hcast : ∀ z ∈ S, (((z - a) / d : ℤ) : ℝ) = ((z : ℝ) - a) / d := by
        intro z hz
        have := Int.cast_div (α := ℝ) (hdiv z hz) hdR
        simpa using this
      have hsumR : ∑ y ∈ redSupp S a d, redLaw p a d y = 1 := by rw [redLaw_sum hdiv]; exact hsum
      have hmeanR : ∑ y ∈ redSupp S a d, redLaw p a d y * ((y : ℝ) - (-(a : ℝ) / d)) = 0 := by
        rw [redLaw_sum_gen hdiv (fun y => (y : ℝ) - (-(a : ℝ) / d))]
        have : ∀ z ∈ S, p z * ((((z - a) / d : ℤ) : ℝ) - (-(a : ℝ) / d)) = (1 / d) * ((z : ℝ) * p z) := by
          intro z hz; rw [hcast z hz]; field_simp; ring
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hmean, mul_zero]
      have hvarR : 0 < ∑ y ∈ redSupp S a d, redLaw p a d y * ((y : ℝ) - (-(a : ℝ) / d)) ^ 2 := by
        rw [redLaw_sum_gen hdiv (fun y => ((y : ℝ) - (-(a : ℝ) / d)) ^ 2)]
        have : ∀ z ∈ S, p z * ((((z - a) / d : ℤ) : ℝ) - (-(a : ℝ) / d)) ^ 2 =
            (1 / (d : ℝ) ^ 2) * (p z * (z : ℝ) ^ 2) := by
          intro z hz; rw [hcast z hz]; field_simp; ring
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
        exact mul_pos (by positivity) hvar
      have hβ0 : 0 ≤ (r : ℝ) / d := div_nonneg (by exact_mod_cast hr.1) (by exact_mod_cast hdpos.le)
      have hβ1 : (r : ℝ) / d < 1 := by
        rw [div_lt_one (by exact_mod_cast hdpos)]; exact_mod_cast hr.2
      have hev := even_of_vanishing hRq hsumR hmeanR hvarR hβ0 hβ1 hf h
      have hmg : ∀ u : ℝ, mgf S p u = mgf S p (-u) := by
        intro u
        rw [mgf_eq_Fr (p := p) hd0 hdiv u, mgf_eq_Fr (p := p) hd0 hdiv (-u)]
        have := hev (((d : ℝ) * u : ℝ) : ℂ)
        rw [Fcx_ofReal'] at this
        have h2 : Fcx (redSupp S a d) (redLaw p a d) (-(a : ℝ) / d) (-(((d : ℝ) * u : ℝ) : ℂ)) =
            ((Fr (redSupp S a d) (redLaw p a d) (-(a : ℝ) / d) (-((d : ℝ) * u)) : ℝ) : ℂ) := by
          rw [← Fcx_ofReal']; push_cast; rfl
        rw [h2] at this
        have h3 : (d : ℝ) * (-u) = -((d : ℝ) * u) := by ring
        rw [h3]
        exact_mod_cast this
      obtain ⟨z, hz'⟩ := hasymm
      exact hz' (symm_of_mgf_even hs hmg z)
    · exact h
  have hall := (Filter.eventually_all_finset (Finset.Ico (0:ℤ) d)).mpr hsymm_of
  filter_upwards [hall] with n hn'
  have hr : (n * a) % d ∈ Finset.Ico (0:ℤ) d :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hd0, Int.emod_lt_of_pos _ hdpos⟩
  exact hn' _ hr rfl

/-- The hard step of `ties.md`: a mean-zero nonsymmetric bounded integer law has eventually
nonvanishing imbalance. -/
theorem hardStep : HardStep := by
  intro S p hn hs hsum hmean hasymm
  classical
  set S' := S.filter (fun z => p z ≠ 0) with hS'
  have hs' : ∀ z ∉ S', p z = 0 := by
    intro z hz
    by_cases hzS : z ∈ S
    · by_contra h
      exact hz (Finset.mem_filter.mpr ⟨hzS, h⟩)
    · exact hs z hzS
  have hsum' : ∑ z ∈ S', p z = 1 := by
    rw [← hsum, hS', Finset.sum_filter_of_ne]
    intro z _ h; exact h
  have hmean' : ∑ z ∈ S', (z : ℝ) * p z = 0 := by
    rw [← hmean, hS', Finset.sum_filter_of_ne]
    intro z _ h hz; exact h (by rw [hz]; ring)
  have hvar := var_pos_of_asymm S' p hn hs' hasymm
  have hcore := hardStep_core (S := S') hn hs' (fun z hz => (Finset.mem_filter.mp hz).2) hsum'
    hmean' hvar hasymm
  have heq : ∀ n, imbalance S p n = imbalance S' p n := fun n => by
    rw [imbalance_eq_E, imbalance_eq_E]; exact E_filter n sgnZ
  filter_upwards [hcore] with n hn'
  rw [heq n]; exact hn'

/-- The mission statement: infinitely many ties force ties at every roll count. -/
theorem jeffries_dice_ties (S : Finset ℤ) (p : ℤ → ℝ) (hn : ∀ z, 0 ≤ p z)
    (hs : ∀ z ∉ S, p z = 0) (ht : ∑ z ∈ S, p z = 1)
    (hi : {n : ℕ | 0 < n ∧ imbalance S p n = 0}.Infinite) :
    (∀ z, p z = p (-z)) ∧ ∀ n : ℕ, 0 < n → imbalance S p n = 0 :=
  infinite_ties_of_hardStep hardStep S p hn hs ht hi

end JeffriesDiceTournaments.Ties
end SolTiesFile35


open Prove2MeRecurringTies

theorem solution (S : Finset ℤ) (p : ℤ → ℝ)
    (hn : ∀ z, 0 ≤ p z) (hs : ∀ z ∉ S, p z = 0) (ht : ∑ z ∈ S, p z = 1)
    (hi : {n : ℕ | 0 < n ∧ imbalance S p n = 0}.Infinite) :
    (∀ z, p z = p (-z)) ∧ ∀ n : ℕ, 0 < n → imbalance S p n = 0 := by
  have h := JeffriesDiceTournaments.Ties.jeffries_dice_ties S p hn hs ht ?_
  · refine ⟨h.1, fun n hn0 => ?_⟩
    exact h.2 n hn0
  · simpa [Prove2MeRecurringTies.imbalance, JeffriesDiceTournaments.Ties.imbalance] using hi
