import Conjectures.FinelyOpenFinitePaths.Calc
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The fundamental solution

The Laplacian of the radial profile composed with a quadratic polynomial, the superharmonicity of
the fundamental solution, and the identity `∫ Φ Δψ = -κ ψ(0)`.
-/

open MeasureTheory Set Filter Metric Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

namespace FinelyOpenFinitePaths

variable {n : ℕ}

/-- The constant in the derivative of the profile. -/
noncomputable def cst (n : ℕ) : ℝ := if n = 2 then 1 / 2 else ((n : ℝ) - 2) / 2

lemma cst_pos (hn : 2 ≤ n) : 0 < cst n := by
  unfold cst
  split_ifs with h
  · norm_num
  · have : (2 : ℝ) < n := by exact_mod_cast lt_of_le_of_ne hn (Ne.symm h)
    linarith

lemma hasDerivAt_profile {q : ℝ} (hq : 0 < q) :
    HasDerivAt (profile n) (-cst n * q ^ (-(n : ℝ) / 2)) q := by
  by_cases h : n = 2
  · subst h
    have h1 : (profile 2) = fun q => -(Real.log q) / 2 := by ext q; simp [profile]
    rw [h1]
    convert ((Real.hasDerivAt_log hq.ne').neg.div_const 2) using 1
    rw [show (-((2 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, cst, ite_eq_left rfl]
    ring
  · have h1 : (profile n) = fun q => q ^ ((2 - n : ℝ) / 2) := by ext q; simp [profile, h]
    rw [h1]
    convert Real.hasDerivAt_rpow_const (Or.inl hq.ne') using 1
    rw [cst, ite_eq_right h, show (2 - n : ℝ) / 2 - 1 = -(n : ℝ) / 2 by ring]
    ring

lemma profile_antitone (hn : 2 ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    profile n b ≤ profile n a := by
  have : AntitoneOn (profile n) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun q hq => (hasDerivAt_profile hq).continuousAt.continuousWithinAt)
      (fun q hq => (hasDerivAt_profile (interior_subset hq)).differentiableAt.differentiableWithinAt)
      fun q hq => ?_
    have hq : 0 < q := interior_subset hq
    rw [(hasDerivAt_profile hq).deriv]
    have := (cst_pos hn).le
    have := Real.rpow_nonneg hq.le (-(n : ℝ) / 2)
    nlinarith [mul_nonneg ‹0 ≤ cst n› this]
  exact this ha (lt_of_lt_of_le ha hab) hab

lemma profile_strictAnti (hn : 2 ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    profile n b < profile n a := by
  have : StrictAntiOn (profile n) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun q hq => (hasDerivAt_profile hq).continuousAt.continuousWithinAt)
      fun q hq => ?_
    have hq : 0 < q := interior_subset hq
    rw [(hasDerivAt_profile hq).deriv]
    have := mul_pos (cst_pos hn) (Real.rpow_pos_of_pos hq (-(n : ℝ) / 2))
    linarith
  exact this ha (ha.trans hab) hab

lemma contDiffAt_profile {q : ℝ} (hq : 0 < q) (k : ℕ∞) : ContDiffAt ℝ k (profile n) q := by
  by_cases h : n = 2
  · have h1 : (profile n) = fun q => -(Real.log q) / 2 := by ext q; simp [profile, h]
    rw [h1]
    exact ((Real.contDiffAt_log.2 hq.ne').neg).div_const 2
  · have h1 : (profile n) = fun q => q ^ ((2 - n : ℝ) / 2) := by ext q; simp [profile, h]
    rw [h1]
    exact Real.contDiffAt_rpow_const_of_ne hq.ne'

/-- The quadratic polynomial `α ‖y‖² - 2 ⟨x, y⟩ + β`. -/
noncomputable def quad (α β : ℝ) (x y : Eu n) : ℝ := α * ‖y‖ ^ 2 - 2 * inner ℝ x y + β

lemma contDiff_quad (α β : ℝ) (x : Eu n) {k : ℕ∞} : ContDiff ℝ k (quad α β x) := by
  unfold quad
  exact ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub
    (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))).add contDiff_const

lemma fderiv_quad (α β : ℝ) (x y : Eu n) (i : Fin n) :
    fderiv ℝ (quad α β x) y (ev i) = 2 * (α * y i - x i) := by
  have h : HasFDerivAt (quad α β x)
      ((α • ((2 : ℕ) • (innerSL ℝ y : Eu n →L[ℝ] ℝ))) - (2 : ℝ) • (innerSL ℝ x : Eu n →L[ℝ] ℝ)) y := by
    have h1 := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul α
    have h2 := ((innerSL ℝ x : Eu n →L[ℝ] ℝ).hasFDerivAt (x := y)).const_mul 2
    exact (h1.sub h2).add_const β
  rw [h.fderiv]
  simp [inner_ev]
  ring

lemma lap_profile_quad (α β : ℝ) (x y : Eu n) (hq : 0 < quad α β x y) :
    Δ (fun y => profile n (quad α β x y)) y =
      2 * cst n * n * (‖x‖ ^ 2 - α * β) * (quad α β x y) ^ (-(n : ℝ) / 2 - 1) := by
  have hC : ContDiffAt ℝ 2 (fun y => profile n (quad α β x y)) y :=
    (contDiffAt_profile hq 2).comp y (contDiff_quad α β x (k := 2)).contDiffAt
  have hdq : ∀ w : Eu n, DifferentiableAt ℝ (quad α β x) w := fun w =>
    (contDiff_quad α β x (k := 1)).differentiable one_ne_zero w
  have hnear : ∀ᶠ w in 𝓝 y, 0 < quad α β x w :=
    (contDiff_quad α β x (k := 0)).continuous.continuousAt.eventually_const_lt hq
  have h1 : ∀ i, (fun w => fderiv ℝ (fun y => profile n (quad α β x y)) w (ev i)) =ᶠ[𝓝 y]
      fun w => -cst n * (quad α β x w) ^ (-(n : ℝ) / 2) * (2 * (α * w i - x i)) := by
    intro i
    filter_upwards [hnear] with w hw
    have := (hasDerivAt_profile (n := n) hw).comp_hasFDerivAt w (hdq w).hasFDerivAt
    rw [show (fun y => profile n (quad α β x y)) = profile n ∘ quad α β x from rfl, this.fderiv,
      _root_.smul_apply, fderiv_quad, smul_eq_mul]
  rw [lap_eq_sum hC]
  set q := quad α β x y with hqdef
  have h2 : ∀ i, fderiv ℝ (fun w => fderiv ℝ (fun y => profile n (quad α β x y)) w (ev i)) y (ev i) =
      cst n * (n / 2) * q ^ (-(n : ℝ) / 2 - 1) * (2 * (α * y i - x i)) ^ 2
        - cst n * q ^ (-(n : ℝ) / 2) * (2 * α) := by
    intro i
    rw [(h1 i).fderiv_eq]
    have e1 : HasFDerivAt (fun w => (quad α β x w) ^ (-(n : ℝ) / 2))
        ((-(n : ℝ) / 2 * q ^ (-(n : ℝ) / 2 - 1)) • fderiv ℝ (quad α β x) y) y :=
      (hdq y).hasFDerivAt.rpow_const (Or.inl hq.ne')
    have e2 : HasFDerivAt (fun w : Eu n => 2 * (α * w i - x i))
        ((2 : ℝ) • (α • (EuclideanSpace.proj i : Eu n →L[ℝ] ℝ))) y :=
      (((EuclideanSpace.proj i : Eu n →L[ℝ] ℝ).hasFDerivAt.const_mul α).sub_const _).const_mul 2
    refine (congrArg (· (ev i)) ((e1.const_mul (-cst n)).mul e2).fderiv).trans ?_
    simp only [_root_.add_apply, _root_.smul_apply, fderiv_quad, smul_eq_mul]
    simp [ev]
    ring
  simp_rw [h2]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h3 : ∑ i, (2 * (α * y i - x i)) ^ 2 = 4 * (α * q + (‖x‖ ^ 2 - α * β)) := by
    have e1 : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
    have e2 : ‖y‖ ^ 2 = ∑ i, y i ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
    have e3 : inner ℝ x y = ∑ i, x i * y i := by simp [PiLp.inner_apply, mul_comm]
    rw [hqdef, quad, e1, e2, e3]
    have : ∀ i, (2 * (α * y i - x i)) ^ 2 = 4 * α ^ 2 * y i ^ 2 - 8 * α * (x i * y i) + 4 * x i ^ 2 :=
      fun i => by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    ring
  rw [h3]
  have h4 : q ^ (-(n : ℝ) / 2) = q ^ (-(n : ℝ) / 2 - 1) * q := by
    rw [← Real.rpow_add_one hq.ne']; congr 1; ring
  rw [h4, nsmul_eq_mul]
  ring

/-! ### Superharmonic functions from the Laplacian -/

lemma superharmonicOn_coe (hn : 1 ≤ n) {f : Eu n → ℝ} {Ω : Set (Eu n)} (hΩ : IsOpen Ω)
    (hf : ∀ y ∈ Ω, ContDiffAt ℝ 2 f y) (hΔ : ∀ y ∈ Ω, Δ f y ≤ 0) :
    SuperharmonicOn (fun y => (f y : EReal)) Ω where
  lsc := (continuous_coe_real_ereal.comp_continuousOn fun y hy =>
    (hf y hy).continuousAt.continuousWithinAt).lowerSemicontinuousOn
  ne_bot _ _ := EReal.coe_ne_bot _
  exists_ne_top z hz := ⟨z, mem_connectedComponentIn hz, EReal.coe_ne_top _⟩
  mean_le z r hr h _ := by
    refine ⟨Eventually.of_forall fun y => EReal.coe_ne_top _, ?_, ?_⟩
    · exact ContinuousOn.integrableOn_compact (isCompact_closedBall z r) fun y hy =>
        (hf y (h hy)).continuousAt.continuousWithinAt
    · exact average_le_aux hn hΩ hf hr h fun y hy => hΔ y (h hy)

/-- The smooth approximations of the fundamental solution with pole `x`. -/
noncomputable def fundEps (ε : ℝ) (x y : Eu n) : ℝ := profile n (‖y - x‖ ^ 2 + ε ^ 2)

lemma quad_one (x y : Eu n) (e : ℝ) : quad 1 (‖x‖ ^ 2 + e) x y = ‖y - x‖ ^ 2 + e := by
  rw [quad, norm_sub_sq_real, real_inner_comm]; ring

lemma fundEps_eq (ε : ℝ) (x : Eu n) :
    fundEps ε x = fun y => profile n (quad 1 (‖x‖ ^ 2 + ε ^ 2) x y) := by
  ext y; rw [quad_one, fundEps]

lemma contDiff_fundEps {ε : ℝ} (hε : 0 < ε) (x : Eu n) (k : ℕ∞) : ContDiff ℝ k (fundEps ε x) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rw [fundEps_eq]
  refine (contDiffAt_profile ?_ k).comp y (contDiff_quad _ _ x).contDiffAt
  rw [quad_one]; positivity

lemma lap_fundEps {ε : ℝ} (hε : 0 < ε) (x y : Eu n) :
    Δ (fundEps ε x) y = -(2 * cst n * n * ε ^ 2 * (‖y - x‖ ^ 2 + ε ^ 2) ^ (-(n : ℝ) / 2 - 1)) := by
  rw [fundEps_eq, lap_profile_quad _ _ _ _ (by rw [quad_one]; positivity), quad_one]
  ring

lemma lap_fundEps_nonpos (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (x y : Eu n) :
    Δ (fundEps ε x) y ≤ 0 := by
  rw [lap_fundEps hε, neg_nonpos]
  have := (cst_pos hn).le
  positivity

/-- The sequence of approximations. -/
noncomputable def eps (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

lemma eps_pos (k : ℕ) : 0 < eps k := Nat.one_div_pos_of_nat

lemma eps_le_one (k : ℕ) : eps k ≤ 1 := by
  rw [eps, div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

lemma tendsto_eps : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma tendsto_fundEps {x y : Eu n} (hy : y ≠ x) :
    Tendsto (fun k => fundEps (eps k) x y) atTop (𝓝 (fundamental (y - x))) := by
  have hp : 0 < ‖y - x‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hy); positivity
  have h1 : Tendsto (fun k => ‖y - x‖ ^ 2 + eps k ^ 2) atTop (𝓝 (‖y - x‖ ^ 2)) := by
    simpa using (tendsto_eps.pow 2).const_add (‖y - x‖ ^ 2)
  exact (hasDerivAt_profile hp).continuousAt.tendsto.comp h1

lemma fundEps_le (hn : 2 ≤ n) {x y : Eu n} (hy : y ≠ x) (ε : ℝ) :
    fundEps ε x y ≤ fundamental (y - x) := by
  have hp : 0 < ‖y - x‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hy); positivity
  exact profile_antitone hn hp (by nlinarith [sq_nonneg ε])

lemma le_fundEps (hn : 2 ≤ n) (x y : Eu n) (k : ℕ) : fundEps 1 x y ≤ fundEps (eps k) x y := by
  have := eps_pos k
  have := eps_le_one k
  refine profile_antitone hn (by positivity) ?_
  nlinarith

lemma measurable_fundamental : Measurable (fundamental : Eu n → ℝ) := by
  have : Measurable (profile n) := by
    unfold profile
    split_ifs <;> fun_prop
  exact this.comp (by fun_prop)

lemma ae_ne (hn : 1 ≤ n) (x : Eu n) (μ : Measure (Eu n)) (hμ : μ ≪ volume) : ∀ᵐ y ∂μ, y ≠ x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact hμ.ae_le (measure_eq_zero_iff_ae_notMem.1 (measure_singleton x))

lemma fundamental_mean (hn : 2 ≤ n) {x z : Eu n} (hz : z ≠ x) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y => fundamental (y - x)) (closedBall z r) ∧
      ⨍ y in closedBall z r, fundamental (y - x) ≤ fundamental (z - x) := by
  set μ := volume.restrict (closedBall z r) with hμ
  have hK := isCompact_closedBall z r
  have hne : ∀ᵐ y ∂μ, y ≠ x := ae_ne (by omega) x μ Measure.restrict_le_self.absolutelyContinuous
  have hIk : ∀ ε, 0 < ε → Integrable (fundEps ε x) μ := fun ε hε =>
    (contDiff_fundEps hε x 0).continuous.continuousOn.integrableOn_compact hK
  have hv : 0 < volume.real (closedBall z r) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ hr).ne' hK.measure_lt_top.ne
  have hmk : ∀ k, ∫ y, fundEps (eps k) x y ∂μ ≤
      volume.real (closedBall z r) * fundamental (z - x) := by
    intro k
    have h1 := average_le_aux (z := z) (by omega : 1 ≤ n) isOpen_univ (fun y _ =>
      (contDiff_fundEps (eps_pos k) x 2).contDiffAt) hr (subset_univ _)
      (fun y _ => lap_fundEps_nonpos hn (eps_pos k) x y)
    rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hv] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (fundEps_le hn hz _) hv.le)
  have hmeas : Measurable fun y => fundamental (y - x) :=
    measurable_fundamental.comp (measurable_id.sub_const x)
  have hdiff : Integrable (fun y => fundamental (y - x) - fundEps 1 x y) μ := by
    refine ⟨(hmeas.sub (contDiff_fundEps one_pos x 0).continuous.measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    swap
    · filter_upwards [hne] with y hy using sub_nonneg.2 (fundEps_le hn hy 1)
    have h1 : ∀ᵐ y ∂μ, ENNReal.ofReal (fundamental (y - x) - fundEps 1 x y) =
        liminf (fun k => ENNReal.ofReal (fundEps (eps k) x y - fundEps 1 x y)) atTop := by
      filter_upwards [hne] with y hy
      exact (((ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_fundEps hy).sub_const _)).liminf_eq).symm
    rw [lintegral_congr_ae h1]
    refine (lintegral_liminf_le fun k => ?_).trans_lt
      (lt_of_le_of_lt (liminf_le_of_le (a := ENNReal.ofReal (volume.real (closedBall z r) *
        fundamental (z - x) - ∫ y, fundEps 1 x y ∂μ)) (by isBoundedDefault) ?_)
        ENNReal.ofReal_lt_top)
    · exact ENNReal.measurable_ofReal.comp ((contDiff_fundEps (eps_pos k) x 0).continuous.measurable.sub
        (contDiff_fundEps one_pos x 0).continuous.measurable)
    · intro b hb
      obtain ⟨k, hk⟩ := hb.exists
      refine hk.trans ?_
      have hs : Integrable (fun y => fundEps (eps k) x y - fundEps 1 x y) μ :=
        (hIk _ (eps_pos k)).sub (hIk 1 one_pos)
      rw [← ofReal_integral_eq_lintegral_ofReal hs
        (Eventually.of_forall fun y => sub_nonneg.2 (le_fundEps hn x y k))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_sub (hIk _ (eps_pos k)) (hIk 1 one_pos)]
      linarith [hmk k]
  have hint : Integrable (fun y => fundamental (y - x)) μ :=
    (hdiff.add (hIk 1 one_pos)).congr (Eventually.of_forall fun y => by simp)
  refine ⟨hint, ?_⟩
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hv]
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence
    (fun y => |fundamental (y - x)| + |fundEps 1 x y|)
    (fun k => (hIk _ (eps_pos k)).aestronglyMeasurable) (hint.abs.add (hIk 1 one_pos).abs) ?_ ?_)
    (Eventually.of_forall hmk)
  · intro k
    filter_upwards [hne] with y hy
    rw [Real.norm_eq_abs, abs_le]
    have h1 := fundEps_le hn hy (eps k)
    have h2 := le_fundEps hn x y k
    constructor <;> linarith [neg_abs_le (fundEps 1 x y), le_abs_self (fundamental (y - x)),
      abs_nonneg (fundEps 1 x y), abs_nonneg (fundamental (y - x))]
  · filter_upwards [hne] with y hy using tendsto_fundEps hy

lemma integrableOn_fundamental (hn : 2 ≤ n) (x : Eu n) {K : Set (Eu n)}
    (hK : Bornology.IsBounded K) : IntegrableOn (fun y => fundamental (y - x)) K := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have : Nontrivial (Eu n) := (EuclideanSpace.equiv (Fin n) ℝ).toEquiv.nontrivial
  obtain ⟨z, hz⟩ := exists_ne x
  obtain ⟨r, hr⟩ := hK.subset_closedBall z
  exact (fundamental_mean hn hz (r := max r 1) (by positivity)).1.mono_set
    (hr.trans (closedBall_subset_closedBall (le_max_left _ _)))

/-- The value of `-∫ Δ Φ₁`. -/
noncomputable def kap (n : ℕ) : ℝ :=
  ∫ w : Eu n, 2 * cst n * n * (‖w‖ ^ 2 + 1) ^ (-(n : ℝ) / 2 - 1)

lemma integrable_kap : Integrable fun w : Eu n =>
    2 * cst n * n * (‖w‖ ^ 2 + 1) ^ (-(n : ℝ) / 2 - 1) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Eu n) (μ := volume) (r := (n : ℝ) + 2) (by simp)
  refine (h.const_mul (2 * cst n * n)).congr (Eventually.of_forall fun w => ?_)
  simp only
  rw [add_comm 1, show -((n : ℝ) + 2) / 2 = -(n : ℝ) / 2 - 1 by ring]

lemma kap_pos (hn : 2 ≤ n) : 0 < kap n := by
  have h1 := cst_pos hn
  have h2 : (0 : ℝ) < n := by positivity
  refine integral_pos_iff_support_of_nonneg (fun w => ?_) integrable_kap |>.2 ?_
  · positivity
  · have : Function.support (fun w : Eu n => 2 * cst n * n * (‖w‖ ^ 2 + 1) ^ (-(n : ℝ) / 2 - 1)) =
        univ := eq_univ_of_forall fun w => (by positivity : _ ≠ (0 : ℝ))
    rw [this]
    exact Measure.measure_univ_pos.2 (NeZero.ne _)

/-- The fundamental solution inverts the Laplacian up to the factor `-kap n`. -/
theorem integral_fundamental_mul_lap (hn : 2 ≤ n) (x : Eu n) {ψ : Eu n → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) :
    ∫ y, fundamental (y - x) * Δ ψ y = -(kap n * ψ x) := by
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hc
  have hlc := hasCompactSupport_lap hc
  obtain ⟨M', hM'⟩ := (continuous_lap hψ).bounded_above_of_compact_support hlc
  have hlhs : Tendsto (fun k => ∫ y, fundEps (eps k) x y * Δ ψ y) atTop
      (𝓝 (∫ y, fundamental (y - x) * Δ ψ y)) := by
    have hne := ae_ne (by omega : 1 ≤ n) x volume Measure.AbsolutelyContinuous.rfl
    have hK : IntegrableOn (fun y => fundamental (y - x)) (tsupport (Δ ψ)) :=
      integrableOn_fundamental hn x hlc.isCompact.isBounded
    refine tendsto_integral_of_dominated_convergence
      (fun y => (tsupport (Δ ψ)).indicator (fun y => (|fundamental (y - x)| + |fundEps 1 x y|) * M') y)
      (fun k => ((contDiff_fundEps (eps_pos k) x 0).continuous.mul
        (continuous_lap hψ)).aestronglyMeasurable) ?_ ?_ ?_
    · rw [integrable_indicator_iff (isClosed_tsupport _).measurableSet]
      exact (hK.abs.add ((contDiff_fundEps one_pos x 0).continuous.abs.continuousOn.integrableOn_compact
        hlc.isCompact)).mul_const M'
    · intro k
      filter_upwards [hne] with y hy
      by_cases hy' : y ∈ tsupport (Δ ψ)
      · rw [indicator_of_mem hy', norm_mul]
        refine mul_le_mul ?_ (hM' y) (norm_nonneg _) (by positivity)
        rw [Real.norm_eq_abs, abs_le]
        have h1 := fundEps_le hn hy (eps k)
        have h2 := le_fundEps hn x y k
        constructor <;> linarith [neg_abs_le (fundEps 1 x y), le_abs_self (fundamental (y - x)),
          abs_nonneg (fundEps 1 x y), abs_nonneg (fundamental (y - x))]
      · rw [indicator_of_notMem hy', image_eq_zero_of_notMem_tsupport hy', mul_zero, norm_zero]
    · filter_upwards [hne] with y hy using (tendsto_fundEps hy).mul_const _
  have hrhs : ∀ k, ∫ y, fundEps (eps k) x y * Δ ψ y =
      -∫ w : Eu n, ψ (x + eps k • w) * (2 * cst n * n * (‖w‖ ^ 2 + 1) ^ (-(n : ℝ) / 2 - 1)) := by
    intro k
    have hε := eps_pos k
    set ε := eps k
    rw [integral_mul_lap_comm (contDiff_fundEps hε x 2) hψ hc]
    have h1 := Measure.integral_comp_smul volume (fun y => ψ (x + y) * Δ (fundEps ε x) (x + y)) ε
    rw [integral_add_left_eq_self (fun y => ψ y * Δ (fundEps ε x) y) x] at h1
    have hp : ε ^ Module.finrank ℝ (Eu n) ≠ 0 := by positivity
    rw [abs_of_nonneg (by positivity), smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hp] at h1
    rw [← h1, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [lap_fundEps hε, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    rw [show (ε * ‖w‖) ^ 2 + ε ^ 2 = ε ^ 2 * (‖w‖ ^ 2 + 1) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
    have h2 : ε ^ Module.finrank ℝ (Eu n) * (ε ^ 2 * (ε ^ 2) ^ (-(n : ℝ) / 2 - 1)) = 1 := by
      rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
        ← Real.rpow_natCast ε n, ← Real.rpow_add hε, ← Real.rpow_add hε]
      convert Real.rpow_zero ε using 2
      push_cast; ring
    linear_combination (-(ψ (x + ε • w) * (2 * cst n * n * (‖w‖ ^ 2 + 1) ^ (-(n : ℝ) / 2 - 1)))) * h2
  have hlim : Tendsto (fun k => ∫ w : Eu n, ψ (x + eps k • w) *
      (2 * cst n * n * (‖w‖ ^ 2 + 1) ^ (-(n : ℝ) / 2 - 1))) atTop (𝓝 (ψ x * kap n)) := by
    rw [kap, ← integral_const_mul]
    refine tendsto_integral_of_dominated_convergence
      (fun w => M * ‖2 * cst n * n * (‖w‖ ^ 2 + 1) ^ (-(n : ℝ) / 2 - 1)‖) (fun k => ?_)
      (integrable_kap.norm.const_mul M) (fun k => Eventually.of_forall fun w => ?_)
      (Eventually.of_forall fun w => ?_)
    · exact ((hψ.continuous.comp (by fun_prop)).aestronglyMeasurable).mul
        integrable_kap.aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · refine Tendsto.mul_const _ ((hψ.continuous.tendsto x).comp ?_)
      simpa using (tendsto_eps.smul_const w).const_add x
  rw [mul_comm]
  exact tendsto_nhds_unique hlhs (by simpa only [hrhs] using hlim.neg)

end FinelyOpenFinitePaths
