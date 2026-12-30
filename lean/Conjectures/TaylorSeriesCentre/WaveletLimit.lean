import Conjectures.TaylorSeriesCentre.Wavelet
import Mathlib.MeasureTheory.Function.Floor

/-!
# The limit of the coefficient sums of a transported packet

The coefficient sums are Riemann sums of `|hat X|` for a family of functions `X` that converges.
-/

namespace TaylorSeriesCentre

open MeasureTheory Real FourierTransform SchwartzMap Filter Topology

noncomputable section

/-- A step function on a grid of step `h` has the corresponding sum as its integral. -/
lemma integral_step {φ : ℤ → ℝ} (hφ : ∀ n, 0 ≤ φ n) (hs : Summable φ) {h : ℝ} (hh : 0 < h)
    (A : ℝ) : ∫ u, φ ⌊(u + A) / h⌋ = h * ∑' n, φ n := by
  have hmeas : Measurable fun v : ℝ => φ ⌊v⌋ := (measurable_of_countable φ).comp Int.measurable_floor
  have h1 : ∫ v : ℝ, φ ⌊v⌋ = ∑' n, φ n := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun v => hφ _)
      hmeas.aestronglyMeasurable, ← setLIntegral_univ, ← iUnion_Ico_intCast ℝ,
      lintegral_iUnion (fun n => measurableSet_Ico) (Set.pairwise_disjoint_Ico_intCast ℝ)]
    have h2 : ∀ n : ℤ, ∫⁻ v in Set.Ico (n : ℝ) (n + 1), ENNReal.ofReal (φ ⌊v⌋) =
        ENNReal.ofReal (φ n) := by
      intro n
      rw [setLIntegral_congr_fun (g := fun _ => ENNReal.ofReal (φ n)) measurableSet_Ico
        (fun v hv => by simp only [Int.floor_eq_iff.2 hv])]
      simp
    simp_rw [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg hφ hs, ENNReal.toReal_ofReal (tsum_nonneg hφ)]
  have h3 := integral_add_right_eq_self (μ := volume) (fun u : ℝ => φ ⌊u / h⌋) A
  rw [h3, Measure.integral_comp_div (fun v => φ ⌊v⌋) h, h1, abs_of_pos hh, smul_eq_mul]

lemma summable_shift {h : ℝ} (hh : 0 < h) (A : ℝ) :
    Summable fun n : ℤ => (1 + (h * n - A) ^ 2)⁻¹ := by
  obtain ⟨K, hK, hlat⟩ := lattice_sum_le
  have h1 : Summable fun n : ℤ => (1 + ((n : ℝ) - A / h) ^ 2)⁻¹ :=
    summable_of_sum_le (fun n => by positivity)
      (fun S => hlat ℤ S id Function.injective_id (A / h))
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (h1.mul_left (1 + (h ^ 2)⁻¹))
  have e : (h * n - A) ^ 2 = h ^ 2 * ((n : ℝ) - A / h) ^ 2 := by field_simp
  rw [e, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  set y := ((n : ℝ) - A / h) ^ 2
  have hy : 0 ≤ y := sq_nonneg _
  have e2 : (1 + (h ^ 2)⁻¹) * (1 + h ^ 2 * y) = 1 + (h ^ 2)⁻¹ + h ^ 2 * y + y := by
    field_simp; ring
  rw [e2]
  have : 0 ≤ (h ^ 2)⁻¹ := by positivity
  have : 0 ≤ h ^ 2 * y := by positivity
  linarith

/-- Second order Taylor expansion with a uniform bound. -/
lemma taylor_two {ψ ψ1 ψ2 : ℝ → ℝ} (h1 : ∀ u, HasDerivAt ψ (ψ1 u) u)
    (h2 : ∀ u, HasDerivAt ψ1 (ψ2 u) u) (h0 : ψ 0 = 0) {L ε δ : ℝ}
    (hb : ∀ v, |v| ≤ δ → |ψ2 v - L| ≤ ε) {v : ℝ} (hv : |v| ≤ δ) :
    |ψ v - ψ1 0 * v - L * v ^ 2 / 2| ≤ ε * v ^ 2 := by
  have hc : Convex ℝ (Set.Icc (-|v|) |v|) := convex_Icc _ _
  have z0 : (0 : ℝ) ∈ Set.Icc (-|v|) |v| := ⟨by simp, abs_nonneg v⟩
  have hvv : v ∈ Set.Icc (-|v|) |v| := ⟨neg_abs_le v, le_abs_self v⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hb v hv)
  have s1 : ∀ x ∈ Set.Icc (-|v|) |v|, |ψ1 x - ψ1 0 - L * x| ≤ ε * |v| := by
    intro x hx
    have := hc.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => ψ1 x - L * x)
      (f' := fun x => ψ2 x - L) (C := ε)
      (fun y _ => (((h2 y).fun_sub ((hasDerivAt_id' y).const_mul L)).congr_deriv
        (by ring)).hasDerivWithinAt)
      (fun y hy => hb y ((abs_le.2 hy).trans hv)) z0 hx
    simp only [Real.norm_eq_abs, mul_zero, sub_zero] at this
    have e : ψ1 x - L * x - ψ1 0 = ψ1 x - ψ1 0 - L * x := by ring
    rw [e] at this
    exact this.trans (mul_le_mul_of_nonneg_left (abs_le.2 hx) hε)
  have := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => ψ x - ψ1 0 * x - L * x ^ 2 / 2)
    (f' := fun x => ψ1 x - ψ1 0 - L * x) (C := ε * |v|)
    (fun y _ => ((((h1 y).fun_sub ((hasDerivAt_id' y).const_mul (ψ1 0))).fun_sub
      ((((hasDerivAt_id' y).fun_pow 2).const_mul L).div_const 2)).congr_deriv
        (by norm_num; ring)).hasDerivWithinAt) s1 z0 hvv
  simp only [Real.norm_eq_abs, h0, mul_zero, sub_zero] at this
  refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
  · congr 1; ring
  · rw [mul_assoc, abs_mul_abs_self]; ring

/-- The limit of `wavelet F h p ψ`. -/
def limitWavelet (F : ℝ → ℂ) (p L σ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((L * σ ^ 2 / 2 : ℝ) : ℂ)) * F (p * σ)

theorem tendsto_wavelet_sum {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    (F : 𝓢(ℝ, ℂ)) {a A1 A2 : ℝ} (ha : 0 < a) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (h A : ι → ℝ) (ψ ψ1 ψ2 : ι → ℝ → ℝ)
    (hgood : ∀ᶠ i in l, 0 < h i ∧ h i ≤ 1 ∧ (∀ u, HasDerivAt (ψ i) (ψ1 i u) u) ∧
      (∀ u, HasDerivAt (ψ1 i) (ψ2 i u) u) ∧ ψ i 0 = 0 ∧ (∀ u, a ≤ ψ1 i u) ∧
      (∀ u, |ψ1 i u| ≤ A1) ∧ (∀ u, |ψ2 i u| ≤ A2))
    (hh : Tendsto h l (𝓝 0)) {p L : ℝ} (hp : Tendsto (fun i => ψ1 i 0) l (𝓝 p))
    (hL : ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l, ∀ v, |v| ≤ δ → |ψ2 i v - L| ≤ ε) :
    Tendsto (fun i => h i * ∑' n : ℤ, ‖hat (wavelet F (h i) (ψ1 i 0) (ψ i)) (h i * n - A i)‖) l
      (𝓝 (∫ u, ‖hat (limitWavelet F p L) u‖)) := by
  obtain ⟨C, hC, hbd⟩ := wavelet_bounds F ha hA1 hA2
  set X : ι → ℝ → ℂ := fun i => wavelet F (h i) (ψ1 i 0) (ψ i) with hX
  have hbd' : ∀ᶠ i in l, 0 < h i ∧ h i ≤ 1 ∧ Continuous (X i) ∧
      (∀ σ, ‖X i σ‖ ≤ C * (1 + σ ^ 2)⁻¹) ∧ ∀ ξ, ‖hat (X i) ξ‖ ≤ C * (1 + ξ ^ 2)⁻¹ := by
    filter_upwards [hgood] with i hi
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hi
    obtain ⟨k1, k2, k3⟩ := hbd (h i) (ψ i) (ψ1 i) (ψ2 i) g1 g2 g3 g4 g5 g6 g7 g8
    exact ⟨g1, g2, k1, k2, k3⟩
  -- pointwise convergence of the phase
  have hphase : ∀ σ, Tendsto (fun i => (ψ i (h i * σ) - ψ1 i 0 * (h i * σ)) / h i ^ 2) l
      (𝓝 (L * σ ^ 2 / 2)) := by
    intro σ
    rw [Metric.tendsto_nhds]
    intro ε hε
    set ε' := ε / (2 * (σ ^ 2 + 1)) with hε'
    have hε0 : 0 < ε' := by positivity
    obtain ⟨δ, hδ, hev⟩ := hL ε' hε0
    have hsmall : ∀ᶠ i in l, |h i * σ| ≤ δ := by
      have : Tendsto (fun i => |h i * σ|) l (𝓝 0) := by
        simpa using (hh.mul_const σ).abs
      exact (this.eventually (gt_mem_nhds hδ)).mono fun i hi => le_of_lt hi
    filter_upwards [hgood, hev, hsmall] with i hi hi2 hi3
    obtain ⟨g1, g2, g3, g4, g5, -⟩ := hi
    have := taylor_two g3 g4 g5 hi2 hi3
    rw [Real.dist_eq]
    have e : (ψ i (h i * σ) - ψ1 i 0 * (h i * σ)) / h i ^ 2 - L * σ ^ 2 / 2 =
        (ψ i (h i * σ) - ψ1 i 0 * (h i * σ) - L * (h i * σ) ^ 2 / 2) / h i ^ 2 := by
      field_simp
    rw [e, abs_div, abs_of_pos (by positivity : 0 < h i ^ 2), div_lt_iff₀ (by positivity)]
    calc _ ≤ ε' * (h i * σ) ^ 2 := this
      _ = ε' * σ ^ 2 * h i ^ 2 := by ring
      _ < ε * h i ^ 2 := by
        gcongr
        rw [hε', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [sq_nonneg σ]
  have hscale : ∀ σ, Tendsto (fun i => ψ i (h i * σ) / h i) l (𝓝 (p * σ)) := by
    intro σ
    have h1 := ((hphase σ).mul hh).add (hp.mul_const σ)
    simp only [mul_zero, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hgood] with i hi
    have := hi.1.ne'
    field_simp
    ring
  have hXY : ∀ σ, Tendsto (fun i => X i σ) l (𝓝 (limitWavelet F p L σ)) := by
    intro σ
    refine Tendsto.mul ?_ ((F.continuous.tendsto _).comp (hscale σ))
    exact (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp (hphase σ)).const_mul Complex.I)
  -- convergence of the transforms along moving points
  have hhat : ∀ (u : ℝ) (ξ : ι → ℝ), Tendsto ξ l (𝓝 u) →
      Tendsto (fun i => hat (X i) (ξ i)) l (𝓝 (hat (limitWavelet F p L) u)) := by
    intro u ξ hξ
    refine Tendsto.const_mul _ ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun σ => C * (1 + σ ^ 2)⁻¹) ?_ ?_
      (integrable_inv_one_add_sq.const_mul C) ?_
    · filter_upwards [hbd'] with i hi
      exact (hi.2.2.1.mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [hbd'] with i hi
      refine Eventually.of_forall fun σ => ?_
      have e : -(Complex.I * (ξ i : ℂ) * (σ : ℂ)) = Complex.I * ((-(ξ i * σ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [norm_mul, e, norm_phase, mul_one]
      exact hi.2.2.2.1 σ
    · refine Eventually.of_forall fun σ => (hXY σ).mul ?_
      refine (Complex.continuous_exp.tendsto _).comp ?_
      exact ((((Complex.continuous_ofReal.tendsto _).comp hξ).const_mul Complex.I).mul_const _).neg
  -- the sums as integrals
  set φ : ι → ℝ → ℝ := fun i u => ‖hat (X i) (h i * ⌊(u + A i) / h i⌋ - A i)‖ with hφ
  have hsum : ∀ᶠ i in l, ∫ u, φ i u =
      h i * ∑' n : ℤ, ‖hat (X i) (h i * n - A i)‖ := by
    filter_upwards [hbd'] with i hi
    refine integral_step (φ := fun n : ℤ => ‖hat (X i) (h i * n - A i)‖)
      (fun n => norm_nonneg _) ?_ hi.1 (A i)
    exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hi.2.2.2.2 _)
      ((summable_shift hi.1 (A i)).mul_left C)
  have hdist : ∀ᶠ i in l, ∀ u, |h i * ⌊(u + A i) / h i⌋ - A i - u| ≤ h i := by
    filter_upwards [hbd'] with i hi u
    have p1 := Int.floor_le ((u + A i) / h i)
    have p2 := Int.lt_floor_add_one ((u + A i) / h i)
    rw [le_div_iff₀ hi.1] at p1
    rw [div_lt_iff₀ hi.1] at p2
    exact abs_le.2 ⟨by nlinarith, by nlinarith [hi.1]⟩
  refine Tendsto.congr' hsum ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => 3 * C * (1 + u ^ 2)⁻¹) ?_ ?_ (integrable_inv_one_add_sq.const_mul _) ?_
  · refine Eventually.of_forall fun i => ?_
    have : Measurable fun u : ℝ => ‖hat (X i) (h i * ⌊(u + A i) / h i⌋ - A i)‖ :=
      (measurable_of_countable fun n : ℤ => ‖hat (X i) (h i * n - A i)‖).comp
        (Int.measurable_floor.comp (by fun_prop))
    exact this.aestronglyMeasurable
  · filter_upwards [hbd', hdist] with i hi hd
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (hi.2.2.2.2 _).trans ?_
    have hd' := abs_le.1 ((hd u).trans hi.2.1)
    set ξ := h i * ⌊(u + A i) / h i⌋ - A i
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 1 + u ^ 2 ≤ 3 * (1 + ξ ^ 2) := by
      nlinarith [sq_nonneg (ξ + (ξ - u)), mul_nonneg (by linarith : 0 ≤ 1 + (ξ - u))
        (by linarith : 0 ≤ 1 - (ξ - u))]
    nlinarith
  · refine Eventually.of_forall fun u => (hhat u _ ?_).norm
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun i => dist_nonneg)
      (hdist.mono fun i hi => by rw [Real.dist_eq]; exact hi u) hh

/-- The limit is `𝒩_c(F)` with `c = -L / p²`. -/
lemma integral_limitWavelet (F : ℝ → ℂ) {p : ℝ} (hp : 0 < p) (c : ℝ) :
    ∫ u, ‖hat (limitWavelet F p (-(c * p ^ 2))) u‖ = chirpNorm c F := by
  have h1 : ∀ u, hat (limitWavelet F p (-(c * p ^ 2))) u =
      (p⁻¹ : ℝ) • hat (fun x => F x * chirp c x) (u / p) := by
    intro u
    have h2 := Measure.integral_comp_mul_left
      (fun x : ℝ => F x * chirp c x * Complex.exp (-(Complex.I * ((u / p : ℝ) : ℂ) * x))) p
    rw [abs_of_pos (inv_pos.2 hp)] at h2
    rw [hat, hat, Complex.real_smul, mul_left_comm, ← Complex.real_smul, ← h2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [limitWavelet, chirp]
    have e : -(Complex.I * ((u / p : ℝ) : ℂ) * ((p * x : ℝ) : ℂ)) = -(Complex.I * u * x) := by
      push_cast; field_simp
    rw [e, mul_comm (Complex.exp _) (F _)]
    congr 3
    push_cast; ring
  simp_rw [h1, norm_smul]
  rw [integral_const_mul, Measure.integral_comp_div
    (fun v => ‖hat (fun x => F x * chirp c x) v‖) p, smul_eq_mul, Real.norm_eq_abs,
    ← mul_assoc, ← abs_mul, inv_mul_cancel₀ hp.ne', abs_one, one_mul, chirpNorm]

end

end TaylorSeriesCentre
