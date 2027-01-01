import Conjectures.PartialCubeProfiles.Closure
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Smoothing

Convolution of a locally integrable density, with respect to an arbitrary locally finite measure, with
smooth kernels of shrinking support. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal Convolution

namespace PartialCubeProfiles

variable {d : ℕ}

/-- The bump functions behind the kernels. -/
noncomputable def kb (d n : ℕ) : ContDiffBump (0 : Eu d) :=
  ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
    apply one_div_lt_one_div_of_lt <;> linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

/-- The smoothing kernels. -/
noncomputable def ker (d n : ℕ) : Eu d → ℝ := (kb d n).normed volume

lemma ker_smooth (n : ℕ) : Smooth (ker d n) := (kb d n).contDiff_normed
lemma ker_nonneg (n : ℕ) (x : Eu d) : 0 ≤ ker d n x := (kb d n).nonneg_normed x
lemma ker_supp (n : ℕ) : HasCompactSupport (ker d n) := (kb d n).hasCompactSupport_normed
lemma ker_int (n : ℕ) : ∫ x, ker d n x = 1 := (kb d n).integral_normed
lemma ker_integrable (n : ℕ) : Integrable (ker d n) := (kb d n).integrable_normed
lemma ker_zero (n : ℕ) {x : Eu d} (h : 1 / ((n : ℝ) + 1) ≤ ‖x‖) : ker d n x = 0 := by
  have h1 : x ∉ Function.support (ker d n) := by
    rw [ker, (kb d n).support_normed_eq]; simpa [kb] using h
  simpa using h1

lemma ker_zero_one (n : ℕ) {x : Eu d} (h : 1 ≤ ‖x‖) : ker d n x = 0 :=
  ker_zero n (((div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).trans h)

/-- The smoothed density. -/
noncomputable def mol (n : ℕ) (μ : Measure (Eu d)) (f : Eu d → ℝ) (x : Eu d) : ℝ :=
  ∫ y, f y * ker d n (x - y) ∂μ

lemma mol_eq (n : ℕ) (μ : Measure (Eu d)) (f : Eu d → ℝ) :
    mol n μ f = f ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] ker d n := rfl

lemma mol_smooth (n : ℕ) {μ : Measure (Eu d)} {f : Eu d → ℝ} (h : LocallyIntegrable f μ) : Smooth (mol n μ f) := by
  rw [mol_eq]; exact (ker_supp n).contDiff_convolution_right _ h (ker_smooth n)

lemma locInt_of_balls {μ : Measure (Eu d)} {f : Eu d → ℝ} (h : ∀ R, IntegrableOn f (Metric.ball 0 R) μ) :
    LocallyIntegrable f μ := fun x =>
  ⟨Metric.ball 0 (‖x‖ + 1), Metric.isOpen_ball.mem_nhds (by simp), h _⟩

/-- Exchange of the order of integration. -/
lemma mol_fubini (n : ℕ) {μ : Measure (Eu d)} [SFinite μ] {f : Eu d → ℝ}
    (h : ∀ R, IntegrableOn f (Metric.ball 0 R) μ) {g : Eu d → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun z => ker d n z * ∫ y, g (z + y) * f y ∂μ) ∧
    ∫ x, g x * mol n μ f x = ∫ z, ker d n z * ∫ y, g (z + y) * f y ∂μ := by
  obtain ⟨M, hM0, hM⟩ := bdd_of_supp hg hc
  obtain ⟨N, hN0, hN⟩ := bdd_of_supp (ker_smooth (d := d) n).continuous (ker_supp n)
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball 0
  have hg0 : ∀ x, R ≤ ‖x‖ → g x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => absurd (by simpa using hR h') (not_lt.2 hx)
  have hfi : Integrable (indicator (Metric.ball 0 (R + 1)) f) μ :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 (h _)
  have hfe : ∀ y, ‖y‖ < R + 1 → indicator (Metric.ball 0 (R + 1)) f y = f y := fun y hy =>
    indicator_of_mem (by simpa using hy) _
  have hone : ∀ S, Integrable (indicator (Metric.ball (0 : Eu d) S) (1 : Eu d → ℝ)) :=
    fun S => (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
      (integrableOn_const (measure_ball_lt_top).ne)
  have hkc : Continuous (ker d n) := (ker_smooth n).continuous
  have i1 : Integrable (fun p : Eu d × Eu d => g p.1 * (f p.2 * ker d n (p.1 - p.2))) (volume.prod μ) := by
    have hm : Integrable (fun p : Eu d × Eu d => (M * N) * (indicator (Metric.ball 0 R) 1 p.1 *
        indicator (Metric.ball 0 (R + 1)) f p.2)) (volume.prod μ) := ((hone R).mul_prod hfi).const_mul _
    have e : ∀ p : Eu d × Eu d, g p.1 * (f p.2 * ker d n (p.1 - p.2)) =
        (g p.1 * ker d n (p.1 - p.2)) * (indicator (Metric.ball 0 R) 1 p.1 * indicator (Metric.ball 0 (R + 1)) f p.2) := by
      rintro ⟨x, y⟩
      by_cases hx : ‖x‖ < R
      · rw [indicator_of_mem (show x ∈ Metric.ball (0 : Eu d) R by simpa using hx), Pi.one_apply, one_mul]
        by_cases hy : ‖y‖ < R + 1
        · rw [hfe y hy]; ring
        · rw [ker_zero_one n (x := x - y) (by
            have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith [not_lt.1 hy])]; ring
      · rw [hg0 x (not_lt.1 hx)]; ring
    simp only [e]
    refine ((((hone R).mul_prod hfi)).bdd_mul (c := M * N) (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun p => ?_))
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hM _) (hN _) (abs_nonneg _) hM0
  have i2 : Integrable (fun p : Eu d × Eu d => ker d n p.1 * (g (p.1 + p.2) * f p.2)) (volume.prod μ) := by
    have e : ∀ p : Eu d × Eu d, ker d n p.1 * (g (p.1 + p.2) * f p.2) =
        (ker d n p.1 * g (p.1 + p.2)) * (indicator (Metric.ball 0 1) 1 p.1 * indicator (Metric.ball 0 (R + 1)) f p.2) := by
      rintro ⟨z, y⟩
      by_cases hx : ‖z‖ < 1
      · rw [indicator_of_mem (show z ∈ Metric.ball (0 : Eu d) 1 by simpa using hx), Pi.one_apply, one_mul]
        by_cases hy : ‖y‖ < R + 1
        · rw [hfe y hy]; ring
        · rw [hg0 (z + y) (by
            have := norm_sub_le (z + y) z; rw [add_sub_cancel_left] at this; linarith [not_lt.1 hy])]; ring
      · rw [ker_zero_one n (not_lt.1 hx)]; ring
    simp only [e]
    refine ((((hone 1).mul_prod hfi)).bdd_mul (c := N * M) (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun p => ?_))
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hN _) (hM _) (abs_nonneg _) hN0
  refine ⟨by simpa only [integral_const_mul] using i2.integral_prod_left, ?_⟩
  calc _ = ∫ x, ∫ y, g x * (f y * ker d n (x - y)) ∂μ := by simp only [mol, integral_const_mul]
    _ = ∫ y, (∫ x, g x * (f y * ker d n (x - y))) ∂μ := integral_integral_swap i1
    _ = ∫ y, (∫ z, ker d n z * (g (z + y) * f y)) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        beta_reduce
        rw [← integral_add_right_eq_self (fun x => g x * (f y * ker d n (x - y))) y]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        beta_reduce; rw [add_sub_cancel_right]; ring
    _ = ∫ z, ∫ y, ker d n z * (g (z + y) * f y) ∂μ := (integral_integral_swap i2).symm
    _ = _ := by simp only [integral_const_mul]

lemma mol_nonneg (n : ℕ) (μ : Measure (Eu d)) {f : Eu d → ℝ} (h : ∀ x, 0 ≤ f x) (x : Eu d) : 0 ≤ mol n μ f x :=
  integral_nonneg fun _ => mul_nonneg (h _) (ker_nonneg _ _)

/-- Averages of a bounded quantity against the kernel. -/
lemma ker_avg_le (n : ℕ) {I : Eu d → ℝ} (hi : Integrable fun z => ker d n z * I z) {c : ℝ}
    (h : ∀ z, ‖z‖ < 1 → I z ≤ c) : ∫ z, ker d n z * I z ≤ c := by
  calc _ ≤ ∫ z, ker d n z * c := integral_mono hi ((ker_integrable n).mul_const c) fun z => by
        beta_reduce
        by_cases hz : ‖z‖ < 1
        · exact mul_le_mul_of_nonneg_left (h z hz) (ker_nonneg _ _)
        · rw [ker_zero_one n (not_lt.1 hz), zero_mul, zero_mul]
    _ = c := by rw [integral_mul_const, ker_int, one_mul]

lemma chiL_cont (L : ℝ) : Continuous (chiL (d := d) L) := (chiL_smooth L).continuous

/-- Smoothing preserves quadratic growth. -/
lemma Grow.mol {μ : Measure (Eu d)} [SFinite μ] {f : Eu d → ℝ} {A : ℝ} (h : Grow μ f A) (n : ℕ) :
    Grow volume (mol n μ f) (9 * A) := by
  have hA := h.A_nonneg
  have hs := mol_smooth n (locInt_of_balls h.int)
  refine ⟨mol_nonneg n μ h.nonneg, fun R => ?_, fun R hR => ?_⟩
  · exact hs.continuous.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 R) |>.mono_set
      Metric.ball_subset_closedBall
  · have hR0 : 0 < R := by linarith
    obtain ⟨hi, hF⟩ := mol_fubini n h.int (chiL_cont (d := d) R) (chiL_supp hR0)
    have i1 : Integrable fun x => chiL R x * PartialCubeProfiles.mol n μ f x :=
      int_cs (chiL_cont R) (chiL_supp hR0) hs.continuous
    have h1 : ∫ x in Metric.ball 0 R, PartialCubeProfiles.mol n μ f x ≤ ∫ x, chiL R x * PartialCubeProfiles.mol n μ f x := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_mono_of_nonneg (ae_of_all _ fun x => indicator_nonneg (fun _ _ => mol_nonneg n μ h.nonneg _) _) i1
        (ae_of_all _ fun x => ?_)
      beta_reduce
      by_cases hx : x ∈ Metric.ball (0 : Eu d) R
      · rw [indicator_of_mem hx, chiL_one hR0 (by simpa using (Metric.mem_ball.1 hx).le), one_mul]
      · rw [indicator_of_notMem hx]; exact mul_nonneg (chi_nonneg _) (mol_nonneg n μ h.nonneg _)
    refine h1.trans (hF ▸ (ker_avg_le n hi fun z hz => ?_))
    have h2 : ∫ y, chiL R (z + y) * f y ∂μ ≤ ∫ y in Metric.ball 0 (3 * R), f y ∂μ := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (chi_nonneg _) (h.nonneg _))
        ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 (h.int _)) (ae_of_all _ fun y => ?_)
      beta_reduce
      by_cases hy : y ∈ Metric.ball (0 : Eu d) (3 * R)
      · rw [indicator_of_mem hy]; exact mul_le_of_le_one_left (h.nonneg _) (chi_le_one _)
      · rw [indicator_of_notMem hy, chiL_zero hR0, zero_mul]
        have h3 : 3 * R ≤ ‖y‖ := by simpa using hy
        have := norm_sub_le (z + y) z
        rw [add_sub_cancel_left] at this; linarith
    refine h2.trans ((h.le _ (by linarith)).trans (le_of_eq (by ring)))

/-- Jensen's inequality for the kernel. -/
lemma mol_sq (n : ℕ) {u : Eu d → ℝ} (h1 : LocallyIntegrable u) (h2 : LocallyIntegrable fun x => u x ^ 2)
    (x : Eu d) : mol n volume u x ^ 2 ≤ mol n volume (fun x => u x ^ 2) x := by
  have hk : Continuous fun y => ker d n (x - y) := (ker_smooth n).continuous.comp (by fun_prop)
  have hks : HasCompactSupport fun y => ker d n (x - y) :=
    (ker_supp n).comp_homeomorph (Homeomorph.subLeft x)
  have i1 : Integrable fun y => u y * ker d n (x - y) := h1.integrable_smul_right_of_hasCompactSupport hk hks
  have i2 : Integrable fun y => u y ^ 2 * ker d n (x - y) := h2.integrable_smul_right_of_hasCompactSupport hk hks
  have i3 : Integrable fun y => ker d n (x - y) := hk.integrable_of_hasCompactSupport hks
  have e3 : ∫ y, ker d n (x - y) = 1 := by rw [integral_sub_left_eq_self (ker d n) volume x, ker_int]
  set c := mol n volume u x with hc
  have h0 : 0 ≤ ∫ y, (u y - c) ^ 2 * ker d n (x - y) :=
    integral_nonneg fun y => mul_nonneg (by positivity) (ker_nonneg _ _)
  have e : ∀ y, (u y - c) ^ 2 * ker d n (x - y) =
      u y ^ 2 * ker d n (x - y) - 2 * c * (u y * ker d n (x - y)) + c ^ 2 * ker d n (x - y) := fun y => by ring
  simp only [e] at h0
  have i4 : Integrable fun y => u y ^ 2 * ker d n (x - y) - 2 * c * (u y * ker d n (x - y)) := i2.sub (i1.const_mul _)
  rw [integral_add i4 (i3.const_mul _), integral_sub i2 (i1.const_mul _),
    integral_const_mul, integral_const_mul, e3] at h0
  change 0 ≤ mol n volume (fun x => u x ^ 2) x - 2 * c * mol n volume u x + _ at h0
  rw [← hc] at h0; linarith

lemma mol_int (n : ℕ) {u : Eu d → ℝ} (h : Integrable u) :
    Integrable (mol n volume u) ∧ ∫ x, mol n volume u x = ∫ x, u x := by
  rw [mol_eq]
  refine ⟨h.integrable_convolution _ (ker_integrable n), ?_⟩
  rw [integral_convolution _ h (ker_integrable n), ker_int]; simp

lemma kb_lim : Tendsto (fun n => (kb d n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Smoothing converges almost everywhere. -/
lemma mol_ae {u : Eu d → ℝ} (h : LocallyIntegrable u) :
    ∀ᵐ x, Tendsto (fun n => mol n volume u x) atTop (𝓝 (u x)) := by
  have := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume) (φ := kb d) (l := atTop) (K := 2)
    kb_lim (Eventually.of_forall fun n => le_of_eq (by simp only [kb]; field_simp)) h
  filter_upwards [this] with x hx
  refine hx.congr fun n => ?_
  rw [mol, convolution_def, ← integral_sub_left_eq_self (fun y => u y * ker d n (x - y)) volume x]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel]; exact mul_comm _ _

/-- The derivative of a mollified function falls on the kernel. -/
lemma mol_pd_ker (n : ℕ) {u : Eu d → ℝ} (h : LocallyIntegrable u) (i : Fin d) (x : Eu d) :
    pd i (mol n volume u) x = -∫ y, u y * pd i (fun y => ker d n (x - y)) y := by
  have hd := (ker_supp n).hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) h
    ((ker_smooth (d := d) n).of_le (by simp)) x
  have e : ∀ y, pd i (fun y => ker d n (x - y)) y = -pd i (ker d n) (x - y) := fun y => by
    have h1 : HasFDerivAt (fun y : Eu d => x - y) (-ContinuousLinearMap.id ℝ (Eu d)) y := (hasFDerivAt_id y).const_sub x
    have := (((ker_smooth n).diff (x - y)).hasFDerivAt.comp y h1).fderiv
    simp only [pd]; rw [show (fun y => ker d n (x - y)) = ker d n ∘ fun y => x - y from rfl, this]; simp
  simp only [e, mul_neg, integral_neg, neg_neg]
  have h3 : Continuous (fderiv ℝ (ker d n)) := (ker_smooth n).continuous_fderiv (by simp)
  have h4 := ((ker_supp (d := d) n).fderiv (𝕜 := ℝ)).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR (Eu d)) h h3 x
  rw [pd, mol_eq, hd.fderiv]
  exact ContinuousLinearMap.integral_apply h4 _

lemma ker_sub_smooth (n : ℕ) (x : Eu d) : Smooth fun y => ker d n (x - y) :=
  (ker_smooth n).comp (contDiff_const.sub contDiff_id)

lemma ker_sub_supp (n : ℕ) (x : Eu d) : HasCompactSupport fun y => ker d n (x - y) :=
  (ker_supp n).comp_homeomorph (Homeomorph.subLeft x)

/-- The gradient of the smoothed function is the smoothed weak gradient. -/
lemma mol_pd (n : ℕ) {u : Eu d → ℝ} {G : Eu d → Eu d} (h : LocallyIntegrable u) (hG : WG u G) (i : Fin d) (x : Eu d) :
    pd i (mol n volume u) x = mol n volume (fun y => G y i) x := by
  rw [mol_pd_ker n h, hG i _ (ker_sub_smooth n x) (ker_sub_supp n x), neg_neg]; rfl

end PartialCubeProfiles
