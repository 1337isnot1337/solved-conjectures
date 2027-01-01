import Conjectures.BerndtssonZeros.Param
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Integrals over `ℂⁿ` in real coordinates

Fubini's theorem for `z = x + iy`, second derivatives of products `f(x) g(y)`, and integration by
parts for the Laplacian.
-/

open MeasureTheory Set Filter Topology Metric

namespace BerndtssonZeros

variable {n : ℕ}

lemma volume_preserving_cpx : MeasurePreserving
    (fun p : (Fin n → ℝ) × (Fin n → ℝ) => cpx p.1 p.2) volume volume := by
  have h1 := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm
  have h2 := volume_preserving_pi
    (fun _ : Fin n => Complex.volume_preserving_equiv_real_prod.symm)
  exact h2.comp h1

lemma cpx_eq (x y : Fin n → ℝ) : cpx x y = cm 1 x + cm Complex.I y := by
  ext i; apply Complex.ext <;> simp [cpx]

lemma continuous_cpx : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => cpx p.1 p.2 := by
  simp_rw [cpx_eq]; fun_prop

lemma measurableEmbedding_cpx : MeasurableEmbedding
    (fun p : (Fin n → ℝ) × (Fin n → ℝ) => cpx p.1 p.2) := by
  refine continuous_cpx.measurableEmbedding fun p q h => ?_
  have h1 := congrArg reV h; have h2 := congrArg imV h
  exact Prod.ext h1 h2

/-- Fubini's theorem for `z = x + iy`. -/
lemma integral_cpx {f : (Fin n → ℂ) → ℝ} (hf : Integrable f) :
    ∫ z, f z = ∫ y, ∫ x, f (cpx x y) := by
  rw [← volume_preserving_cpx.integral_comp measurableEmbedding_cpx]
  rw [Measure.volume_eq_prod, integral_prod_symm]
  exact (volume_preserving_cpx.integrable_comp_emb measurableEmbedding_cpx).2 hf

section second

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second derivative along a line. -/
lemma second_line {f : E → ℝ} (hf : ContDiff ℝ 2 f) (z w : E) :
    deriv (deriv fun t : ℝ => f (z + t • w)) 0 = fderiv ℝ (fderiv ℝ f) z w w := by
  have h0 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t • w) w t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const w).const_add z
  have h1 : deriv (fun t : ℝ => f (z + t • w)) = fun t => fderiv ℝ f (z + t • w) w := by
    ext1 t
    exact (((hf.differentiable two_ne_zero _).hasFDerivAt).comp_hasDerivAt t (h0 t)).deriv
  have h2 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h3 := ((h2.differentiable one_ne_zero (z + (0:ℝ) • w)).hasFDerivAt).comp_hasDerivAt 0 (h0 0)
  have h4 := (h3.clm_apply (hasDerivAt_const (0:ℝ) w)).deriv
  rw [h1]
  refine h4.trans ?_
  simp

lemma second_scale {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (z w : E) :
    fderiv ℝ (fderiv ℝ fun z => f (c • z)) z w w =
      c ^ 2 * fderiv ℝ (fderiv ℝ f) (c • z) w w := by
  have h : ContDiff ℝ 2 fun z => f (c • z) := hf.comp (contDiff_const_smul c)
  rw [← second_line h]
  have : (fun t : ℝ => f (c • (z + t • w))) = fun t : ℝ => f (c • z + t • (c • w)) := by
    ext t; rw [smul_add, smul_comm]
  rw [this, second_line hf]; simp; ring

end second

/-- The Laplacian on `ℝⁿ`. -/
noncomputable def lapR (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single i 1)

lemma continuous_lapR {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (lapR f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 := h1.continuous_fderiv one_ne_zero
  unfold lapR; fun_prop

lemma lapR_zero {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hx : x ∉ tsupport f) : lapR f x = 0 := by
  have : x ∉ tsupport (fderiv ℝ (fderiv ℝ f)) := fun h =>
    hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
  simp [lapR, image_eq_zero_of_notMem_tsupport this]

lemma lapR_scale {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : Fin n → ℝ) :
    lapR (fun x => f (c • x)) x = c ^ 2 * lapR f (c • x) := by
  simp only [lapR, second_scale hf, Finset.mul_sum]

lemma contDiff_reV {m : ℕ∞} : ContDiff ℝ m (reV : (Fin n → ℂ) → Fin n → ℝ) :=
  contDiff_pi.2 fun i => Complex.reCLM.contDiff.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).contDiff

lemma contDiff_imV {m : ℕ∞} : ContDiff ℝ m (imV : (Fin n → ℂ) → Fin n → ℝ) :=
  contDiff_pi.2 fun i => Complex.imCLM.contDiff.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).contDiff

/-- The Laplacian of a product `f(x) g(y)`. -/
lemma lap_prod {f g : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x y : Fin n → ℝ) : lap (fun z => f (reV z) * g (imV z)) (cpx x y) =
      lapR f x * g y + f x * lapR g y := by
  have h : ContDiff ℝ 2 fun z : Fin n → ℂ => f (reV z) * g (imV z) :=
    (hf.comp (contDiff_reV (m := 2))).mul (hg.comp (contDiff_imV (m := 2)))
  have e1 : ∀ (i : Fin n) (t : ℝ), reV (cpx x y + t • (Pi.single i 1 : Fin n → ℂ)) =
      x + t • Pi.single i 1 := fun i t => by
    ext j; by_cases hj : j = i <;> simp [reV, cpx, hj]
  have e2 : ∀ (i : Fin n) (t : ℝ), imV (cpx x y + t • (Pi.single i 1 : Fin n → ℂ)) = y :=
    fun i t => by ext j; by_cases hj : j = i <;> simp [imV, cpx, hj]
  have e3 : ∀ (i : Fin n) (t : ℝ), reV (cpx x y + t • (Complex.I • (Pi.single i 1 : Fin n → ℂ))) =
      x := fun i t => by ext j; by_cases hj : j = i <;> simp [reV, cpx, hj]
  have e4 : ∀ (i : Fin n) (t : ℝ), imV (cpx x y + t • (Complex.I • (Pi.single i 1 : Fin n → ℂ))) =
      y + t • Pi.single i 1 := fun i t => by
    ext j; by_cases hj : j = i <;> simp [imV, cpx, hj]
  rw [lap, lapR, lapR, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [levi, ← second_line h, ← second_line h, ← second_line hf, ← second_line hg]
  simp only [e1, e2, e3, e4, deriv_mul_const_field', deriv_const_mul_field']

lemma continuous_lap {f : (Fin n → ℂ) → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (lap f) :=
  continuous_finsetSum _ fun _ _ => continuous_levi hf _

lemma lap_zero {f : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ} (hz : z ∉ tsupport f) : lap f z = 0 :=
  Finset.sum_eq_zero fun _ _ => levi_eq_zero hz _

/-- Integration by parts for second derivatives. -/
lemma parts_second {u φ : (Fin n → ℂ) → ℝ} (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (w : Fin n → ℂ) :
    ∫ z, u z * fderiv ℝ (fderiv ℝ φ) z w w = ∫ z, φ z * fderiv ℝ (fderiv ℝ u) z w w := by
  have h1 := contDiff_fderiv_apply hu w
  have h2 := contDiff_fderiv_apply hφ w
  have c1 := hu.continuous; have c2 := hφ.continuous
  have c3 := h1.continuous; have c4 := h2.continuous
  have c5 := continuous_fd2 hu; have c6 := continuous_fd2 hφ
  have s1 : HasCompactSupport fun z => fderiv ℝ φ z w := hc.fderiv_apply ℝ w
  have s2 : HasCompactSupport fun z => fderiv ℝ (fderiv ℝ φ) z w w := by
    have := s1.fderiv_apply ℝ w
    simpa only [fderiv_fderiv_apply hφ] using this
  have a := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := u)
    (g := fun z => fderiv ℝ φ z w) (v := w)
    ((by fun_prop : Continuous _).integrable_of_hasCompactSupport s1.mul_left)
    (by simp only [fderiv_fderiv_apply hφ]
        exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport s2.mul_left)
    ((by fun_prop : Continuous _).integrable_of_hasCompactSupport s1.mul_left)
    (fun x _ => hu.differentiable two_ne_zero x) (fun x _ => h2.differentiable one_ne_zero x)
  have b := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun z => fderiv ℝ u z w) (g := φ) (v := w)
    (by simp only [fderiv_fderiv_apply hu]
        exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport hc.mul_left)
    ((by fun_prop : Continuous _).integrable_of_hasCompactSupport s1.mul_left)
    ((by fun_prop : Continuous _).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => h1.differentiable one_ne_zero x) (fun x _ => hφ.differentiable two_ne_zero x)
  simp only [fderiv_fderiv_apply hφ] at a
  simp only [fderiv_fderiv_apply hu] at b
  rw [a, b, neg_neg]; congr 1; ext z; ring

lemma integrable_fd2 {u φ : (Fin n → ℂ) → ℝ} (hu : Continuous u) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (w : Fin n → ℂ) :
    Integrable fun z => u z * fderiv ℝ (fderiv ℝ φ) z w w := by
  have c6 := continuous_fd2 hφ
  refine (by fun_prop : Continuous _).integrable_of_hasCompactSupport (HasCompactSupport.mul_left ?_)
  have := (hc.fderiv_apply ℝ w).fderiv_apply ℝ w
  simpa only [fderiv_fderiv_apply hφ] using this

/-- Comparison of two test functions. -/
lemma lap_mono {u φ Φ : (Fin n → ℂ) → ℝ} (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (hΦ : ContDiff ℝ 2 Φ) (hC : HasCompactSupport Φ)
    (hle : ∀ z, φ z ≤ Φ z) (h0 : ∀ z, φ z ≠ 0 ∨ Φ z ≠ 0 → ∀ w, 0 ≤ levi u z w) :
    ∫ z, u z * lap φ z ≤ ∫ z, u z * lap Φ z := by
  have key : ∀ ψ : (Fin n → ℂ) → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      ∫ z, u z * lap ψ z = ∑ i, ∫ z, ψ z * levi u z (Pi.single i 1) := by
    intro ψ hψ hs
    have c5 := continuous_fd2 hu; have c := hψ.continuous
    simp_rw [lap, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [levi, mul_add]
      rw [integral_add (integrable_fd2 hu.continuous hψ hs _)
        (integrable_fd2 hu.continuous hψ hs _), parts_second hu hψ hs, parts_second hu hψ hs,
        ← integral_add]
      · exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport hs.mul_right
      · exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport hs.mul_right
    · intro i _
      simp_rw [levi, mul_add]
      exact (integrable_fd2 hu.continuous hψ hs _).add (integrable_fd2 hu.continuous hψ hs _)
  rw [key φ hφ hc, key Φ hΦ hC]
  have cl : ∀ i : Fin n, Continuous fun z => levi u z (Pi.single i 1) := fun i =>
    continuous_levi hu _
  refine Finset.sum_le_sum fun i _ => integral_mono
    ((hφ.continuous.mul (cl i)).integrable_of_hasCompactSupport hc.mul_right)
    ((hΦ.continuous.mul (cl i)).integrable_of_hasCompactSupport hC.mul_right) fun z => ?_
  dsimp only
  by_cases h : φ z ≠ 0 ∨ Φ z ≠ 0
  · exact mul_le_mul_of_nonneg_right (hle z) (h0 z h _)
  · push Not at h
    simp [h.1, h.2]

/-- The integral of the Laplacian of a test function vanishes. -/
lemma integral_lapR {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∫ x, lapR f x = 0 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ∀ w, ContDiff ℝ 1 fun x => fderiv ℝ f x w := fun w => h1.clm_apply contDiff_const
  have e : ∀ x w, fderiv ℝ (fun x => fderiv ℝ f x w) x w = fderiv ℝ (fderiv ℝ f) x w w := by
    intro x w
    have := ((h1.differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hasFDerivAt_const w x)).fderiv
    rw [this]; simp
  have c := h1.continuous_fderiv one_ne_zero
  have s2 : ∀ w, HasCompactSupport fun z => fderiv ℝ (fderiv ℝ f) z w w := fun w => by
    have := (hc.fderiv_apply ℝ w).fderiv_apply ℝ w
    simpa only [e] using this
  unfold lapR
  rw [integral_finsetSum _ fun i _ =>
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport (s2 _)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have a := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Fin n → ℝ => (1:ℝ))
    (g := fun x => fderiv ℝ f x (Pi.single i 1)) (v := Pi.single i 1) (by simp)
    (by simp only [e, one_mul]
        exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport (s2 _))
    (by simp only [one_mul]
        exact (h2 _).continuous.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _))
    (fun x _ => differentiableAt_const _) (fun x _ => (h2 _).differentiable one_ne_zero x)
  simpa [e] using a

end BerndtssonZeros
