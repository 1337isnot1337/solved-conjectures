import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A Fourier bound for finite exponential sums, and a partition of unity
-/

namespace SphericalCapDiscrepancy

open Real MeasureTheory FourierTransform

/-- If `f` is `C²`, supported on an interval of length two, and `f, f''` are bounded by
`A`, then `∑ f(x_k) c_k` is at most `4 π A` times the supremum of the exponential sum. -/
lemma norm_sum_le_of_fourier {ι : Type*} (s : Finset ι) (x : ι → ℝ) (c : ι → ℂ)
    {f f1 f2 : ℝ → ℂ} (h1 : ∀ y, HasDerivAt f (f1 y) y) (h2 : ∀ y, HasDerivAt f1 (f2 y) y)
    (hc2 : Continuous f2) {m A G : ℝ} (hsupp : ∀ y, 1 ≤ |y - m| → f y = 0)
    (hA : ∀ y, ‖f y‖ ≤ A) (hA2 : ∀ y, ‖f2 y‖ ≤ A)
    (hG : ∀ ξ : ℝ, ‖∑ k ∈ s, c k * Complex.exp (((2 * π * ξ * x k : ℝ) : ℂ) * Complex.I)‖ ≤ G) :
    ‖∑ k ∈ s, f (x k) * c k‖ ≤ 4 * π * A * G := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have d1 : deriv f = f1 := funext fun y => (h1 y).deriv
  have d2 : deriv f1 = f2 := funext fun y => (h2 y).deriv
  have df : Differentiable ℝ f := fun y => (h1 y).differentiableAt
  have df1 : Differentiable ℝ f1 := fun y => (h2 y).differentiableAt
  set K := Set.Icc (m - 1) (m + 1) with hK
  have hKc : IsCompact K := isCompact_Icc
  have out : ∀ y, y ∉ K → 1 ≤ |y - m| := by
    intro y hy
    rw [le_abs]
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hy ⟨by linarith [h.2], by linarith [h.1]⟩
  have hsf : HasCompactSupport f :=
    HasCompactSupport.intro hKc fun y hy => hsupp y (out y hy)
  have hsf1 : HasCompactSupport f1 := d1 ▸ hsf.deriv
  have hsf2 : HasCompactSupport f2 := d2 ▸ hsf1.deriv
  have i0 : Integrable f := df.continuous.integrable_of_hasCompactSupport hsf
  have i1 : Integrable f1 := df1.continuous.integrable_of_hasCompactSupport hsf1
  have i2 : Integrable f2 := hc2.integrable_of_hasCompactSupport hsf2
  -- `L¹` norms
  have vol : ∀ g : ℝ → ℂ, (∀ y, y ∉ K → g y = 0) → (∀ y, ‖g y‖ ≤ A) → ∫ y, ‖g y‖ ≤ 2 * A := by
    intro g g0 gA
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      fun y hy => by rw [g0 y hy, norm_zero]]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := K) (C := A)
      (f := fun y => ‖g y‖) hKc.measure_lt_top fun y _ => by
        rw [norm_norm]; exact gA y
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _), hK,
      Real.volume_real_Icc_of_le (by linarith)] at this
    linarith
  have z0 : ∀ y, y ∉ K → f y = 0 := fun y hy => hsupp y (out y hy)
  have z2 : ∀ y, y ∉ K → f2 y = 0 := by
    intro y hy
    have h0 : f =ᶠ[nhds y] 0 := by
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hy] with z hz using z0 z hz
    have h3 : f1 =ᶠ[nhds y] 0 := by
      refine d1 ▸ h0.deriv.trans (Filter.Eventually.of_forall fun z => ?_)
      simp
    rw [← d2, h3.deriv_eq]
    simp
  have n0 := vol f z0 hA
  have n2 := vol f2 z2 hA2
  -- decay of the transform
  have b0 : ∀ ξ : ℝ, ‖𝓕 f ξ‖ ≤ 2 * A := fun ξ => by
    refine le_trans ?_ n0
    rw [Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp [Circle.norm_smul]
  have b2 : ∀ ξ : ℝ, ‖𝓕 f2 ξ‖ ≤ 2 * A := fun ξ => by
    refine le_trans ?_ n2
    rw [Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp [Circle.norm_smul]
  have e2 : ∀ ξ : ℝ, 𝓕 f2 ξ = (2 * π * Complex.I * ξ) ^ 2 • 𝓕 f ξ := by
    intro ξ
    have a := congrFun (Real.fourier_deriv i0 df (d1 ▸ i1)) ξ
    have b := congrFun (Real.fourier_deriv i1 df1 (d2 ▸ i2)) ξ
    rw [d1] at a
    rw [d2] at b
    rw [b, a, smul_smul, sq]
  have dec : ∀ ξ : ℝ, ‖𝓕 f ξ‖ ≤ 4 * A * (1 + ξ ^ 2)⁻¹ := by
    intro ξ
    have a := b2 ξ
    rw [e2, norm_smul, norm_pow] at a
    have e : ‖2 * (π : ℂ) * Complex.I * (ξ : ℂ)‖ ^ 2 = 4 * π ^ 2 * ξ ^ 2 := by
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, mul_one, Complex.norm_ofNat,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [e] at a
    have hπ : (1 : ℝ) ≤ 4 * π ^ 2 := by nlinarith [two_le_pi]
    have h4 : ξ ^ 2 * ‖𝓕 f ξ‖ ≤ 4 * π ^ 2 * ξ ^ 2 * ‖𝓕 f ξ‖ := by
      have := mul_le_mul_of_nonneg_right hπ (mul_nonneg (sq_nonneg ξ) (norm_nonneg (𝓕 f ξ)))
      linarith
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have := b0 ξ
    nlinarith
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) i0
  have iF : Integrable (𝓕 f) :=
    (integrable_inv_one_add_sq.const_mul (4 * A)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall dec)
  have inv : ∀ y, f y = ∫ ξ, Complex.exp (((2 * π * ξ * y : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ := by
    intro y
    have := congrFun (df.continuous.fourierInv_fourier_eq i0 iF) y
    conv_lhs => rw [← this]
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring_nf
  have iE : ∀ k ∈ s, Integrable fun ξ : ℝ =>
      Complex.exp (((2 * π * ξ * x k : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ * c k := by
    intro k _
    refine Integrable.mul_const (iF.bdd_mul (c := 1) ?_ ?_) _
    · exact (by fun_prop : Continuous _).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => (Complex.norm_exp_ofReal_mul_I _).le
  have key : ∑ k ∈ s, f (x k) * c k
      = ∫ ξ, 𝓕 f ξ * ∑ k ∈ s, c k * Complex.exp (((2 * π * ξ * x k : ℝ) : ℂ) * Complex.I) := by
    calc ∑ k ∈ s, f (x k) * c k
        = ∑ k ∈ s, ∫ ξ, Complex.exp (((2 * π * ξ * x k : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ * c k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_mul_const, ← inv]
      _ = _ := by
          rw [← integral_finsetSum s iE]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  rw [key]
  have bound : ∀ ξ : ℝ, ‖𝓕 f ξ * ∑ k ∈ s, c k *
      Complex.exp (((2 * π * ξ * x k : ℝ) : ℂ) * Complex.I)‖ ≤ 4 * A * G * (1 + ξ ^ 2)⁻¹ := by
    intro ξ
    rw [norm_mul]
    refine le_trans (mul_le_mul (dec ξ) (hG ξ) (norm_nonneg _) (by positivity)) (le_of_eq ?_)
    ring
  refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul (4 * A * G))
    (Filter.Eventually.of_forall bound)).trans_eq ?_
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  ring

/-! ## The partition of unity -/

/-- A smooth bump supported in `[-1, 1]` whose integer translates sum to one. -/
noncomputable def chi (x : ℝ) : ℝ := smoothTransition (x + 1) - smoothTransition x

lemma contDiff_chi : ContDiff ℝ 2 chi := by
  unfold chi
  exact (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    smoothTransition.contDiff

lemma chi_eq_zero {x : ℝ} (h : 1 ≤ |x|) : chi x = 0 := by
  unfold chi
  rcases le_abs.1 h with h | h
  · rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le h, sub_self]
  · rw [smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_self]

lemma abs_chi_le (x : ℝ) : |chi x| ≤ 1 := by
  unfold chi
  rw [abs_le]
  constructor <;> linarith [smoothTransition.nonneg x, smoothTransition.nonneg (x + 1),
    smoothTransition.le_one x, smoothTransition.le_one (x + 1)]

lemma sum_chi (N : ℕ) {x : ℝ} (h : |x| ≤ N) :
    ∑ m ∈ Finset.range (2 * N + 1), chi (x - ((m : ℝ) - N)) = 1 := by
  have e : ∀ m : ℕ, chi (x - ((m : ℝ) - N))
      = (fun i : ℕ => -smoothTransition (x + N + 1 - i)) (m + 1)
        - (fun i : ℕ => -smoothTransition (x + N + 1 - i)) m := by
    intro m
    unfold chi
    simp only
    push_cast
    rw [show x - ((m : ℝ) - N) + 1 = x + N + 1 - m by ring,
      show x - ((m : ℝ) - N) = x + N + 1 - (m + 1) by ring]
    ring
  rw [Finset.sum_congr rfl fun m _ => e m]
  rw [Finset.sum_range_sub (fun i : ℕ => -smoothTransition (x + N + 1 - i))]
  have h1 := abs_le.1 h
  push_cast
  rw [smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.one_of_one_le (by linarith)]
  ring

lemma exists_chi_bounds : ∃ K : ℝ, 0 ≤ K ∧ (∀ x, |deriv chi x| ≤ K) ∧
    ∀ x, |deriv (deriv chi) x| ≤ K := by
  have h2 : ContDiff ℝ (1 + 1) chi := by
    rw [one_add_one_eq_two]; exact contDiff_chi
  have h3 := (contDiff_succ_iff_deriv.1 h2).2.2
  have c1 : Continuous (deriv chi) := h3.continuous
  have c2 : Continuous (deriv (deriv chi)) := h3.continuous_deriv le_rfl
  have s : HasCompactSupport chi :=
    HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun x hx => by
      refine chi_eq_zero ?_
      rw [le_abs]
      by_contra h
      rw [not_or, not_le, not_le] at h
      exact hx ⟨by linarith [h.2], by linarith [h.1]⟩
  obtain ⟨a, ha⟩ := s.deriv.exists_bound_of_continuous c1
  obtain ⟨b, hb⟩ := s.deriv.deriv.exists_bound_of_continuous c2
  refine ⟨max a b, le_trans ((norm_nonneg _).trans (ha 0)) (le_max_left _ _),
    fun x => ?_, fun x => ?_⟩
  · exact (ha x).trans (le_max_left _ _)
  · exact (hb x).trans (le_max_right _ _)

end SphericalCapDiscrepancy
