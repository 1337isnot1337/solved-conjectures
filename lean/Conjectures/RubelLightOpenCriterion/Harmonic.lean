import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# A representation of functions by the Newtonian kernel

For a function `w` of class `C²` with compact support on a Euclidean space of dimension `d ≥ 3`, the
integral of `‖x - y‖ ^ (2 - d) * Δ w y` is a nonzero constant multiple of `w x`, provided that the
Laplacian of `w` vanishes near `x`. The proof replaces the kernel by the smooth functions
`(‖x - y‖ ^ 2 + ε ^ 2) ^ ((2 - d) / 2)`.
-/

open Filter Topology MeasureTheory InnerProductSpace Laplacian Module
open scoped ContDiff

namespace RubelLightOpenCriterion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The regularised kernel. -/
noncomputable def kernel (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℝ) (x y : E) : ℝ :=
  (‖y - x‖ ^ 2 + a) ^ (-((finrank ℝ E : ℝ) - 2) / 2)

omit [FiniteDimensional ℝ E] in
lemma hasFDerivAt_base (a : ℝ) (x y : E) :
    HasFDerivAt (fun y ↦ ‖y - x‖ ^ 2 + a) (2 • innerSL ℝ (y - x)) y := by
  have h1 : HasFDerivAt (fun y : E ↦ y - x) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const x
  simpa using h1.norm_sq.add_const a

omit [FiniteDimensional ℝ E] in
lemma hasFDerivAt_base_rpow {a : ℝ} (ha : 0 < a) (x y : E) (r : ℝ) :
    HasFDerivAt (fun y ↦ (‖y - x‖ ^ 2 + a) ^ r)
      ((r * (‖y - x‖ ^ 2 + a) ^ (r - 1)) • (2 • innerSL ℝ (y - x))) y :=
  (hasFDerivAt_base a x y).rpow_const (Or.inl (by positivity))

/-- The first derivative of the kernel in the direction `b`. -/
noncomputable def kernel₁ (a : ℝ) (x b y : E) : ℝ :=
  -((finrank ℝ E : ℝ) - 2) * (inner ℝ (y - x) b * (‖y - x‖ ^ 2 + a) ^ (-(finrank ℝ E : ℝ) / 2))

/-- The second derivative of the kernel in the direction `b`. -/
noncomputable def kernel₂ (a : ℝ) (x b y : E) : ℝ :=
  -((finrank ℝ E : ℝ) - 2) * (‖b‖ ^ 2 * (‖y - x‖ ^ 2 + a) ^ (-(finrank ℝ E : ℝ) / 2) +
    inner ℝ (y - x) b * (-(finrank ℝ E : ℝ) / 2 *
      (‖y - x‖ ^ 2 + a) ^ (-(finrank ℝ E : ℝ) / 2 - 1) * (2 * inner ℝ (y - x) b)))

omit [FiniteDimensional ℝ E] in
lemma fderiv_kernel {a : ℝ} (ha : 0 < a) (x b y : E) :
    DifferentiableAt ℝ (kernel E a x) y ∧ fderiv ℝ (kernel E a x) y b = kernel₁ a x b y := by
  have h := hasFDerivAt_base_rpow ha x y (-((finrank ℝ E : ℝ) - 2) / 2)
  refine ⟨h.differentiableAt, ?_⟩
  have h1 : fderiv ℝ (kernel E a x) y = _ := h.fderiv
  rw [h1, show -((finrank ℝ E : ℝ) - 2) / 2 - 1 = -(finrank ℝ E : ℝ) / 2 by ring]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, kernel₁]
  ring

omit [FiniteDimensional ℝ E] in
lemma fderiv_kernel₁ {a : ℝ} (ha : 0 < a) (x b y : E) :
    DifferentiableAt ℝ (kernel₁ a x b) y ∧ fderiv ℝ (kernel₁ a x b) y b = kernel₂ a x b y := by
  have h := hasFDerivAt_base_rpow ha x y (-(finrank ℝ E : ℝ) / 2)
  have h0 : HasFDerivAt (fun y : E ↦ inner ℝ (y - x) b) (innerSL ℝ b) y := by
    have h1 : HasFDerivAt (fun y : E ↦ y - x) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const x
    have h2 := (innerSL ℝ b).hasFDerivAt.comp y h1
    simpa [Function.comp_def, real_inner_comm] using h2
  have h2 := (h0.mul h).const_mul (-((finrank ℝ E : ℝ) - 2))
  refine ⟨h2.differentiableAt, ?_⟩
  have h1 : fderiv ℝ (kernel₁ a x b) y = _ := h2.fderiv
  rw [h1]
  simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    kernel₂, real_inner_self_eq_norm_sq]
  ring

omit [FiniteDimensional ℝ E] in
lemma continuous_base_rpow {a : ℝ} (ha : 0 < a) (x : E) (r : ℝ) :
    Continuous fun y : E ↦ (‖y - x‖ ^ 2 + a) ^ r :=
  continuous_iff_continuousAt.2 fun y ↦ (hasFDerivAt_base_rpow ha x y r).continuousAt

omit [FiniteDimensional ℝ E] in
lemma continuous_kernel₂ {a : ℝ} (ha : 0 < a) (x b : E) : Continuous (kernel₂ a x b) := by
  have h1 := continuous_base_rpow ha x (-(finrank ℝ E : ℝ) / 2)
  have h2 := continuous_base_rpow ha x (-(finrank ℝ E : ℝ) / 2 - 1)
  unfold kernel₂
  fun_prop

/-- The Laplacian of the kernel. -/
lemma sum_kernel₂ {a : ℝ} (ha : 0 < a) (x y : E) :
    ∑ i, kernel₂ a x (stdOrthonormalBasis ℝ E i) y =
      -((finrank ℝ E : ℝ) - 2) * finrank ℝ E *
        (a * (‖y - x‖ ^ 2 + a) ^ (-(finrank ℝ E : ℝ) / 2 - 1)) := by
  have h1 : ∑ i, inner ℝ (y - x) (stdOrthonormalBasis ℝ E i) ^ 2 = ‖y - x‖ ^ 2 := by
    have := (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left (y - x)
    simpa using this
  have h2 : (‖y - x‖ ^ 2 + a) ^ (-(finrank ℝ E : ℝ) / 2) =
      (‖y - x‖ ^ 2 + a) ^ (-(finrank ℝ E : ℝ) / 2 - 1) * (‖y - x‖ ^ 2 + a) := by
    rw [Real.rpow_sub_one (by positivity)]
    field_simp
  have h3 : ∀ i, kernel₂ a x (stdOrthonormalBasis ℝ E i) y =
      -((finrank ℝ E : ℝ) - 2) * (‖y - x‖ ^ 2 + a) ^ (-(finrank ℝ E : ℝ) / 2) +
      ((finrank ℝ E : ℝ) - 2) * finrank ℝ E * (‖y - x‖ ^ 2 + a) ^ (-(finrank ℝ E : ℝ) / 2 - 1) *
        inner ℝ (y - x) (stdOrthonormalBasis ℝ E i) ^ 2 := by
    intro i
    rw [kernel₂, (stdOrthonormalBasis ℝ E).norm_eq_one]
    ring
  simp only [h3]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

variable [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
lemma laplacian_eq_sum {w : E → ℝ} (hw : ContDiff ℝ 2 w) (y : E) :
    (Δ w) y = ∑ i, fderiv ℝ (fun z ↦ fderiv ℝ w z (stdOrthonormalBasis ℝ E i)) y
      (stdOrthonormalBasis ℝ E i) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ w) y :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
lemma continuous_laplacian {w : E → ℝ} (hw : ContDiff ℝ 2 w) : Continuous (Δ w) := by
  rw [funext (laplacian_eq_sum hw)]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hw1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ w y (stdOrthonormalBasis ℝ E i)) :=
    (hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact (hw1.continuous_fderiv one_ne_zero).clm_apply continuous_const

omit [MeasurableSpace E] [BorelSpace E] in
lemma hasCompactSupport_laplacian {w : E → ℝ} (hwc : HasCompactSupport w) :
    HasCompactSupport (Δ w) := by
  refine hwc.mono' fun y hy ↦ ?_
  by_contra h
  have h1 : w =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 h
  exact hy ((laplacian_congr_nhds h1).self_of_nhds.trans (by simp))

/-- Green's identity for the regularised kernel. -/
lemma integral_kernel_mul_laplacian {w : E → ℝ} (hw : ContDiff ℝ 2 w) (hwc : HasCompactSupport w)
    {a : ℝ} (ha : 0 < a) (x : E) :
    ∫ y, kernel E a x y * (Δ w) y = -((finrank ℝ E : ℝ) - 2) * finrank ℝ E *
      ∫ y, a * (‖y - x‖ ^ 2 + a) ^ (-(finrank ℝ E : ℝ) / 2 - 1) * w y := by
  have hK : Continuous (kernel E a x) := continuous_base_rpow ha x _
  have hK₁ : ∀ b, Continuous (kernel₁ a x b) := fun b ↦
    continuous_iff_continuousAt.2 fun y ↦ (fderiv_kernel₁ ha x b y).1.continuousAt
  have hw1 : ∀ b, ContDiff ℝ 1 (fun y ↦ fderiv ℝ w y b) := fun b ↦
    (hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hc1 : ∀ b, HasCompactSupport (fun y ↦ fderiv ℝ w y b) := fun b ↦
    hwc.fderiv_apply (𝕜 := ℝ) b
  have hcont2 : ∀ b, Continuous (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ w z b) y b) := fun b ↦
    ((hw1 b).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc2 : ∀ b, HasCompactSupport (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ w z b) y b) := fun b ↦
    (hc1 b).fderiv_apply (𝕜 := ℝ) b
  have key : ∀ b : E, ∫ y, kernel E a x y * fderiv ℝ (fun z ↦ fderiv ℝ w z b) y b =
      ∫ y, kernel₂ a x b y * w y := by
    intro b
    have e1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := b)
      (f := kernel E a x) (g := fun z ↦ fderiv ℝ w z b)
      (by
        simp only [(fderiv_kernel ha x b _).2]
        exact ((hK₁ b).mul (hw1 b).continuous).integrable_of_hasCompactSupport (hc1 b).mul_left)
      ((hK.mul (hcont2 b)).integrable_of_hasCompactSupport (hc2 b).mul_left)
      ((hK.mul (hw1 b).continuous).integrable_of_hasCompactSupport (hc1 b).mul_left)
      (fun y _ ↦ (fderiv_kernel ha x b y).1)
      (fun y _ ↦ (hw1 b).differentiable one_ne_zero y)
    have e2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := b)
      (f := kernel₁ a x b) (g := w)
      (by
        simp only [(fderiv_kernel₁ ha x b _).2]
        exact ((continuous_kernel₂ ha x b).mul hw.continuous).integrable_of_hasCompactSupport
          hwc.mul_left)
      (((hK₁ b).mul (hw1 b).continuous).integrable_of_hasCompactSupport (hc1 b).mul_left)
      (((hK₁ b).mul hw.continuous).integrable_of_hasCompactSupport hwc.mul_left)
      (fun y _ ↦ (fderiv_kernel₁ ha x b y).1)
      (fun y _ ↦ hw.differentiable two_ne_zero y)
    simp only [(fderiv_kernel ha x b _).2] at e1
    simp only [(fderiv_kernel₁ ha x b _).2] at e2
    rw [e1, e2, neg_neg]
  simp only [laplacian_eq_sum hw, Finset.mul_sum]
  rw [integral_finsetSum]
  · simp only [key]
    rw [← integral_finsetSum, ← integral_const_mul]
    · refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only
      rw [← Finset.sum_mul, sum_kernel₂ ha]
      ring
    · intro i _
      exact ((continuous_kernel₂ ha x _).mul hw.continuous).integrable_of_hasCompactSupport
        hwc.mul_left
  · intro i _
    exact (hK.mul (hcont2 _)).integrable_of_hasCompactSupport (hc2 _).mul_left

/-- The limit of the right-hand side of Green's identity. -/
lemma tendsto_integral_bubble {w : E → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w) (x : E) :
    Tendsto (fun k : ℕ ↦ ∫ y, (1 / ((k : ℝ) + 1)) ^ 2 *
      (‖y - x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) ^ (-(finrank ℝ E : ℝ) / 2 - 1) * w y) atTop
      (𝓝 (∫ z : E, (1 + ‖z‖ ^ 2) ^ (-((finrank ℝ E : ℝ) + 2) / 2) * w x)) := by
  have h1 : ∀ ε : ℝ, 0 < ε → ∫ y, ε ^ 2 *
      (‖y - x‖ ^ 2 + ε ^ 2) ^ (-(finrank ℝ E : ℝ) / 2 - 1) * w y =
      ∫ z : E, (1 + ‖z‖ ^ 2) ^ (-((finrank ℝ E : ℝ) + 2) / 2) * w (x + ε • z) := by
    intro ε hε
    rw [← integral_add_left_eq_self _ x]
    simp only [add_sub_cancel_left]
    have h2 := Measure.integral_comp_smul (μ := (volume : Measure E)) (fun y : E ↦ ε ^ 2 *
      (‖y‖ ^ 2 + ε ^ 2) ^ (-(finrank ℝ E : ℝ) / 2 - 1) * w (x + y)) ε
    have hp : 0 < ε ^ finrank ℝ E := by positivity
    rw [abs_of_pos (inv_pos.2 hp), smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hp.ne'] at h2
    rw [← h2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only
    have h3 : ‖ε • z‖ ^ 2 + ε ^ 2 = ε ^ 2 * (1 + ‖z‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg hε.le]; ring
    have h4 : (ε ^ 2) ^ (-(finrank ℝ E : ℝ) / 2 - 1) = (ε ^ finrank ℝ E * ε ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le, ← Real.rpow_natCast ε (finrank ℝ E),
        ← Real.rpow_add hε, ← Real.rpow_neg hε.le]
      congr 1; push_cast; ring
    rw [h3, Real.mul_rpow (by positivity) (by positivity), h4,
      show -(finrank ℝ E : ℝ) / 2 - 1 = -((finrank ℝ E : ℝ) + 2) / 2 by ring]
    field_simp
  have h2 : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k ↦ by positivity
  simp only [fun k : ℕ ↦ h1 _ (h2 k)]
  obtain ⟨C, hC⟩ := hwc.exists_bound_of_continuous hw
  have hI : Integrable (fun z : E ↦ (1 + ‖z‖ ^ 2) ^ (-((finrank ℝ E : ℝ) + 2) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by linarith)
  refine tendsto_integral_of_dominated_convergence
    (fun z ↦ (1 + ‖z‖ ^ 2) ^ (-((finrank ℝ E : ℝ) + 2) / 2) * C) (fun k ↦ ?_) (hI.mul_const C)
    (fun k ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
  · exact hI.aestronglyMeasurable.mul (by fun_prop : Continuous fun z : E ↦
      w (x + (1 / ((k : ℝ) + 1)) • z)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact hC _
  · refine tendsto_const_nhds.mul ?_
    have h3 : Tendsto (fun k : ℕ ↦ x + (1 / ((k : ℝ) + 1)) • z) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const z)
    exact (hw.tendsto x).comp h3

/-- The constant in the representation formula. -/
noncomputable def newtonConst (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  -((finrank ℝ E : ℝ) - 2) * finrank ℝ E *
    ∫ z : E, (1 + ‖z‖ ^ 2) ^ (-((finrank ℝ E : ℝ) + 2) / 2)

lemma newtonConst_ne_zero (hd : 3 ≤ finrank ℝ E) : newtonConst E ≠ 0 := by
  have hd' : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  have hI : Integrable (fun z : E ↦ (1 + ‖z‖ ^ 2) ^ (-((finrank ℝ E : ℝ) + 2) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by linarith)
  have hc : Continuous (fun z : E ↦ (1 + ‖z‖ ^ 2) ^ (-((finrank ℝ E : ℝ) + 2) / 2)) := by
    simpa [add_comm] using continuous_base_rpow (E := E) one_pos 0 (-((finrank ℝ E : ℝ) + 2) / 2)
  have h1 : 0 < ∫ z : E, (1 + ‖z‖ ^ 2) ^ (-((finrank ℝ E : ℝ) + 2) / 2) :=
    integral_pos_of_integrable_nonneg_nonzero (x := 0) hc hI (fun z ↦ by positivity) (by simp)
  have h2 : -((finrank ℝ E : ℝ) - 2) * finrank ℝ E < 0 := by nlinarith
  exact (mul_neg_of_neg_of_pos h2 h1).ne

/-- **Representation by the Newtonian kernel** at a point away from the support of the
Laplacian. -/
theorem newton_representation (hd : 3 ≤ finrank ℝ E) {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    (hwc : HasCompactSupport w) {x : E} {r : ℝ} (hr : 0 < r)
    (hx : ∀ y, ‖y - x‖ < r → (Δ w) y = 0) :
    newtonConst E * w x =
      ∫ y, (‖y - x‖ ^ 2) ^ (-((finrank ℝ E : ℝ) - 2) / 2) * (Δ w) y := by
  have hd' : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  have hψ : Continuous (Δ w) := continuous_laplacian hw
  have hψc : HasCompactSupport (Δ w) := hasCompactSupport_laplacian hwc
  have h1 := (tendsto_integral_bubble hw.continuous hwc x).const_mul
    (-((finrank ℝ E : ℝ) - 2) * finrank ℝ E)
  have h2 : ∀ k : ℕ, 0 < (1 / ((k : ℝ) + 1)) ^ 2 := fun k ↦ by positivity
  simp only [fun k : ℕ ↦ (integral_kernel_mul_laplacian hw hwc (h2 k) x).symm] at h1
  rw [integral_mul_const, ← mul_assoc] at h1
  refine tendsto_nhds_unique h1 ?_
  refine tendsto_integral_of_dominated_convergence
    (fun y ↦ (r ^ 2) ^ (-((finrank ℝ E : ℝ) - 2) / 2) * ‖(Δ w) y‖) (fun k ↦ ?_)
    ((hψ.norm.integrable_of_hasCompactSupport hψc.norm).const_mul _)
    (fun k ↦ Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun y ↦ ?_)
  · exact ((continuous_base_rpow (h2 k) x _).mul hψ).aestronglyMeasurable
  · by_cases hy : ‖y - x‖ < r
    · simp [hx y hy]
    · rw [norm_mul, kernel, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      have h3 : r ^ 2 ≤ ‖y - x‖ ^ 2 := by gcongr; exact not_lt.1 hy
      linarith [(h2 k).le]
  · by_cases hy : ‖y - x‖ < r
    · simp [hx y hy]
    · have h3 : 0 < ‖y - x‖ := hr.trans_le (not_lt.1 hy)
      refine Tendsto.mul ?_ tendsto_const_nhds
      have h4 : Tendsto (fun k : ℕ ↦ ‖y - x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) atTop
          (𝓝 (‖y - x‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)
      exact h4.rpow_const (Or.inl (by positivity))

end RubelLightOpenCriterion
