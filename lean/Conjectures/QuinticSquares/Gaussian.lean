import Conjectures.QuinticSquares.Poisson
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Theta inversion for unimodular Gram matrices
-/

namespace QuinticSquares

open MeasureTheory Set TopologicalSpace Real Complex Matrix

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unimodular integral Gram matrix `G`, with a real square root `S`. -/
structure GramData (G : Matrix ι ι ℤ) (S : Matrix ι ι ℝ) : Prop where
  root : Sᵀ * S = G.map (Int.cast : ℤ → ℝ)
  det : |S.det| = 1
  surj : ∀ m : ι → ℤ, ∃ u : ι → ℤ, G *ᵥ u = m

/-- The quadratic form `|S x|²`. -/
def qf (S : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := ∑ i, (S *ᵥ x) i ^ 2

theorem qf_nonneg (S : Matrix ι ι ℝ) (x : ι → ℝ) : 0 ≤ qf S x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem continuous_qf (S : Matrix ι ι ℝ) : Continuous (qf S) := by
  unfold qf
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact ((continuous_apply i).comp (Continuous.matrix_mulVec continuous_const continuous_id)).pow 2

theorem qf_parallelogram (S : Matrix ι ι ℝ) (x y : ι → ℝ) :
    qf S x ≤ 2 * qf S (y + x) + 2 * qf S y := by
  unfold qf
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mulVec_add, Pi.add_apply]
  nlinarith [sq_nonneg ((S *ᵥ x) i + 2 * (S *ᵥ y) i)]

theorem exists_qf_lower {S : Matrix ι ι ℝ} (hS : S.det ≠ 0) :
    ∃ ε > 0, ∀ x, ε * ‖x‖ ^ 2 ≤ qf S x := by
  obtain ⟨C, hC⟩ := (LinearMap.toContinuousLinearMap (Matrix.toLin' S⁻¹)).bound
  refine ⟨(C ^ 2)⁻¹, by have := hC.1; positivity, fun x ↦ ?_⟩
  have h1 := hC.2 (S *ᵥ x)
  have h2 : (LinearMap.toContinuousLinearMap (Matrix.toLin' S⁻¹)) (S *ᵥ x) = x := by
    change S⁻¹ *ᵥ (S *ᵥ x) = x
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hS), one_mulVec]
  rw [h2] at h1
  have h3 : ‖S *ᵥ x‖ ^ 2 ≤ qf S x := by
    have h4 : ‖S *ᵥ x‖ ≤ √(qf S x) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      exact Finset.single_le_sum (f := fun i ↦ (S *ᵥ x) i ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    calc ‖S *ᵥ x‖ ^ 2 ≤ √(qf S x) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt (qf_nonneg S x)
  have hCpos := hC.1
  rw [inv_mul_le_iff₀ (by positivity)]
  calc ‖x‖ ^ 2 ≤ (C * ‖S *ᵥ x‖) ^ 2 := by gcongr
    _ = C ^ 2 * ‖S *ᵥ x‖ ^ 2 := by ring
    _ ≤ _ := by gcongr

theorem summable_gauss_norm {c : ℝ} (hc : 0 < c) :
    Summable fun k : ι → ℤ ↦ rexp (-(c * ‖toR k‖ ^ 2)) := by
  let b := Pi.basisFun ℝ ι
  let Λ := Submodule.span ℤ (Set.range b)
  have hmem : ∀ k : ι → ℤ, toR k ∈ Λ := by
    intro k
    rw [Module.Basis.mem_span_iff_repr_mem]
    intro i
    exact ⟨k i, by simp [b, toR]⟩
  have hinj : Function.Injective fun k : ι → ℤ ↦ (⟨toR k, hmem k⟩ : Λ) := by
    intro k l h
    have h1 := congrArg Subtype.val h
    ext i
    have := congrFun h1 i
    simpa [toR] using this
  set N := Module.finrank ℤ Λ + 1
  have h1 := (ZLattice.summable_norm_pow_inv Λ (2 * N) (by omega)).comp_injective hinj
  refine Summable.of_norm_bounded_eventually (h1.mul_left ((N.factorial : ℝ) / c ^ N)) ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ι → ℤ)).subset fun k hk ↦ ?_
  by_contra hk0
  apply hk
  have h2 : 0 < ‖toR k‖ := by
    rw [norm_pos_iff]
    intro h
    apply hk0
    ext i
    simpa [toR] using congrFun h i
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg]
  have h3 := Real.pow_div_factorial_le_exp (c * ‖toR k‖ ^ 2) (by positivity) N
  have h4 : (rexp (c * ‖toR k‖ ^ 2))⁻¹ ≤ ((c * ‖toR k‖ ^ 2) ^ N / N.factorial)⁻¹ :=
    inv_anti₀ (by positivity) h3
  refine h4.trans (le_of_eq ?_)
  change _ = _ * ‖toR k‖⁻¹ ^ (2 * N)
  rw [inv_div, mul_pow, ← pow_mul, inv_pow]
  field_simp

theorem summable_gauss {S : Matrix ι ι ℝ} (hS : S.det ≠ 0) {c : ℝ} (hc : 0 < c) (a : ι → ℝ) :
    Summable fun k : ι → ℤ ↦ rexp (-(c * qf S (a + toR k))) := by
  obtain ⟨ε, hε, h⟩ := exists_qf_lower hS
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
    ((summable_gauss_norm (ι := ι) (c := c * ε / 2) (by positivity)).mul_left
      (rexp (c * qf S a)))
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 := qf_parallelogram S (toR k) a
  have h2 := h (toR k)
  nlinarith

namespace GramData

variable {G : Matrix ι ι ℤ} {S : Matrix ι ι ℝ} (h : GramData G S)
include h

theorem det_ne_zero : S.det ≠ 0 := by
  intro h0
  have := h.det
  rw [h0, abs_zero] at this
  exact zero_ne_one this

theorem pairing (u : ι → ℤ) (x : ι → ℝ) :
    ∑ i, ((G *ᵥ u) i : ℝ) * x i = ∑ i, (S *ᵥ toR u) i * (S *ᵥ x) i := by
  have h1 : ∀ i, ((G *ᵥ u) i : ℝ) = (Sᵀ *ᵥ (S *ᵥ toR u)) i := by
    intro i
    rw [mulVec_mulVec, h.root]
    simp [mulVec, dotProduct, toR]
  simp_rw [h1]
  change (Sᵀ *ᵥ (S *ᵥ toR u)) ⬝ᵥ x = (S *ᵥ toR u) ⬝ᵥ (S *ᵥ x)
  rw [mulVec_transpose, dotProduct_mulVec]

theorem mulVec_bijective : Function.Bijective fun u : ι → ℤ ↦ G *ᵥ u := by
  refine ⟨fun u v huv ↦ ?_, h.surj⟩
  have h0 : ∀ w : ι → ℤ, G *ᵥ w = 0 → w = 0 := by
    intro w hw
    have h1 : qf S (toR w) = 0 := by
      have := h.pairing w (toR w)
      rw [hw] at this
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero] at this
      rw [qf, this]
      exact Finset.sum_congr rfl fun i _ ↦ pow_two _
    obtain ⟨ε, hε, hl⟩ := exists_qf_lower h.det_ne_zero
    have h2 := hl (toR w)
    rw [h1] at h2
    have h3 : ‖toR w‖ = 0 := by
      have : ‖toR w‖ ^ 2 ≤ 0 := by nlinarith
      nlinarith [norm_nonneg (toR w)]
    ext i
    simpa [toR] using congrFun (norm_eq_zero.1 h3) i
  have : u - v = 0 := h0 _ (by rw [mulVec_sub]; exact sub_eq_zero.2 huv)
  exact sub_eq_zero.1 this

theorem integral_gauss {b : ℂ} (hb : 0 < b.re) (u : ι → ℤ) :
    ∫ x, chr (-(G *ᵥ u)) x * cexp (-b * qf S x) =
      (π / b) ^ (Fintype.card ι / 2 : ℂ) * cexp (-(π ^ 2 * qf S (toR u)) / b) := by
  let g : (ι → ℝ) → ℂ := fun y ↦
    cexp (-b * ∑ i, (y i : ℂ) ^ 2 + ∑ i, (-2 * π * I * (S *ᵥ toR u) i) * y i)
  have h1 : ∀ x, chr (-(G *ᵥ u)) x * cexp (-b * qf S x) = g (Matrix.toLin' S x) := by
    intro x
    rw [chr, ← Complex.exp_add, add_comm]
    have h2 := congrArg (fun t : ℝ ↦ (t : ℂ)) (h.pairing u x)
    simp only [ofReal_sum, ofReal_mul, ofReal_intCast] at h2
    have h3 : ∑ i, (((-(G *ᵥ u)) i : ℤ) : ℂ) * (x i : ℂ) =
        - ∑ i, ((S *ᵥ toR u) i : ℂ) * ((S *ᵥ x) i : ℂ) := by
      rw [← h2, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.neg_apply]; push_cast; ring
    simp only [g, toLin'_apply]
    rw [h3, qf]
    congr 2
    · push_cast; rfl
    · rw [mul_neg, ← mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  simp_rw [h1]
  have h4 := Real.map_matrix_volume_pi_eq_smul_volume_pi h.det_ne_zero
  have h5 : ∫ x, g (Matrix.toLin' S x) = ∫ y, g y := by
    have hemb : MeasurableEmbedding (Matrix.toLin' S) :=
      (LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofIsUnitDet (f := Matrix.toLin' S)
        (v := Pi.basisFun ℝ ι) (v' := Pi.basisFun ℝ ι) (by
          rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
          exact isUnit_iff_ne_zero.2 h.det_ne_zero))).toHomeomorph.measurableEmbedding
    rw [← hemb.integral_map, h4, abs_inv, h.det, inv_one, ENNReal.ofReal_one, one_smul]
  rw [h5]
  simp only [g]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add hb]
  congr 2
  have h6 : ∑ i, (-2 * (π : ℂ) * I * ((S *ᵥ toR u) i : ℂ)) ^ 2 =
      -4 * (π : ℂ) ^ 2 * (qf S (toR u) : ℂ) := by
    rw [qf]; push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination 4 * (π : ℂ) ^ 2 * ((S *ᵥ toR u) i : ℂ) ^ 2 * I_sq
  rw [h6]
  have : b ≠ 0 := by rintro rfl; simp at hb
  field_simp

/-- Poisson summation for the Gaussian of a unimodular form. -/
theorem gauss_poisson {b : ℂ} (hb : 0 < b.re) (a : ι → ℝ) :
    ∑' k : ι → ℤ, cexp (-b * qf S (a + toR k)) =
      (π / b) ^ (Fintype.card ι / 2 : ℂ) * ∑' u : ι → ℤ,
        cexp (-(π ^ 2 * qf S (toR u)) / b) * chr (G *ᵥ u) a := by
  let f : C(ι → ℝ, ℂ) := ⟨fun x ↦ cexp (-b * qf S x), by
    have := continuous_qf S
    fun_prop⟩
  have hnorm : ∀ x, ‖f x‖ = rexp (-(b.re * qf S x)) := by
    intro x
    simp only [f, ContinuousMap.coe_mk, Complex.norm_exp]
    congr 1
    simp
  have hsum : Summable fun u : ι → ℤ ↦ cexp (-(π ^ 2 * qf S (toR u)) / b) := by
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    have hpos : 0 < (b⁻¹).re := by
      rw [Complex.inv_re]; exact div_pos hb (Complex.normSq_pos.2 hb0)
    have := summable_gauss h.det_ne_zero (c := π ^ 2 * (b⁻¹).re) (by positivity) 0
    refine Summable.of_norm (this.congr fun u ↦ ?_)
    rw [Complex.norm_exp, zero_add]
    congr 1
    rw [div_eq_mul_inv, show -((π : ℂ) ^ 2 * (qf S (toR u) : ℂ)) * b⁻¹ =
      ((-(π ^ 2 * qf S (toR u)) : ℝ) : ℂ) * b⁻¹ by push_cast; ring, Complex.re_ofReal_mul]
    ring
  have hint : Integrable f := by
    have h1 := h.integral_gauss hb 0
    by_contra hcon
    have h2 : ∀ x : ι → ℝ, chr (-(G *ᵥ (0 : ι → ℤ))) x * cexp (-b * qf S x) = f x := by
      intro x; simp [chr, f]
    simp_rw [h2] at h1
    rw [integral_undef hcon] at h1
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    exact mul_ne_zero (fun h3 ↦ (div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) hb0)
      (Complex.cpow_eq_zero_iff _ _ |>.1 h3).1) (Complex.exp_ne_zero _) h1.symm
  have hK : ∀ K : Compacts (ι → ℝ), Summable fun k : ι → ℤ ↦
      ‖(f.comp (ContinuousMap.addRight (toR k))).restrict K‖ := by
    intro K
    obtain ⟨C, hC⟩ := (K.isCompact.image (continuous_qf S)).bddAbove
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_gauss h.det_ne_zero (c := b.re / 2) (by positivity) 0).mul_left
        (rexp (b.re * C)))
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
    change ‖f (x + toR k)‖ ≤ _
    rw [hnorm, ← Real.exp_add, Real.exp_le_exp, zero_add]
    have h1 := qf_parallelogram S (toR k) x
    have h2 : qf S x ≤ C := hC ⟨x, x.2, rfl⟩
    nlinarith
  have hcoef : ∀ u : ι → ℤ, ∫ x, chr (-(G *ᵥ u)) x * f x =
      (π / b) ^ (Fintype.card ι / 2 : ℂ) * cexp (-(π ^ 2 * qf S (toR u)) / b) :=
    fun u ↦ h.integral_gauss hb u
  let e : (ι → ℤ) ≃ (ι → ℤ) := Equiv.ofBijective _ h.mulVec_bijective
  have hs : Summable fun m : ι → ℤ ↦ ∫ x, chr (-m) x * f x := by
    rw [← e.summable_iff]
    exact (hsum.mul_left _).congr fun u ↦ (hcoef u).symm
  have key := tsum_eq_tsum_integral f hint hK hs a
  rw [← e.tsum_eq fun m ↦ (∫ y, chr (-m) y * f y) * chr m a] at key
  refine key.trans ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun u ↦ ?_
  change (∫ x, chr (-(G *ᵥ u)) x * f x) * chr (G *ᵥ u) a = _
  rw [hcoef]; ring

end GramData

end QuinticSquares
