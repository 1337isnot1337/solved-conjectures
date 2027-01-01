import Conjectures.QuinticSquares.Poisson
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparison of lattice sums with integrals

For a Lipschitz function `h` supported in the unit cube, sums of `h` over a shifted lattice,
scaled by a factor of size `T ≤ 1` in every coordinate, agree with the integral up to
`O(T¹⁻ⁿ)`.
-/

namespace QuinticSquares

open MeasureTheory Set Matrix

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem integral_comp_mulVec {M : Matrix ι ι ℝ} (hM : M.det ≠ 0) (g : (ι → ℝ) → ℝ) :
    ∫ x, g (M *ᵥ x) = |M.det|⁻¹ * ∫ x, g x := by
  have hemb : MeasurableEmbedding (Matrix.toLin' M) :=
    (LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofIsUnitDet (f := Matrix.toLin' M)
      (v := Pi.basisFun ℝ ι) (v' := Pi.basisFun ℝ ι) (by
        rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
        exact isUnit_iff_ne_zero.2 hM))).toHomeomorph.measurableEmbedding
  change ∫ x, g (Matrix.toLin' M x) = _
  rw [← hemb.integral_map, Real.map_matrix_volume_pi_eq_smul_volume_pi hM, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, smul_eq_mul]

/-- Lipschitz functions supported in the unit cube. -/
structure IsBump (h : (ι → ℝ) → ℝ) (L : ℝ) : Prop where
  lip : ∀ x y, |h x - h y| ≤ L * ‖x - y‖
  supp : ∀ x, 1 < ‖x‖ → h x = 0

namespace IsBump

variable {h : (ι → ℝ) → ℝ} {L : ℝ} (hh : IsBump h L)
include hh

theorem continuous : Continuous h := by
  have : LipschitzWith (Real.toNNReal L) h := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact (hh.lip x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (norm_nonneg _))
  exact this.continuous

theorem hasCompactSupport : HasCompactSupport h := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ι → ℝ) 1) ?_
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_contra hcon
  exact hx (hh.supp x (not_le.1 hcon))

theorem integrable : Integrable h := hh.continuous.integrable_of_hasCompactSupport
  hh.hasCompactSupport

end IsBump

/-- The integral points of a cube. -/
noncomputable def box (ι : Type*) [Fintype ι] [DecidableEq ι] (R : ℝ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-⌊R⌋) ⌊R⌋

theorem mem_box {R : ℝ} {k : ι → ℤ} (hk : ‖toR k‖ ≤ R) : k ∈ box ι R := by
  rw [box, Fintype.mem_piFinset]
  intro i
  have h1 := (norm_le_pi_norm (toR k) i).trans hk
  rw [Real.norm_eq_abs, toR, abs_le] at h1
  rw [Finset.mem_Icc]
  have h2 : k i ≤ ⌊R⌋ := Int.le_floor.2 h1.2
  have h3 : -k i ≤ ⌊R⌋ := Int.le_floor.2 (by push_cast; linarith [h1.1])
  exact ⟨by linarith, h2⟩

theorem card_box {R : ℝ} (hR : 0 ≤ R) : ((box ι R).card : ℝ) ≤ (2 * R + 1) ^ Fintype.card ι := by
  rw [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Nat.cast_pow]
  gcongr
  rw [Int.card_Icc]
  have h1 : 0 ≤ ⌊R⌋ := Int.floor_nonneg.2 hR
  have h2 : (((⌊R⌋ + 1 - -⌊R⌋).toNat : ℤ) : ℝ) = 2 * (⌊R⌋ : ℝ) + 1 := by
    rw [Int.toNat_of_nonneg (by linarith)]; push_cast; ring
  have h3 := Int.floor_le R
  have h4 : ((⌊R⌋ + 1 - -⌊R⌋).toNat : ℝ) = 2 * (⌊R⌋ : ℝ) + 1 := by exact_mod_cast h2
  rw [h4]; linarith

theorem volume_cube (k : ι → ℤ) : volume (cube k) = 1 := by
  have : cube k = Set.pi univ fun i ↦ Ioc (k i : ℝ) (k i + 1) := by ext; simp [cube]
  rw [this, volume_pi_pi]
  simp [Real.volume_Ioc]

/-- Only finitely many lattice points contribute to a lattice sum. -/
theorem finite_support {h : (ι → ℝ) → ℝ} {L : ℝ} (hh : IsBump h L) {A : Matrix ι ι ℝ}
    (hA : A.det ≠ 0) {y : ι → ℝ} (hy : ∀ i, y i ≠ 0) :
    (Function.support fun k : ι → ℤ ↦ h (y * (A *ᵥ toR k))).Finite := by
  let M := Matrix.diagonal y * A
  have hM : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ hy i) hA
  obtain ⟨C, hC0, hC⟩ := (LinearMap.toContinuousLinearMap (Matrix.toLin' M⁻¹)).bound
  replace hC : ∀ x, ‖M⁻¹ *ᵥ x‖ ≤ C * ‖x‖ := hC
  refine (box ι C).finite_toSet.subset fun k hk ↦ mem_box ?_
  have h1 : y * (A *ᵥ toR k) = M *ᵥ toR k := by
    rw [← mulVec_mulVec]; ext i; rw [mulVec_diagonal, Pi.mul_apply]
  have h2 : ‖M *ᵥ toR k‖ ≤ 1 := by
    by_contra hcon
    exact hk (by simp only [h1]; exact hh.supp _ (not_le.1 hcon))
  have h3 := hC (M *ᵥ toR k)
  rw [mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec] at h3
  nlinarith

/-- **The comparison of a lattice sum with an integral.** -/
theorem riemann_sum {h : (ι → ℝ) → ℝ} {L : ℝ} (hh : IsBump h L) {A : Matrix ι ι ℝ}
    (hA : A.det ≠ 0) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ C, ∀ T, 0 < T → T ≤ 1 → ∀ y : ι → ℝ, (∀ i, c * T ≤ |y i| ∧ |y i| ≤ B * T) →
      ∀ a : ι → ℝ, ‖a‖ ≤ 1 →
      |∑' k : ι → ℤ, h (y * (A *ᵥ (a + toR k))) - (|A.det| * ∏ i, |y i|)⁻¹ * ∫ x, h x| ≤
        C * (T / T ^ Fintype.card ι) := by
  obtain ⟨M, hM0, hM⟩ := (LinearMap.toContinuousLinearMap (Matrix.toLin' A)).bound
  obtain ⟨M', hM0', hM'⟩ := (LinearMap.toContinuousLinearMap (Matrix.toLin' A⁻¹)).bound
  replace hM : ∀ x, ‖A *ᵥ x‖ ≤ M * ‖x‖ := hM
  replace hM' : ∀ x, ‖A⁻¹ *ᵥ x‖ ≤ M' * ‖x‖ := hM'
  have hL : 0 ≤ |L| := abs_nonneg L
  let ρ : ℝ := M' * ((1 + 2 * B * M) / c)
  have hρ : 0 ≤ ρ := by positivity
  refine ⟨(2 * ρ + 1) ^ Fintype.card ι * (2 * |L| * B * M), fun T hT hT1 y hy a ha ↦ ?_⟩
  let H : (ι → ℝ) → ℝ := fun x ↦ h (y * (A *ᵥ x))
  have hmul : ∀ x, ‖y * (A *ᵥ x)‖ ≤ B * T * (M * ‖x‖) := by
    intro x
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hy i).2 ((norm_le_pi_norm _ i).trans (hM x)) (norm_nonneg _) (by positivity)
  have hlow : ∀ x, ‖x‖ ≤ M' * (‖y * (A *ᵥ x)‖ / (c * T)) := by
    intro x
    have h1 : A⁻¹ *ᵥ (A *ᵥ x) = x := by
      rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), one_mulVec]
    have h2 := hM' (A *ᵥ x)
    rw [h1] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hM0'.le)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    rw [le_div_iff₀ (by positivity)]
    have h3 := norm_le_pi_norm (y * (A *ᵥ x)) i
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (y i)] at h3
    have h4 := (hy i).1
    have h5 := norm_nonneg ((A *ᵥ x) i)
    nlinarith
  have hmulsub : ∀ x z, y * (A *ᵥ x) - y * (A *ᵥ z) = y * (A *ᵥ (x - z)) := by
    intro x z; rw [mulVec_sub, mul_sub]
  have hcub : ∀ (k : ι → ℤ), ∀ x ∈ cube k, ‖x - toR k‖ ≤ 1 := by
    intro k x hx
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
    have := hx i
    rw [Pi.sub_apply, toR, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [this.1, this.2]
  -- only the points of a box contribute
  have hvan : ∀ k : ι → ℤ, k ∉ box ι (ρ / T) → ∀ x, ‖x - toR k‖ ≤ 1 → H x = 0 := by
    intro k hk x hx
    refine hh.supp _ ?_
    by_contra hcon
    push Not at hcon
    refine hk (mem_box ?_)
    have h1 : ‖y * (A *ᵥ toR k)‖ ≤ 1 + 2 * B * M := by
      have h2 : y * (A *ᵥ toR k) = y * (A *ᵥ x) - y * (A *ᵥ (x - toR k)) := by
        rw [← hmulsub]; abel
      rw [h2]
      refine (norm_sub_le _ _).trans ?_
      have h3 := hmul (x - toR k)
      have h4 : B * T * (M * ‖x - toR k‖) ≤ B * 1 * (M * 1) := by gcongr
      have h5 : 0 ≤ B * M := by positivity
      linarith
    refine (hlow _).trans ?_
    have h6 : ρ / T = M' * ((1 + 2 * B * M) / (c * T)) := by simp only [ρ]; field_simp
    rw [h6]
    gcongr
  have ha' : ∀ k : ι → ℤ, ‖(a + toR k) - toR k‖ ≤ 1 := fun k ↦ by simpa using ha
  have hsum : ∑' k : ι → ℤ, H (a + toR k) = ∑ k ∈ box ι (ρ / T), H (a + toR k) :=
    tsum_eq_sum fun k hk ↦ hvan k hk _ (ha' k)
  have hdet : (Matrix.diagonal y * A).det = (∏ i, y i) * A.det := by
    rw [det_mul, det_diagonal]
  have hy0 : ∀ i, y i ≠ 0 := fun i h0 ↦ by
    have h1 := (hy i).1
    rw [h0, abs_zero] at h1
    have : 0 < c * T := by positivity
    linarith
  have hdet0 : (Matrix.diagonal y * A).det ≠ 0 := by
    rw [hdet]; exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ hy0 i) hA
  have hHeq : ∀ x, H x = h ((Matrix.diagonal y * A) *ᵥ x) := by
    intro x
    simp only [H]
    congr 1
    rw [← mulVec_mulVec]
    ext i
    rw [mulVec_diagonal, Pi.mul_apply]
  have hint : ∫ x, H x = (|A.det| * ∏ i, |y i|)⁻¹ * ∫ x, h x := by
    simp_rw [hHeq]
    rw [integral_comp_mulVec hdet0, hdet, abs_mul, Finset.abs_prod, mul_comm |A.det|]
  have hHc : Continuous H := by
    refine hh.continuous.comp (continuous_const.mul ?_)
    exact Continuous.matrix_mulVec continuous_const continuous_id
  have hHi : Integrable H := by
    refine hHc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ι → ℝ) (M' * (1 / (c * T)))) ?_)
    intro x hx
    rw [mem_closedBall_zero_iff]
    refine (hlow x).trans ?_
    have : ‖y * (A *ᵥ x)‖ ≤ 1 := by
      by_contra hcon
      exact hx (hh.supp _ (not_le.1 hcon))
    gcongr
  have hsplit : ∫ x, H x = ∑ k ∈ box ι (ρ / T), ∫ x in cube k, H x := by
    rw [← setIntegral_univ, ← iUnion_cube,
      integral_iUnion measurableSet_cube disjoint_cube hHi.integrableOn]
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [setIntegral_congr_fun (measurableSet_cube k) fun x hx ↦ hvan k hk x (hcub k x hx)]
    simp
  change |∑' k : ι → ℤ, H (a + toR k) - _| ≤ _
  rw [← hint, hsum, hsplit, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : ι → ℤ, |H (a + toR k) - ∫ x in cube k, H x| ≤ 2 * |L| * B * M * T := by
    intro k
    have h1 : H (a + toR k) = ∫ _x in cube k, H (a + toR k) := by
      rw [setIntegral_const, measureReal_def, volume_cube]; simp
    have hfin : volume (cube k) ≠ ⊤ := by rw [volume_cube]; exact ENNReal.one_ne_top
    rw [h1, ← integral_sub (integrableOn_const hfin) hHi.integrableOn]
    have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cube k)
      (f := fun x ↦ H (a + toR k) - H x) (C := 2 * |L| * B * M * T) hfin.lt_top fun x hx ↦ ?_
    · rwa [measureReal_def, volume_cube, ENNReal.toReal_one, mul_one] at h2
    · rw [Real.norm_eq_abs]
      refine (hh.lip _ _).trans ?_
      rw [hmulsub]
      have h3 : ‖a + toR k - x‖ ≤ 2 := by
        have : a + toR k - x = (a + toR k - toR k) - (x - toR k) := by abel
        rw [this]
        refine (norm_sub_le _ _).trans ?_
        linarith [ha' k, hcub k x hx]
      calc L * ‖y * (A *ᵥ (a + toR k - x))‖ ≤ |L| * (B * T * (M * ‖a + toR k - x‖)) := by
            refine mul_le_mul (le_abs_self L) (hmul _) (norm_nonneg _) hL
        _ ≤ |L| * (B * T * (M * 2)) := by gcongr
        _ = _ := by ring
  calc |∑ k ∈ box ι (ρ / T), (H (a + toR k) - ∫ x in cube k, H x)|
      ≤ ∑ k ∈ box ι (ρ / T), |H (a + toR k) - ∫ x in cube k, H x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ box ι (ρ / T), 2 * |L| * B * M * T := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (box ι (ρ / T)).card * (2 * |L| * B * M * T) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (ρ / T) + 1) ^ Fintype.card ι * (2 * |L| * B * M * T) := by
        gcongr; exact card_box (by positivity)
    _ ≤ ((2 * ρ + 1) / T) ^ Fintype.card ι * (2 * |L| * B * M * T) := by
        gcongr
        have h1 : ρ / T * T = ρ := div_mul_cancel₀ _ hT.ne'
        rw [le_div_iff₀ hT, add_mul, mul_assoc, h1]; linarith
    _ = _ := by rw [div_pow]; ring

end QuinticSquares
