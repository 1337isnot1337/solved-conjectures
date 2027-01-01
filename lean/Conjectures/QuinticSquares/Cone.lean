import Conjectures.QuinticSquares.Kernel
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Unfolding an integral over a fundamental cone for the units

The number field `K` is totally real.  Points of the positive orthant are indexed by the
infinite places of `K`.
-/

namespace QuinticSquares

open MeasureTheory Set NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
  NumberField.Units Module

set_option linter.unusedSectionVars false

open scoped Classical

variable (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]

/-- The part of the fundamental cone in the positive orthant. -/
def cone : Set (InfinitePlace K → ℝ) :=
  {y | y ∈ orthant (InfinitePlace K) ∧ mixedSpaceOfRealSpace y ∈ fundamentalCone K}

variable {K}

/-- The absolute values of a unit at the infinite places. -/
noncomputable def uabs (u : (𝓞 K)ˣ) : InfinitePlace K → ℝ := fun w ↦ w (u : K)

theorem uabs_pos (u : (𝓞 K)ˣ) : uabs u ∈ orthant (InfinitePlace K) := fun w ↦
  InfinitePlace.pos_iff.2 (by simp)

theorem prod_place (x : K) : ∏ w : InfinitePlace K, w x = |Algebra.norm ℚ x| := by
  have := InfinitePlace.prod_eq_abs_norm x
  simpa [IsTotallyReal.mult_eq] using this

theorem prod_uabs (u : (𝓞 K)ˣ) : ∏ w, uabs u w = 1 := by
  simp only [uabs]
  rw [prod_place]
  have := Units.norm K u
  exact_mod_cast this

theorem uabs_mul (u v : (𝓞 K)ˣ) : uabs (u * v) = uabs u * uabs v := by
  ext w; simp [uabs]

theorem uabs_one : uabs (1 : (𝓞 K)ˣ) = 1 := by ext w; simp [uabs]

variable (K)

theorem measurableSet_cone : MeasurableSet (cone K) :=
  measurableSet_orthant.inter
    ((mixedSpaceOfRealSpace (K := K)).continuous.measurable (measurableSet_fundamentalCone K))

variable {K}

theorem uabs_mul_mem {y : InfinitePlace K → ℝ} (hy : y ∈ orthant _) (u : (𝓞 K)ˣ) :
    uabs u * y ∈ orthant _ := fun w ↦ mul_pos (uabs_pos u w) (hy w)

theorem uabs_mul_mem_cone {y : InfinitePlace K → ℝ} (hy : y ∈ orthant _) (u : (𝓞 K)ˣ) :
    uabs u * y ∈ cone K ↔ u • mixedSpaceOfRealSpace y ∈ fundamentalCone K := by
  have h1 : ∀ w, normAtPlace w (mixedSpaceOfRealSpace (uabs u * y)) =
      normAtPlace w (u • mixedSpaceOfRealSpace y) := by
    intro w
    rw [normAtPlace_mixedSpaceOfRealSpace (uabs_mul_mem hy u w).le,
      unitSMul_smul, map_mul, normAtPlace_mixedSpaceOfRealSpace (hy w).le,
      normAtPlace_apply]
    rfl
  exact ⟨fun h ↦ fundamentalCone.mem_of_normAtPlace_eq h.2 fun w ↦ (h1 w).symm,
    fun h ↦ ⟨uabs_mul_mem hy u, fundamentalCone.mem_of_normAtPlace_eq h h1⟩⟩

theorem norm_real {y : InfinitePlace K → ℝ} (hy : y ∈ orthant _) :
    mixedEmbedding.norm (mixedSpaceOfRealSpace y) = ∏ w, y w := by
  rw [mixedEmbedding.norm_apply]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [IsTotallyReal.mult_eq, pow_one, normAtPlace_mixedSpaceOfRealSpace (hy w).le]

/-- Every point of the positive orthant has exactly `torsionOrder K` translates in the cone. -/
theorem tsum_cone {y : InfinitePlace K → ℝ} (hy : y ∈ orthant _) :
    ∑' u : (𝓞 K)ˣ, (cone K).indicator (1 : (InfinitePlace K → ℝ) → ENNReal) (uabs u * y) =
      torsionOrder K := by
  have hn : mixedEmbedding.norm (mixedSpaceOfRealSpace (K := K) y) ≠ 0 := by
    rw [norm_real hy]; exact (Finset.prod_pos fun w _ ↦ hy w).ne'
  obtain ⟨u₀, hu₀⟩ := fundamentalCone.exists_unit_smul_mem hn
  have h1 : ∀ u : (𝓞 K)ˣ, (cone K).indicator (1 : (InfinitePlace K → ℝ) → ENNReal)
      (uabs (u * u₀) * y) =
      (torsion K : Set (𝓞 K)ˣ).indicator 1 u := by
    intro u
    have h2 : uabs (u * u₀) * y ∈ cone K ↔ u ∈ torsion K := by
      rw [uabs_mul_mem_cone hy, mul_smul]
      exact fundamentalCone.unit_smul_mem_iff_mem_torsion hu₀ u
    by_cases h : u ∈ torsion K
    · rw [indicator_of_mem (h2.2 h), indicator_of_mem h]; rfl
    · rw [indicator_of_notMem (fun h3 ↦ h (h2.1 h3)), indicator_of_notMem h]
  rw [← (Equiv.mulRight u₀).tsum_eq]
  simp only [Equiv.coe_mulRight, h1]
  rw [← tsum_subtype]
  have h2 : Finite (torsion K) := inferInstance
  simp [torsionOrder, ENat.card_eq_coe_natCard]

theorem countable_integers (K : Type*) [Field K] [NumberField K] : Countable (𝓞 K) :=
  (RingOfIntegers.basis K).equivFun.toEquiv.countable_iff.2 inferInstance

/-- **Unfolding.**  The sum over the units of the integrals over the cone is the integral over
the positive orthant, up to the number of roots of unity. -/
theorem unfold (g : (InfinitePlace K → ℝ) → ENNReal) (hg : Measurable g) :
    ∑' u : (𝓞 K)ˣ, ∫⁻ y in cone K, g (uabs u * y) =
      torsionOrder K * ∫⁻ y in orthant (InfinitePlace K), g y := by
  have hcount : Countable (𝓞 K)ˣ := by
    have := countable_integers K
    exact Units.val_injective.countable
  have h1 : ∀ u : (𝓞 K)ˣ, ∫⁻ y in cone K, g (uabs u * y) =
      ∫⁻ y in orthant (InfinitePlace K), (cone K).indicator 1 (uabs u⁻¹ * y) * g y := by
    intro u
    have hinv : ∀ y, uabs u⁻¹ * (uabs u * y) = y := by
      intro y; rw [← mul_assoc, ← uabs_mul, inv_mul_cancel, uabs_one, one_mul]
    have h2 := lintegral_scale (uabs_pos u) (orthant (InfinitePlace K))
      fun y ↦ (cone K).indicator 1 (uabs u⁻¹ * y) * g y
    rw [prod_uabs, inv_one, ENNReal.ofReal_one, one_mul] at h2
    rw [← h2]
    have h3 : (fun y ↦ uabs u * y) ⁻¹' orthant (InfinitePlace K) = orthant _ := by
      ext y; exact forall_congr' fun i ↦ mul_pos_iff_of_pos_left (uabs_pos u i)
    rw [h3]
    simp_rw [hinv]
    have h4 : ∀ y, (cone K).indicator 1 y * g (uabs u * y) =
        (cone K).indicator (fun y ↦ g (uabs u * y)) y := by
      intro y
      by_cases h : y ∈ cone K
      · simp [h]
      · simp [h]
    simp_rw [h4]
    rw [setLIntegral_indicator (measurableSet_cone K),
      inter_eq_left.2 fun y (hy : y ∈ cone K) ↦ hy.1]
  simp_rw [h1]
  rw [← lintegral_tsum, ← lintegral_const_mul _ hg]
  · refine setLIntegral_congr_fun measurableSet_orthant fun y hy ↦ ?_
    rw [ENNReal.tsum_mul_right, ← (Equiv.inv (𝓞 K)ˣ).tsum_eq]
    simp only [Equiv.inv_apply, inv_inv]
    rw [tsum_cone hy]
  · intro u
    refine (Measurable.mul ?_ hg).aemeasurable
    exact (measurable_one.indicator (measurableSet_cone K)).comp (measurable_const_mul _)

variable (K)

theorem cone_bounded : ∃ B, 0 < B ∧ ∀ y ∈ cone K, ∏ w, y w ≤ 1 → ∀ w, y w ≤ B := by
  obtain ⟨B, hB⟩ := Bornology.IsBounded.exists_norm_le (E := mixedSpace K)
    (s := fundamentalCone.normLeOne K) (fundamentalCone.isBounded_normLeOne K)
  refine ⟨max B 1, by positivity, fun y hy h w ↦ ?_⟩
  have h1 := hB (mixedSpaceOfRealSpace y) ⟨hy.2, by
    change mixedEmbedding.norm _ ≤ 1; rw [norm_real hy.1]; exact h⟩
  refine le_trans ?_ (h1.trans (le_max_left _ _))
  rw [norm_eq_sup'_normAtPlace, ← normAtPlace_mixedSpaceOfRealSpace (hy.1 w).le]
  exact Finset.le_sup' (fun w ↦ normAtPlace w (mixedSpaceOfRealSpace y)) (Finset.mem_univ w)

/-- On the cone all coordinates are comparable to the `n`-th root of their product. -/
theorem cone_bounds : ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ y ∈ cone K, ∀ T, 0 < T →
    T ^ Fintype.card (InfinitePlace K) = ∏ w, y w → ∀ w, c * T ≤ y w ∧ y w ≤ B * T := by
  classical
  obtain ⟨B, hB0, hB⟩ := cone_bounded K
  refine ⟨(B ^ (Fintype.card (InfinitePlace K) - 1))⁻¹, B, by positivity, hB0,
    fun y hy T hT hTy w ↦ ?_⟩
  have h1 : T⁻¹ • y ∈ cone K := by
    refine ⟨fun w ↦ mul_pos (inv_pos.2 hT) (hy.1 w), ?_⟩
    rw [map_smul]
    exact fundamentalCone.smul_mem_of_mem hy.2 (inv_ne_zero hT.ne')
  have h2 : ∏ w, (T⁻¹ • y) w = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← hTy, ← mul_pow,
      inv_mul_cancel₀ hT.ne', one_pow]
  have h3 := hB _ h1 h2.le
  have h4 : ∀ w, y w = T * (T⁻¹ • y) w := by
    intro w; rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hT.ne']
  constructor
  · rw [h4 w, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hT.le
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)] at h2
    have h5 : ∏ v ∈ Finset.univ.erase w, (T⁻¹ • y) v ≤
        B ^ (Fintype.card (InfinitePlace K) - 1) := by
      refine (Finset.prod_le_prod₀ (fun v _ ↦ (h1.1 v).le) fun v _ ↦ h3 v).trans (le_of_eq ?_)
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
    rw [inv_le_iff_one_le_mul₀ (by positivity), ← h2]
    exact mul_le_mul_of_nonneg_left h5 (h1.1 w).le
  · rw [h4 w, mul_comm]
    exact mul_le_mul_of_nonneg_right (h3 w) hT.le

end QuinticSquares
