import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Poisson summation over `ℤⁿ`
-/

namespace QuinticSquares

open MeasureTheory Set TopologicalSpace Real Complex

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι]

/-- An integral vector as a real vector. -/
def toR (k : ι → ℤ) : ι → ℝ := fun i ↦ (k i : ℝ)

/-- The character `exp(2πi m·x)`. -/
noncomputable def chr (m : ι → ℤ) (x : ι → ℝ) : ℂ :=
  cexp (2 * π * I * ∑ i, (m i : ℂ) * (x i : ℂ))

/-- The projection of `ℝⁿ` onto the torus. -/
def toTorus (x : ι → ℝ) : UnitAddTorus ι := fun i ↦ (x i : UnitAddCircle)

theorem continuous_toTorus : Continuous (toTorus (ι := ι)) :=
  continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp (continuous_apply i)

theorem isQuotientMap_toTorus : Topology.IsQuotientMap (toTorus (ι := ι)) := by
  have : IsOpenQuotientMap (Pi.map fun _ : ι ↦ ((↑) : ℝ → UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
  exact this.isQuotientMap

theorem toTorus_eq_iff {x y : ι → ℝ} :
    toTorus x = toTorus y ↔ ∀ i, ∃ n : ℤ, x i = y i + n := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  change ((x i : ℝ) : UnitAddCircle) = (y i : UnitAddCircle) ↔ _
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine exists_congr fun n ↦ ?_
  rw [zsmul_one]
  constructor <;> intro h <;> linarith

theorem mFourier_toTorus (m : ι → ℤ) (x : ι → ℝ) :
    UnitAddTorus.mFourier m (toTorus x) = chr m x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, toTorus, fourier_coe_apply, chr]
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; ring

theorem chr_add_int (m k : ι → ℤ) (x : ι → ℝ) : chr m (x + toR k) = chr m x := by
  rw [← mFourier_toTorus, ← mFourier_toTorus]
  congr 1
  ext i
  exact (toTorus_eq_iff.2 fun i ↦ ⟨k i, rfl⟩ : toTorus (x + toR k) = toTorus x) ▸ rfl

theorem norm_chr (m : ι → ℤ) (x : ι → ℝ) : ‖chr m x‖ = 1 := by
  rw [chr, show (2 * π * I * ∑ i, (m i : ℂ) * (x i : ℂ)) =
    ((2 * π * ∑ i, (m i : ℝ) * x i : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_chr (m : ι → ℤ) : Continuous (chr m) := by
  unfold chr; fun_prop

/-- The unit cube `(0,1]ⁿ`. -/
def cube (k : ι → ℤ) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc (k i : ℝ) (k i + 1)}

theorem measurableSet_cube (k : ι → ℤ) : MeasurableSet (cube k) := by
  have : cube k = Set.pi univ fun i ↦ Ioc (k i : ℝ) (k i + 1) := by ext; simp [cube]
  rw [this]
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_Ioc

theorem iUnion_cube : ⋃ k : ι → ℤ, cube k = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  refine ⟨fun i ↦ ⌈x i⌉ - 1, fun i ↦ ?_⟩
  have h1 := Int.ceil_lt_add_one (x i)
  have h2 := Int.le_ceil (x i)
  constructor <;> push_cast <;> linarith

theorem disjoint_cube : Pairwise (Function.onFun Disjoint (cube (ι := ι))) := by
  intro k l hkl
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hy
  apply hkl
  ext i
  have h1 := hx i
  have h2 := hy i
  have h3 : (k i : ℝ) < l i + 1 := h1.1.trans_le h2.2
  have h4 : (l i : ℝ) < k i + 1 := h2.1.trans_le h1.2
  have h5 : k i < l i + 1 := by exact_mod_cast h3
  have h6 : l i < k i + 1 := by exact_mod_cast h4
  omega

theorem integral_cube_shift (f : (ι → ℝ) → ℂ) (k : ι → ℤ) :
    ∫ x in cube 0, f (x + toR k) = ∫ x in cube k, f x := by
  have h := (measurePreserving_add_right (volume : Measure (ι → ℝ)) (toR k)
    ).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (toR k)).measurableEmbedding f (cube k)
  rw [← h]
  congr 2
  ext x
  simp only [cube, mem_ofPred_eq, mem_preimage, Pi.add_apply, toR, Pi.zero_apply, Int.cast_zero,
    mem_Ioc]
  refine forall_congr' fun i ↦ ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Unfolding an integral over the unit cube. -/
theorem integral_cube_tsum (f : C(ι → ℝ, ℂ)) (hint : Integrable f)
    (hf : Summable fun k : ι → ℤ ↦
      ‖(f.comp (ContinuousMap.addRight (toR k))).restrict (Icc (0 : ι → ℝ) 1)‖)
    (m : ι → ℤ) :
    ∫ x in cube 0, chr (-m) x * ∑' k : ι → ℤ, f (x + toR k) = ∫ x, chr (-m) x * f x := by
  have hsub : cube (0 : ι → ℤ) ⊆ Icc (0 : ι → ℝ) 1 := by
    intro x hx
    constructor <;> intro i <;> have := hx i <;> simp at this ⊢ <;> linarith [this.1, this.2]
  have hvol : volume (cube (0 : ι → ℤ)) ≠ ⊤ :=
    ((measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top).ne
  have hprod : Integrable fun x ↦ chr (-m) x * f x :=
    hint.bdd_mul (c := 1) (continuous_chr _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (norm_chr _ x).le)
  have h1 : ∀ k, IntegrableOn (fun x ↦ chr (-m) x * f (x + toR k)) (cube 0) := by
    intro k
    have h2 : Integrable fun x ↦ chr (-m) x * f (x + toR k) :=
      (hint.comp_add_right (toR k)).bdd_mul (c := 1) (continuous_chr _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ (norm_chr _ x).le)
    exact h2.integrableOn
  have h2 : HasSum (fun k ↦ ∫ x in cube 0, chr (-m) x * f (x + toR k))
      (∫ x in cube 0, ∑' k, chr (-m) x * f (x + toR k)) := by
    refine hasSum_integral_of_summable_integral_norm h1 ?_
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun x ↦ norm_nonneg _) (fun k ↦ ?_)
      (hf.mul_right (volume.real (cube (0 : ι → ℤ))))
    have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cube (0 : ι → ℤ))
      (f := fun x ↦ ‖chr (-m) x * f (x + toR k)‖) hvol.lt_top (fun x hx ↦ by
        rw [norm_norm, norm_mul, norm_chr, one_mul]
        exact ((f.comp (ContinuousMap.addRight (toR k))).restrict
          (Icc (0 : ι → ℝ) 1)).norm_coe_le_norm ⟨x, hsub hx⟩)
    exact (le_abs_self _).trans h3
  have h3 : ∀ k, ∫ x in cube 0, chr (-m) x * f (x + toR k) = ∫ x in cube k, chr (-m) x * f x := by
    intro k
    rw [← integral_cube_shift (fun x ↦ chr (-m) x * f x) k]
    simp_rw [chr_add_int]
  have h4 := hasSum_integral_iUnion (f := fun x ↦ chr (-m) x * f x) (μ := volume)
    (measurableSet_cube (ι := ι)) disjoint_cube hprod.integrableOn
  rw [iUnion_cube, setIntegral_univ] at h4
  simp_rw [h3] at h2
  rw [h4.unique h2]
  simp_rw [tsum_mul_left]

/-- Poisson summation over `ℤⁿ`. -/
theorem tsum_eq_tsum_integral (f : C(ι → ℝ, ℂ)) (hint : Integrable f)
    (hf : ∀ K : Compacts (ι → ℝ), Summable fun k : ι → ℤ ↦
      ‖(f.comp (ContinuousMap.addRight (toR k))).restrict K‖)
    (hs : Summable fun m : ι → ℤ ↦ ∫ x, chr (-m) x * f x) (x : ι → ℝ) :
    ∑' k : ι → ℤ, f (x + toR k) = ∑' m : ι → ℤ, (∫ y, chr (-m) y * f y) * chr m x := by
  have hsum := ContinuousMap.summable_of_locally_summable_norm hf
  let F : C(ι → ℝ, ℂ) := ∑' k : ι → ℤ, f.comp (ContinuousMap.addRight (toR k))
  have hF : ∀ x, F x = ∑' k : ι → ℤ, f (x + toR k) := by
    intro x
    simp only [F]
    rw [← ContinuousMap.tsum_apply hsum]; rfl
  have hper : ∀ x (l : ι → ℤ), F (x + toR l) = F x := by
    intro x l
    rw [hF, hF, ← (Equiv.addLeft l).tsum_eq (fun k ↦ f (x + toR k))]
    refine tsum_congr fun k ↦ ?_
    congr 1
    ext i
    simp [toR, add_assoc]
  have hlift : ∀ x y, toTorus x = toTorus y → F x = F y := by
    intro x y hxy
    choose l hl using toTorus_eq_iff.1 hxy
    rw [← hper y l]
    congr 1
    ext i
    exact hl i
  have hq : Topology.IsQuotientMap (⟨toTorus, continuous_toTorus⟩ : C(ι → ℝ, UnitAddTorus ι)) :=
    isQuotientMap_toTorus
  obtain ⟨g, hg⟩ : ∃ g : C(UnitAddTorus ι, ℂ), ∀ x, g (toTorus x) = F x :=
    ⟨hq.lift F (fun x y h ↦ hlift x y h), fun x ↦ congrArg (fun φ : C(ι → ℝ, ℂ) ↦ φ x)
      (Topology.IsQuotientMap.lift_comp hq F (fun x y h ↦ hlift x y h))⟩
  have hc : ∀ m, UnitAddTorus.mFourierCoeff g m = ∫ y, chr (-m) y * f y := by
    intro m
    rw [UnitAddTorus.mFourierCoeff_eq_integral g m 0, ← integral_cube_tsum f hint
      (hf ⟨_, isCompact_Icc⟩) m]
    have : {x : ι → ℝ | ∀ i, x i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} = cube 0 := by
      simp [cube]
    rw [this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change UnitAddTorus.mFourier (-m) (toTorus x) • g (toTorus x) = _
    rw [mFourier_toTorus, hg, hF, smul_eq_mul]
  have h1 := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := g)
    (by rw [funext hc]; exact hs) (toTorus x)
  rw [hg, hF] at h1
  rw [← h1.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [hc, mFourier_toTorus, smul_eq_mul]

end QuinticSquares
