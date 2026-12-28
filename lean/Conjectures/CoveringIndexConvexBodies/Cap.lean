import Conjectures.CoveringIndexConvexBodies.Bodies
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The measure of a spherical cap

The normalized surface measure of a closed cap of angular radius `θ` on the unit sphere of
`ℝ ^ (k + 2)` is `(∫ t in 0..θ, sin t ^ k) / (∫ t in 0..π, sin t ^ k)`.
-/

open Set MeasureTheory Metric Module
open scoped Real Pointwise

namespace CoveringIndexConvexBodies

/-- The planar region that describes the cone over a cap in the coordinates `t = ⟪x, u⟫` and
`r = ‖x - t • u‖`. -/
def region (θ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1 ∧
    Real.cos θ * √(p.1 ^ 2 + p.2 ^ 2) ≤ p.1}

/-- The part of the open unit ball without its centre that lies over the cap with centre `u` and
angular radius `θ`. -/
def sector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (θ : ℝ) : Set E :=
  {x | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ Real.cos θ * ‖x‖ ≤ inner ℝ x u}

lemma measurableSet_region (θ : ℝ) : MeasurableSet (region θ) := by
  have h : Measurable fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := by fun_prop
  exact (measurableSet_lt measurable_const h).inter
    ((measurableSet_lt h measurable_const).inter
      (measurableSet_le (measurable_const.mul h.sqrt) measurable_fst))

lemma region_subset (θ : ℝ) : region θ ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 := by
  rintro ⟨t, r⟩ ⟨-, h, -⟩
  dsimp only at h
  exact ⟨abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg r])),
    abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg t]))⟩

/-- The integral in polar coordinates. -/
lemma integral_region (k : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    ∫ r in Ioi (0 : ℝ), r ^ k • volume.real {t | (t, r) ∈ region θ} =
      (∫ ρ in Ioi (0 : ℝ), (Iio (1 : ℝ)).indicator (fun ρ => ρ ^ (k + 1)) ρ) *
        ∫ α in 0..θ, Real.sin α ^ k := by
  let f : ℝ × ℝ → ℝ := (region θ ∩ {p | 0 < p.2}).indicator fun p => p.2 ^ k
  have hmeas : MeasurableSet (region θ ∩ {p : ℝ × ℝ | 0 < p.2}) :=
    (measurableSet_region θ).inter (measurableSet_lt measurable_const measurable_snd)
  have hf : Integrable f (volume.prod volume) := by
    refine (integrable_indicator_iff hmeas).2 (IntegrableOn.of_bound ?_ (by fun_prop) 1 ?_)
    · refine lt_of_le_of_lt (measure_mono (inter_subset_left.trans (region_subset θ))) ?_
      rw [Measure.prod_prod]
      simp [ENNReal.mul_lt_top_iff]
    · refine (ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun p hp => ?_)
      have h1 := (region_subset θ hp.1).2
      have h2 : 0 < p.2 := hp.2
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ h2.le h1.2
  have h1 : ∫ r in Ioi (0 : ℝ), r ^ k • volume.real {t | (t, r) ∈ region θ} = ∫ p, f p := by
    rw [Measure.volume_eq_prod, integral_prod_symm f hf, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    dsimp only
    by_cases hr : 0 < r
    · rw [indicator_of_mem (mem_Ioi.2 hr)]
      have h2 : (fun t => f (t, r)) = {t | (t, r) ∈ region θ}.indicator fun _ => r ^ k := by
        funext t
        by_cases ht : (t, r) ∈ region θ
        · rw [indicator_of_mem (show t ∈ {t | (t, r) ∈ region θ} from ht)]
          exact indicator_of_mem
            (show (t, r) ∈ region θ ∩ {p : ℝ × ℝ | 0 < p.2} from ⟨ht, hr⟩) _
        · rw [indicator_of_notMem (show t ∉ {t | (t, r) ∈ region θ} from ht)]
          exact indicator_of_notMem (fun h => ht h.1) _
      have h3 : MeasurableSet {t | (t, r) ∈ region θ} :=
        measurable_prodMk_right (measurableSet_region θ)
      rw [h2, integral_indicator_const _ h3]
      simp only [smul_eq_mul]
      ring
    · rw [indicator_of_notMem (by simpa using hr)]
      have h2 : (fun t => f (t, r)) = 0 := by
        funext t
        exact indicator_of_notMem (fun h => hr h.2) _
      rw [h2]
      simp
  rw [h1, ← integral_comp_polarCoord_symm f, intervalIntegral.integral_of_le h0]
  have h3 : ∫ α in Ioc 0 θ, Real.sin α ^ k =
      ∫ α in Ioo (-π) π, (Ioc 0 θ).indicator (fun α => Real.sin α ^ k) α := by
    rw [setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_set ?_
    have h4 : (Ioo (-π) π ∩ Ioc 0 θ : Set ℝ) =ᵐ[volume] (Ioc (-π) π ∩ Ioc 0 θ : Set ℝ) :=
      Ioo_ae_eq_Ioc.inter Filter.EventuallyEq.rfl
    rw [inter_eq_right.2 (Ioc_subset_Ioc (by linarith [Real.pi_pos]) hπ)] at h4
    exact h4.symm
  rw [h3, ← setIntegral_prod_mul, ← Measure.volume_eq_prod]
  refine setIntegral_congr_fun polarCoord.open_target.measurableSet ?_
  rintro ⟨ρ, α⟩ ⟨hρ, hα⟩
  have hρ' : 0 < ρ := hρ
  have hα' : -π < α ∧ α < π := hα
  have hsq : (ρ * Real.cos α) ^ 2 + (ρ * Real.sin α) ^ 2 = ρ ^ 2 := by
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq α
  have hsin : 0 < ρ * Real.sin α ↔ 0 < α := by
    rw [mul_pos_iff_of_pos_left hρ']
    constructor
    · intro h
      by_contra h'
      exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h') hα'.1.le) (not_le.2 h)
    · exact fun h => Real.sin_pos_of_pos_of_lt_pi h hα'.2
  have hmem : (ρ * Real.cos α, ρ * Real.sin α) ∈ region θ ∩ {p : ℝ × ℝ | 0 < p.2} ↔
      ρ ∈ Iio (1 : ℝ) ∧ α ∈ Ioc 0 θ := by
    simp only [region, mem_inter_iff, mem_ofPred_eq, hsq, Real.sqrt_sq hρ'.le, hsin, mem_Iio,
      mem_Ioc]
    constructor
    · rintro ⟨⟨-, h2, h3⟩, h4⟩
      refine ⟨by nlinarith, h4, ?_⟩
      rw [mul_comm] at h3
      exact (Real.strictAntiOn_cos.le_iff_ge ⟨h0, hπ⟩ ⟨h4.le, hα'.2.le⟩).1
        (le_of_mul_le_mul_left h3 hρ')
    · rintro ⟨h2, h4, h5⟩
      refine ⟨⟨by positivity, by nlinarith, ?_⟩, h4⟩
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi h4.le hπ h5) hρ'.le
  change ρ • f (ρ * Real.cos α, ρ * Real.sin α) =
    (Iio (1 : ℝ)).indicator (fun ρ => ρ ^ (k + 1)) ρ *
      (Ioc 0 θ).indicator (fun α => Real.sin α ^ k) α
  by_cases h : ρ ∈ Iio (1 : ℝ) ∧ α ∈ Ioc 0 θ
  · rw [indicator_of_mem h.1, indicator_of_mem h.2]
    simp only [f]
    rw [indicator_of_mem (hmem.2 h), smul_eq_mul]
    ring
  · simp only [f]
    rw [indicator_of_notMem (fun h' => h (hmem.1 h')), smul_zero]
    rcases not_and_or.1 h with h' | h'
    · rw [indicator_of_notMem h', zero_mul]
    · rw [indicator_of_notMem h', mul_zero]

/-- A linear isometry between `ℝ × ℝ ^ (k + 1)` and `ℝ ^ (k + 2)` that takes the first unit
vector to `u`. -/
lemma exists_isometry {k : ℕ} {u : Euc (k + 2)} (hu : ‖u‖ = 1) :
    ∃ T : WithLp 2 (ℝ × Euc (k + 1)) ≃ₗᵢ[ℝ] Euc (k + 2), T (WithLp.toLp 2 (1, 0)) = u := by
  let T : WithLp 2 (ℝ × Euc (k + 1)) ≃ₗᵢ[ℝ] Euc (k + 2) :=
    (stdOrthonormalBasis ℝ _).equiv (stdOrthonormalBasis ℝ _) (finCongr (by
      rw [(WithLp.linearEquiv 2 ℝ (ℝ × Euc (k + 1))).finrank_eq, finrank_prod, finrank_self,
        finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      ring))
  have h1 : ‖T (WithLp.toLp 2 (1, 0))‖ = ‖u‖ := by
    rw [T.norm_map, hu, WithLp.prod_norm_eq_of_L2]
    simp
  exact ⟨T.trans (Submodule.reflection _), Submodule.reflection_sub h1⟩

/-- The volume of a sector is a constant multiple of `∫ t in 0..θ, sin t ^ k`. -/
lemma volume_sector (k : ℕ) : ∃ c : ℝ, ∀ (u : Euc (k + 2)), ‖u‖ = 1 → ∀ θ : ℝ, 0 ≤ θ → θ ≤ π →
    volume.real (sector u θ) = c * ∫ α in 0..θ, Real.sin α ^ k := by
  refine ⟨(k + 1 : ℕ) * (volume.real (ball (0 : Euc (k + 1)) 1) *
    ∫ ρ in Ioi (0 : ℝ), (Iio (1 : ℝ)).indicator (fun ρ => ρ ^ (k + 1)) ρ), fun u hu θ h0 hπ => ?_⟩
  obtain ⟨T, hT⟩ := exists_isometry hu
  have hmp := T.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (Euc (k + 1)))
  have hnorm : ∀ p : ℝ × Euc (k + 1), ‖T (WithLp.toLp 2 p)‖ = √(p.1 ^ 2 + ‖p.2‖ ^ 2) := by
    intro p
    rw [T.norm_map, WithLp.prod_norm_eq_of_L2]
    simp
  have hinner : ∀ p : ℝ × Euc (k + 1), inner ℝ (T (WithLp.toLp 2 p)) u = p.1 := by
    intro p
    rw [← hT, T.inner_map_map, WithLp.prod_inner_apply]
    simp
  have hpre : (T ∘ WithLp.toLp 2) ⁻¹' sector u θ =
      {p : ℝ × Euc (k + 1) | (p.1, ‖p.2‖) ∈ region θ} := by
    ext p
    simp only [mem_preimage, sector, region, mem_ofPred_eq, Function.comp_apply, hnorm, hinner,
      Real.sqrt_pos, Real.sqrt_lt' one_pos, one_pow]
  have hms : MeasurableSet (sector u θ) := by
    have h : Measurable fun x : Euc (k + 2) => (inner ℝ x u : ℝ) := by fun_prop
    exact (measurableSet_lt measurable_const measurable_norm).inter
      ((measurableSet_lt measurable_norm measurable_const).inter
        (measurableSet_le (measurable_const.mul measurable_norm) h))
  have hmr : MeasurableSet {p : ℝ × Euc (k + 1) | (p.1, ‖p.2‖) ∈ region θ} :=
    (show Measurable fun p : ℝ × Euc (k + 1) => (p.1, ‖p.2‖) by fun_prop) (measurableSet_region θ)
  have h1 : volume.real (sector u θ) =
      ∫ y : Euc (k + 1), volume.real {t : ℝ | (t, ‖y‖) ∈ region θ} := by
    rw [measureReal_def, ← hmp.measure_preimage hms.nullMeasurableSet, hpre,
      Measure.volume_eq_prod, Measure.prod_apply_symm hmr]
    refine (integral_toReal ?_ ?_).symm
    · exact (measurable_measure_prodMk_right hmr).aemeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      refine lt_of_le_of_lt (measure_mono (t := Icc (-1 : ℝ) 1) fun t ht => ?_) (by simp)
      exact (region_subset θ (show (t, ‖y‖) ∈ region θ from ht)).1
  rw [h1, integral_fun_norm_addHaar volume fun r => volume.real {t : ℝ | (t, r) ∈ region θ},
    finrank_euclideanSpace_fin, Nat.add_sub_cancel, integral_region k h0 hπ]
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring

/-! ### The normalized surface measure -/

/-- The normalized surface measure on the unit sphere of `ℝ ^ d`. -/
noncomputable def sphMeasure (d : ℕ) : Measure (sphere (0 : Euc d) 1) :=
  ((volume : Measure (Euc d)).toSphere univ)⁻¹ • (volume : Measure (Euc d)).toSphere

/-- The closed cap with centre `u` and angular radius `θ`. -/
def cap {d : ℕ} (u : Euc d) (θ : ℝ) : Set (sphere (0 : Euc d) 1) :=
  {x | InnerProductGeometry.angle (x : Euc d) u ≤ θ}

/-- `Ω(θ)`, the normalized surface measure of a cap of angular radius `θ` in `S ^ (d - 1)`. See
`sphMeasure_cap`. -/
noncomputable def capSize (d : ℕ) (θ : ℝ) : ℝ :=
  (∫ t in 0..θ, Real.sin t ^ (d - 2)) / ∫ t in 0..π, Real.sin t ^ (d - 2)

instance (k : ℕ) : IsProbabilityMeasure (sphMeasure (k + 2)) :=
  ⟨by
    rw [sphMeasure, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel
      (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)⟩

lemma measurableSet_cap {d : ℕ} (u : Euc d) (θ : ℝ) : MeasurableSet (cap u θ) := by
  refine measurableSet_le ?_ measurable_const
  unfold InnerProductGeometry.angle
  fun_prop

lemma angle_le_iff {d : ℕ} {x u : Euc d} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) {θ : ℝ} (h0 : 0 ≤ θ)
    (hπ : θ ≤ π) : InnerProductGeometry.angle x u ≤ θ ↔ Real.cos θ ≤ inner ℝ x u := by
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm x u, hx, hu, mul_one, mul_one,
    Real.strictAntiOn_cos.le_iff_ge ⟨h0, hπ⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩]

lemma Ioo_smul_cap {d : ℕ} {u : Euc d} (hu : ‖u‖ = 1) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    Ioo (0 : ℝ) 1 • ((↑) '' cap u θ : Set (Euc d)) = sector u θ := by
  ext x
  rw [mem_smul]
  constructor
  · rintro ⟨a, ha, _, ⟨y, hy, rfl⟩, rfl⟩
    have hy1 : ‖(y : Euc d)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    have h1 := (angle_le_iff hy1 hu h0 hπ).1 hy
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_smul, hy1, Real.norm_of_nonneg ha.1.le]; linarith [ha.1]
    · rw [norm_smul, hy1, Real.norm_of_nonneg ha.1.le]; linarith [ha.2]
    · rw [norm_smul, hy1, Real.norm_of_nonneg ha.1.le, real_inner_smul_left]
      nlinarith [ha.1]
  · rintro ⟨h1, h2, h3⟩
    have hy1 : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne']
    refine ⟨‖x‖, ⟨h1, h2⟩, ‖x‖⁻¹ • x, ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 hy1⟩, ?_, rfl⟩, ?_⟩
    · refine (angle_le_iff hy1 hu h0 hπ).2 ?_
      rw [real_inner_smul_left, le_inv_mul_iff₀ h1]
      linarith
    · rw [smul_smul, mul_inv_cancel₀ h1.ne', one_smul]

lemma integral_sin_pos (k : ℕ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ π) :
    0 < ∫ t in 0..θ, Real.sin t ^ k := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((Real.continuous_sin.pow k).intervalIntegrable _ _) (fun t ht => ?_) h0
  exact pow_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_le hπ)) k

/-- The normalized surface measure of a cap. -/
theorem sphMeasure_cap {k : ℕ} {u : Euc (k + 2)} (hu : ‖u‖ = 1) {θ : ℝ} (h0 : 0 ≤ θ)
    (hπ : θ ≤ π) : (sphMeasure (k + 2)).real (cap u θ) = capSize (k + 2) θ := by
  obtain ⟨c, hc⟩ := volume_sector k
  have h1 : ∀ θ : ℝ, 0 ≤ θ → θ ≤ π → (volume : Measure (Euc (k + 2))).toSphere.real (cap u θ) =
      (k + 2 : ℕ) * (c * ∫ α in 0..θ, Real.sin α ^ k) := by
    intro θ h0 hπ
    rw [← hc u hu θ h0 hπ, measureReal_def, Measure.toSphere_apply' _ (measurableSet_cap u θ),
      Ioo_smul_cap hu h0 hπ, ENNReal.toReal_mul, finrank_euclideanSpace_fin,
      ENNReal.toReal_natCast]
    rfl
  have h2 : cap u π = univ := eq_univ_of_forall fun x => InnerProductGeometry.angle_le_pi _ _
  have h3 := h1 π Real.pi_pos.le le_rfl
  rw [h2] at h3
  have h4 : (volume : Measure (Euc (k + 2))).toSphere.real univ ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)).ne'
  have h5 := (integral_sin_pos k Real.pi_pos le_rfl).ne'
  rw [measureReal_def, sphMeasure, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, h1 θ h0 hπ, h3, capSize,
    Nat.add_sub_cancel]
  rw [h3] at h4
  have h6 : c ≠ 0 := by
    rintro rfl
    simp at h4
  have h7 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

end CoveringIndexConvexBodies
