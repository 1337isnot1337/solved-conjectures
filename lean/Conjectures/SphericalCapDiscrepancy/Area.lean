import Conjectures.SphericalCapDiscrepancy.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The cap `|y - u|² ≤ 4 x` has area `x`

The surface measure of the unit sphere of `ℝ³`, normalised to total mass one, gives
the closed cap `C(u, x)` the mass `x`.
-/

namespace SphericalCapDiscrepancy

open Real Set MeasureTheory
open scoped ENNReal Pointwise

/-- The cone of height one over a polar cap, in cylindrical form. -/
def coneSet (k : ℝ) : Set (ℝ × ℂ) :=
  {q | √(q.1 ^ 2 + ‖q.2‖ ^ 2) ∈ Ioo (0 : ℝ) 1 ∧ k * √(q.1 ^ 2 + ‖q.2‖ ^ 2) ≤ q.1}

lemma measurableSet_coneSet (k : ℝ) : MeasurableSet (coneSet k) := by
  have m : Measurable fun q : ℝ × ℂ => √(q.1 ^ 2 + ‖q.2‖ ^ 2) := by fun_prop
  exact (m measurableSet_Ioo).inter (measurableSet_le (m.const_mul k) measurable_fst)

/-- The half plane of the pair `(z, ρ)`. -/
def meridian (k : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.2 ∧ √(p.1 ^ 2 + p.2 ^ 2) < 1 ∧ k * √(p.1 ^ 2 + p.2 ^ 2) ≤ p.1}

lemma measurableSet_meridian (k : ℝ) : MeasurableSet (meridian k) := by
  have m : Measurable fun p : ℝ × ℝ => √(p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  exact (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_lt m measurable_const).inter
      (measurableSet_le (m.const_mul k) measurable_fst))

/-- Integration of a radial function of the plane. -/
lemma lintegral_complex_radial (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w : ℂ, g ‖w‖ = ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (2 * π * ρ) * g ρ := by
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  have e : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal p.1 • g ‖Complex.polarCoord.symm p‖ = ENNReal.ofReal p.1 * g p.1 := by
    intro p hp
    rw [Complex.norm_polarCoord_symm, abs_of_pos (mem_prod.1 hp).1, smul_eq_mul]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) e,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) => ?_
  dsimp only
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    show π - -π = 2 * π by ring, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * π by positivity)]
  ring

lemma volume_coneSet {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    volume (coneSet (1 - 2 * x)) = ENNReal.ofReal (4 * π * x / 3) := by
  set k : ℝ := 1 - 2 * x with hk
  have k1 : -1 ≤ k := by rw [hk]; linarith [hx.2]
  have k2 : k ≤ 1 := by rw [hk]; linarith [hx.1]
  set F : ℝ × ℝ → ℝ≥0∞ := (meridian k).indicator fun p => ENNReal.ofReal (2 * π * p.2) with hF
  have mF : Measurable F :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (2 * π * p.2)).indicator
      (measurableSet_meridian k)
  have step1 : volume (coneSet k) = ∫⁻ p : ℝ × ℝ, F p := by
    rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_coneSet k),
      Measure.volume_eq_prod, lintegral_prod _ mF.aemeasurable]
    refine lintegral_congr fun z => ?_
    set g : ℝ → ℝ≥0∞ := {ρ : ℝ | √(z ^ 2 + ρ ^ 2) ∈ Ioo (0 : ℝ) 1
      ∧ k * √(z ^ 2 + ρ ^ 2) ≤ z}.indicator 1 with hg
    have m : Measurable fun ρ : ℝ => √(z ^ 2 + ρ ^ 2) := by fun_prop
    have mg : Measurable g := measurable_one.indicator
      ((m measurableSet_Ioo).inter (measurableSet_le (m.const_mul k) measurable_const))
    have e : volume (Prod.mk z ⁻¹' coneSet k) = ∫⁻ w : ℂ, g ‖w‖ := by
      rw [← lintegral_indicator_one (measurable_prodMk_left (measurableSet_coneSet k))]
      rfl
    rw [e, lintegral_complex_radial g mg, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun ρ => ?_
    by_cases hρ : 0 < ρ
    swap
    · rw [indicator_of_notMem (by exact hρ), hF, indicator_of_notMem]
      exact fun h => hρ h.1
    rw [indicator_of_mem (mem_Ioi.2 hρ)]
    have pos : 0 < √(z ^ 2 + ρ ^ 2) := sqrt_pos.2 (by positivity)
    by_cases h : √(z ^ 2 + ρ ^ 2) < 1 ∧ k * √(z ^ 2 + ρ ^ 2) ≤ z
    · rw [hg, indicator_of_mem (show ρ ∈ {ρ : ℝ | √(z ^ 2 + ρ ^ 2) ∈ Ioo (0 : ℝ) 1
          ∧ k * √(z ^ 2 + ρ ^ 2) ≤ z} from ⟨⟨pos, h.1⟩, h.2⟩), hF,
        indicator_of_mem (show (z, ρ) ∈ meridian k from ⟨hρ, h.1, h.2⟩), Pi.one_apply, mul_one]
    · rw [hg, indicator_of_notMem (fun c => h ⟨c.1.2, c.2⟩), hF,
        indicator_of_notMem (fun c => h c.2), mul_zero]
  set A : ℝ := arccos k with hA
  have A0 : 0 ≤ A := arccos_nonneg _
  have Aπ : A ≤ π := arccos_le_pi _
  set G : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (q.1 ^ 2) * ENNReal.ofReal (2 * π * sin q.2)
    with hG
  have polar : ∀ q ∈ polarCoord.target, ENNReal.ofReal q.1 • F (polarCoord.symm q)
      = (Ioo (0 : ℝ) 1 ×ˢ (Ioc 0 A ∩ Iio π)).indicator G q := by
    rintro ⟨r, θ⟩ hq
    rw [polarCoord_target] at hq
    obtain ⟨(r0 : 0 < r), θ1, θ2⟩ := mem_prod.1 hq
    have nr : √((r * cos θ) ^ 2 + (r * sin θ) ^ 2) = r := by
      rw [show (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 * (sin θ ^ 2 + cos θ ^ 2) by ring,
        sin_sq_add_cos_sq, mul_one, sqrt_sq r0.le]
    have iff : (r * cos θ, r * sin θ) ∈ meridian k ↔
        (r, θ) ∈ Ioo (0 : ℝ) 1 ×ˢ (Ioc 0 A ∩ Iio π) := by
      simp only [meridian, mem_ofPred_eq, nr, mem_prod, mem_inter_iff, mem_Ioo, mem_Ioc, mem_Iio]
      constructor
      · rintro ⟨s, r1, c⟩
        have s0 : 0 < sin θ := pos_of_mul_pos_right s r0.le
        have t0 : 0 < θ := by
          by_contra h
          exact absurd s0 (not_lt.2 (sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt h) θ1.le))
        have kc : k ≤ cos θ := le_of_mul_le_mul_left (by linarith) r0
        have := arccos_le_arccos kc
        rw [arccos_cos t0.le θ2.le] at this
        exact ⟨⟨r0, r1⟩, ⟨t0, this⟩, θ2⟩
      · rintro ⟨⟨-, r1⟩, ⟨t0, tA⟩, -⟩
        have kc : k ≤ cos θ := by
          have := cos_le_cos_of_nonneg_of_le_pi t0.le Aπ tA
          rwa [hA, cos_arccos k1 k2] at this
        refine ⟨mul_pos r0 (sin_pos_of_pos_of_lt_pi t0 θ2), r1, ?_⟩
        rw [mul_comm k r]
        exact mul_le_mul_of_nonneg_left kc r0.le
    rw [polarCoord_symm_apply]
    by_cases h : (r * cos θ, r * sin θ) ∈ meridian k
    · rw [hF, indicator_of_mem h, indicator_of_mem (iff.1 h), hG, smul_eq_mul]
      simp only
      rw [← ENNReal.ofReal_mul r0.le, ← ENNReal.ofReal_mul (sq_nonneg r)]
      congr 1
      ring
    · rw [hF, indicator_of_notMem h, indicator_of_notMem (fun c => h (iff.2 c)), smul_zero]
  have sub : Ioo (0 : ℝ) 1 ×ˢ (Ioc 0 A ∩ Iio π) ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ, hπ⟩
    rw [polarCoord_target]
    exact ⟨hr.1, lt_trans (by linarith [pi_pos]) hθ.1, hπ⟩
  have m : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (Ioc 0 A ∩ Iio π)) :=
    measurableSet_Ioo.prod (measurableSet_Ioc.inter measurableSet_Iio)
  have step2 : ∫⁻ p : ℝ × ℝ, F p = ∫⁻ q in Ioo (0 : ℝ) 1 ×ˢ (Ioc 0 A ∩ Iio π), G q := by
    rw [← lintegral_comp_polarCoord_symm F,
      setLIntegral_congr_fun polarCoord.open_target.measurableSet polar,
      setLIntegral_indicator m, inter_eq_left.2 sub]
  have angle : (Ioc 0 A ∩ Iio π : Set ℝ) =ᵐ[volume] Ioc 0 A := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · rw [sdiff_eq_bot_iff.2 inter_subset_left]
      exact measure_empty
    · refine measure_mono_null (fun θ h => ?_) (measure_singleton π)
      by_contra c
      exact h.2 ⟨h.1, lt_of_le_of_ne (h.1.2.trans Aπ) c⟩
  have radial : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (1 / 3) := by
    have i : IntegrableOn (fun r : ℝ => r ^ 2) (Ioc 0 1) :=
      (continuous_pow 2).integrableOn_Ioc
    rw [setLIntegral_congr Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun r => sq_nonneg r),
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  have angular : ∫⁻ θ in Ioc 0 A, ENNReal.ofReal (2 * π * sin θ)
      = ENNReal.ofReal (4 * π * x) := by
    have i : IntegrableOn (fun θ : ℝ => 2 * π * sin θ) (Ioc 0 A) :=
      (by fun_prop : Continuous fun θ : ℝ => 2 * π * sin θ).integrableOn_Ioc
    have pos : 0 ≤ᵐ[volume.restrict (Ioc 0 A)] fun θ => 2 * π * sin θ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact mul_nonneg (by positivity)
        (sin_nonneg_of_nonneg_of_le_pi hθ.1.le (hθ.2.trans Aπ))
    rw [← ofReal_integral_eq_lintegral_ofReal i pos, ← intervalIntegral.integral_of_le A0,
      intervalIntegral.integral_const_mul, integral_sin, cos_zero, hA, cos_arccos k1 k2, hk]
    congr 1
    ring
  rw [step1, step2, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_congr_set angle, hG]
  dsimp only
  rw [show ∀ μ ν : Measure ℝ, SFinite ν →
      ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (q.1 ^ 2) * ENNReal.ofReal (2 * π * sin q.2) ∂μ.prod ν
        = (∫⁻ r, ENNReal.ofReal (r ^ 2) ∂μ) * ∫⁻ θ, ENNReal.ofReal (2 * π * sin θ) ∂ν from
      fun μ ν _ => lintegral_prod_mul (f := fun r : ℝ => ENNReal.ofReal (r ^ 2))
        (g := fun θ : ℝ => ENNReal.ofReal (2 * π * sin θ)) (by fun_prop) (by fun_prop),
      radial, angular, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring
  infer_instance

/-- The cap about the south pole has mass `x` of the normalised surface measure. -/
lemma toSphere_cap_south {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (volume : Measure E3).toSphere {y : S2 | dist y south ^ 2 ≤ 4 * x}
      = ENNReal.ofReal x * (volume : Measure E3).toSphere univ := by
  have hm : MeasurableSet {y : S2 | dist y south ^ 2 ≤ 4 * x} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  set k : ℝ := 1 - 2 * x with hk
  have sval : (south : E3) = ptE 0 0 := pt_val le_rfl zero_le_one
  have dist_south : ∀ y : S2, dist y south ^ 2 = 2 + 2 * (y : E3) 2 := by
    intro y
    have ny : ‖(y : E3)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 y.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at ny
    simp only [Real.norm_eq_abs, sq_abs] at ny
    rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sval]
    simp [ptE, sq_abs]
    linear_combination ny
  set cone : Set E3 := {v | ‖v‖ ∈ Ioo (0 : ℝ) 1 ∧ k * ‖v‖ ≤ -v 2} with hcone
  have img : Ioo (0 : ℝ) 1 • ((↑) '' {y : S2 | dist y south ^ 2 ≤ 4 * x} : Set E3) = cone := by
    ext v
    constructor
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
      have nv : ‖r • (y : E3)‖ = r := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 y.2, mul_one, Real.norm_of_nonneg hr.1.le]
      change ‖r • (y : E3)‖ ∈ Ioo (0 : ℝ) 1 ∧ k * ‖r • (y : E3)‖ ≤ -(r • (y : E3)) 2
      rw [nv]
      refine ⟨hr, ?_⟩
      have h : dist y south ^ 2 ≤ 4 * x := hy
      rw [dist_south] at h
      have e : -(r • (y : E3)) 2 = r * -(y : E3) 2 := by simp
      rw [e, mul_comm k r]
      exact mul_le_mul_of_nonneg_left (by rw [hk]; linarith) hr.1.le
    · rintro ⟨hr, h⟩
      set r := ‖v‖ with hrv
      have r0 : r ≠ 0 := hr.1.ne'
      have mem : r⁻¹ • v ∈ Metric.sphere (0 : E3) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, hrv, norm_norm,
          inv_mul_cancel₀ (hrv ▸ r0)]
      refine ⟨r, hr, r⁻¹ • v, ⟨⟨_, mem⟩, ?_, rfl⟩, by simp [r0]⟩
      show dist (⟨_, mem⟩ : S2) south ^ 2 ≤ 4 * x
      rw [dist_south]
      have e : (r⁻¹ • v) 2 = r⁻¹ * v 2 := by simp
      have a : k ≤ -(r⁻¹ * v 2) := by
        rw [← mul_neg, inv_mul_eq_div, le_div_iff₀ hr.1]; exact h
      change 2 + 2 * (r⁻¹ • v) 2 ≤ 4 * x
      rw [e, hk] at *
      linarith
  -- the volume of the cone in cylindrical coordinates
  have vol : volume cone = volume (coneSet k) := by
    have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
    have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
    have h3 : MeasurePreserving (Prod.map (Neg.neg : ℝ → ℝ) Complex.measurableEquivPi.symm)
        volume volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      exact (Measure.measurePreserving_neg volume).prod
        (Complex.volume_preserving_equiv_pi.symm Complex.measurableEquivPi)
    have h := h3.comp (h2.comp h1)
    rw [← h.measure_preimage (measurableSet_coneSet k).nullMeasurableSet]
    congr 1
    ext v
    set w : ℂ := Complex.measurableEquivPi.symm (fun j : Fin 2 => v ((2 : Fin 3).succAbove j))
      with hw
    have ww : w = ⟨v 0, v 1⟩ := by
      apply Complex.ext <;> simp [hw, Complex.measurableEquivPi]; rfl
    have nn : √((-v 2) ^ 2 + ‖w‖ ^ 2) = ‖v‖ := by
      have a : ‖w‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
        rw [ww, Complex.sq_norm, Complex.normSq_mk]; ring
      have b : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
      rw [a, neg_sq, add_comm, ← b, sqrt_sq (norm_nonneg v)]
    change (‖v‖ ∈ Ioo (0 : ℝ) 1 ∧ k * ‖v‖ ≤ -v 2) ↔
      (√((-v 2) ^ 2 + ‖w‖ ^ 2) ∈ Ioo (0 : ℝ) 1 ∧ k * √((-v 2) ^ 2 + ‖w‖ ^ 2) ≤ -v 2)
    rw [nn]
  have d : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  rw [Measure.toSphere_apply' _ hm, img, vol, volume_coneSet hx, Measure.toSphere_apply_univ, d,
    EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    mul_left_comm, ← ENNReal.ofReal_mul hx.1]
  congr 2
  ring

/-- **The closed cap `C(u, x)` has normalised area `x`**, which is what makes `disc` the
cap discrepancy. -/
theorem toSphere_cap (u : S2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (volume : Measure E3).toSphere {y : S2 | dist y u ^ 2 ≤ 4 * x}
      = ENNReal.ofReal x * (volume : Measure E3).toSphere univ := by
  have hm : ∀ v : S2, MeasurableSet {y : S2 | dist y v ^ 2 ≤ 4 * x} := fun v =>
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have img : Ioo (0 : ℝ) 1 • ((↑) '' {y : S2 | dist y u ^ 2 ≤ 4 * x} : Set E3)
      = (frame u).symm ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' {y : S2 | dist y south ^ 2 ≤ 4 * x})) := by
    have key : ∀ y : S2, dist (act (frame u) y) u = dist y south := fun y => by
      have a := dist_act (frame u) y south
      rwa [act_south] at a
    ext v
    constructor
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
      set z := (act (frame u)).symm y with hz
      have ez : act (frame u) z = y := (act (frame u)).apply_symm_apply y
      refine ⟨r, hr, (z : E3), ⟨z, ?_, rfl⟩, ?_⟩
      · show dist z south ^ 2 ≤ 4 * x
        rw [← key, ez]; exact hy
      · show r • (z : E3) = (frame u).symm (r • (y : E3))
        rw [map_smul]; rfl
    · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, e⟩
      refine ⟨r, hr, (act (frame u) z : E3), ⟨act (frame u) z, ?_, rfl⟩, ?_⟩
      · show dist (act (frame u) z) u ^ 2 ≤ 4 * x
        rw [key]; exact hz
      · have := congrArg (frame u) e
        simp only [map_smul, LinearIsometryEquiv.apply_symm_apply] at this
        exact this
  rw [← toSphere_cap_south hx, Measure.toSphere_apply' _ (hm u),
    Measure.toSphere_apply' _ (hm south), img]
  congr 1
  exact (frame u).symm.measurePreserving.measure_preimage_emb
    (frame u).symm.toHomeomorph.measurableEmbedding _

end SphericalCapDiscrepancy
