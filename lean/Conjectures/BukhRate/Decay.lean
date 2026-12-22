import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.BukhRate.Sample
import Conjectures.BukhRate.Turn

/-!
# Decay of the averaged autocorrelation near a large sphere

If the autocorrelation of a random field vanishes on a large sphere about the origin, then its
average over any fixed translate of this sphere is small. The estimate is uniform over all fields.
-/

noncomputable section

open Filter Topology MeasureTheory

namespace BukhRate

variable {d : ℕ}

namespace IsField

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {X : Eu d → Ω → ℝ} {φ : Eu d → ℝ} {a : ℝ}

theorem abs_le_one (hX : IsField ν X φ a) (z : Eu d) : |φ z| ≤ 1 := by
  have := hX.prob
  have h := hX.cov 0 z
  rw [sub_zero] at h
  rw [← h, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun ω => ?_)).trans (by simp)
  rw [Real.norm_of_nonneg (mul_nonneg (hX.nonneg _ _) (hX.nonneg _ _))]
  exact (mul_le_of_le_one_left (hX.nonneg _ _) (hX.le_one _ _)).trans (hX.le_one _ _)

theorem corr_nonneg (hX : IsField ν X φ a) (z : Eu d) : 0 ≤ φ z := by
  have h := hX.cov 0 z
  rw [sub_zero] at h
  rw [← h]
  exact integral_nonneg fun ω => mul_nonneg (hX.nonneg _ _) (hX.nonneg _ _)

end IsField

/-- The square of an average is at most the average of the squares. -/
theorem sq_integral_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : Ω → ℝ) (hf : Integrable f ν) (hf2 : Integrable (fun ω => f ω ^ 2) ν) :
    (∫ ω, f ω ∂ν) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂ν := by
  set c := ∫ ω, f ω ∂ν with hc
  have h : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂ν := integral_nonneg fun ω => sq_nonneg _
  have h2 : ∫ ω, (f ω - c) ^ 2 ∂ν = (∫ ω, f ω ^ 2 ∂ν) - 2 * c * c + c ^ 2 := by
    have h3 : (fun ω => (f ω - c) ^ 2) = fun ω => (f ω ^ 2 - 2 * c * f ω) + c ^ 2 := by
      funext ω; ring
    have h4 : Integrable (fun ω => 2 * c * f ω) ν := hf.const_mul _
    have h5 : Integrable (fun ω => f ω ^ 2 - 2 * c * f ω) ν := hf2.sub h4
    rw [h3, integral_add h5 (integrable_const _), integral_sub hf2 h4, integral_const_mul, ← hc]
    simp
  nlinarith

/-- Bounded measurable functions are integrable for a finite measure. -/
theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (.of_forall h)

theorem abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy

namespace IsField

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {X : Eu d → Ω → ℝ} {φ : Eu d → ℝ} {a : ℝ}

theorem abs_field_le (hX : IsField ν X φ a) (x : Eu d) (ω : Ω) : |X x ω| ≤ 1 := by
  rw [abs_of_nonneg (hX.nonneg _ _)]
  exact hX.le_one _ _

theorem measurable_at (hX : IsField ν X φ a) (x : Eu d) : Measurable fun ω => X x ω :=
  hX.meas.comp measurable_prodMk_left

theorem integrable_mul (hX : IsField ν X φ a) (x y : Eu d) :
    Integrable (fun ω => X x ω * X y ω) ν := by
  have := hX.prob
  exact integrable_of_abs_le ν ((hX.measurable_at x).mul (hX.measurable_at y)) 1 fun ω =>
    abs_mul_le_one (hX.abs_field_le _ _) (hX.abs_field_le _ _)

/-- Covariance of two increments. -/
theorem integral_increment (hX : IsField ν X φ a) (u v u' v' : Eu d) :
    ∫ ω, (X u ω - X v ω) * (X u' ω - X v' ω) ∂ν =
      φ (u' - u) - φ (v' - u) - (φ (u' - v) - φ (v' - v)) := by
  have h1 : (fun ω => (X u ω - X v ω) * (X u' ω - X v' ω)) = fun ω =>
      (X u ω * X u' ω - X u ω * X v' ω) - (X v ω * X u' ω - X v ω * X v' ω) := by
    funext ω; ring
  have i1 : Integrable (fun ω => X u ω * X u' ω - X u ω * X v' ω) ν :=
    (hX.integrable_mul _ _).sub (hX.integrable_mul _ _)
  have i2 : Integrable (fun ω => X v ω * X u' ω - X v ω * X v' ω) ν :=
    (hX.integrable_mul _ _).sub (hX.integrable_mul _ _)
  rw [h1, integral_sub i1 i2, integral_sub (hX.integrable_mul _ _) (hX.integrable_mul _ _),
    integral_sub (hX.integrable_mul _ _) (hX.integrable_mul _ _), hX.cov, hX.cov, hX.cov, hX.cov]

/-- Cauchy–Schwarz for an averaged increment of the autocorrelation along a path. -/
theorem sq_average_le (hX : IsField ν X φ a) (z : ℝ → Eu d) (hz : Continuous z) (J : Eu d) :
    (∫ θ, (φ (z θ + J) - φ (z θ)) ∂arc) ^ 2 ≤
      ∫ r, (φ (z r.1 - z r.2) - φ (z r.1 - z r.2 - J) -
        (φ (z r.1 - z r.2 + J) - φ (z r.1 - z r.2))) ∂arc.prod arc := by
  have := hX.prob
  let Y : ℝ → Ω → ℝ := fun θ ω => X (z θ + J) ω - X (z θ) ω
  have hYm : Measurable fun r : ℝ × Ω => Y r.1 r.2 := by
    have h1 : Measurable fun r : ℝ × Ω => (z r.1 + J, r.2) :=
      (((hz.measurable.comp measurable_fst).add_const J)).prodMk measurable_snd
    have h2 : Measurable fun r : ℝ × Ω => (z r.1, r.2) :=
      (hz.measurable.comp measurable_fst).prodMk measurable_snd
    exact (hX.meas.comp h1).sub (hX.meas.comp h2)
  have hY1 (θ : ℝ) (ω : Ω) : |Y θ ω| ≤ 1 := by
    rw [abs_le]
    constructor <;>
    linarith [hX.nonneg (z θ + J) ω, hX.le_one (z θ + J) ω, hX.nonneg (z θ) ω, hX.le_one (z θ) ω]
  let g : Ω → ℝ := fun ω => ∫ θ, Y θ ω ∂arc
  have hgm : Measurable g := (hYm.stronglyMeasurable.integral_prod_left' (μ := arc)).measurable
  have hg1 (ω : Ω) : |g ω| ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := arc) (f := fun θ => Y θ ω) (C := 1)
      (.of_forall fun θ => hY1 θ ω)
    simpa using h
  have hI : ∫ θ, (φ (z θ + J) - φ (z θ)) ∂arc = ∫ ω, X 0 ω * g ω ∂ν := by
    have h1 (θ : ℝ) : φ (z θ + J) - φ (z θ) = ∫ ω, X 0 ω * Y θ ω ∂ν := by
      have h2 := hX.cov 0 (z θ + J)
      have h3 := hX.cov 0 (z θ)
      rw [sub_zero] at h2 h3
      rw [← h2, ← h3, ← integral_sub (hX.integrable_mul _ _) (hX.integrable_mul _ _)]
      simp only [Y, mul_sub]
    have h4 : Integrable (Function.uncurry fun (θ : ℝ) (ω : Ω) => X 0 ω * Y θ ω) (arc.prod ν) :=
      integrable_of_abs_le _ (((hX.measurable_at 0).comp measurable_snd).mul hYm) 1 fun r =>
        abs_mul_le_one (hX.abs_field_le _ _) (hY1 _ _)
    simp only [h1]
    rw [integral_integral_swap h4]
    simp only [g, integral_const_mul]
  have hm : Measurable fun ω => X 0 ω * g ω := (hX.measurable_at 0).mul hgm
  have hb (ω : Ω) : |X 0 ω * g ω| ≤ 1 := abs_mul_le_one (hX.abs_field_le _ _) (hg1 _)
  have hb2 (ω : Ω) : |(X 0 ω * g ω) ^ 2| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hb ω)
  have hg2 (ω : Ω) : |g ω ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hg1 ω)
  have hsq : (∫ ω, X 0 ω * g ω ∂ν) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂ν := by
    refine (sq_integral_le ν _ (integrable_of_abs_le ν hm 1 hb)
      (integrable_of_abs_le ν (hm.pow_const 2) 1 hb2)).trans ?_
    refine integral_mono (integrable_of_abs_le ν (hm.pow_const 2) 1 hb2)
      (integrable_of_abs_le ν (hgm.pow_const 2) 1 hg2) fun ω => ?_
    change (X 0 ω * g ω) ^ 2 ≤ g ω ^ 2
    rw [← sq_abs (X 0 ω * g ω), ← sq_abs (g ω), abs_mul]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) (hX.abs_field_le _ _)
  have h5 (ω : Ω) : g ω ^ 2 = ∫ r, Y r.2 ω * Y r.1 ω ∂arc.prod arc := by
    rw [sq, ← integral_prod_mul (fun θ => Y θ ω) (fun θ => Y θ ω)]
    refine integral_congr_ae (.of_forall fun r => mul_comm _ _)
  have h6 : Integrable (Function.uncurry fun (ω : Ω) (r : ℝ × ℝ) => Y r.2 ω * Y r.1 ω)
      (ν.prod (arc.prod arc)) := by
    refine integrable_of_abs_le _ ?_ 1 fun r => abs_mul_le_one (hY1 _ _) (hY1 _ _)
    exact (hYm.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)).mul
      (hYm.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
  rw [hI]
  refine hsq.trans_eq ?_
  simp only [h5]
  rw [integral_integral_swap h6]
  refine integral_congr_ae (.of_forall fun r => ?_)
  change ∫ ω, (X (z r.2 + J) ω - X (z r.2) ω) * (X (z r.1 + J) ω - X (z r.1) ω) ∂ν = _
  rw [hX.integral_increment]
  congr 3 <;> abel_nf

end IsField

/-- **Averaging in one plane.** A shift inside the plane of rotation changes the average of the
autocorrelation over the rotations little. -/
theorem plane_shift {Ψ : ℂ → ℝ}
    (hΨ : ∀ Φ : ℂ → ℝ, Continuous Φ → (∀ y, |Φ y| ≤ 1) → ∀ δ,
      |∫ p, (Φ (ex p.1 - ex p.2 + δ) - Φ (ex p.1 - ex p.2)) ∂arc.prod arc| ≤ Ψ δ)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {X : Eu d → Ω → ℝ} {φ : Eu d → ℝ} {a : ℝ}
    (hX : IsField ν X φ a) (p q : Fin d) (hpq : p ≠ q) (s y : Eu d) (w : ℂ) (t : ℝ)
    (hy : (t : ℂ) * prj p q y ≠ 0) :
    |∫ θ, (φ (t • rot p q hpq θ y + s + inj p q w) - φ (t • rot p q hpq θ y + s)) ∂arc| ≤
      Real.sqrt (Ψ (w / (t * prj p q y)) + Ψ (-(w / (t * prj p q y)))) := by
  let z : ℝ → Eu d := fun θ => t • rot p q hpq θ y + s
  have hz : Continuous z :=
    (((continuous_rot p q hpq).comp (continuous_id.prodMk continuous_const)).const_smul t).add
      continuous_const
  have h1 := hX.sq_average_le z hz (inj p q w)
  let c : ℂ := t * prj p q y
  let δ : ℂ := w / c
  let Φ : ℂ → ℝ := fun u => φ (inj p q (c * u))
  have hΦ : Continuous Φ :=
    hX.cont.comp ((continuous_inj p q).comp (continuous_const.mul continuous_id))
  have hΦ1 (u : ℂ) : |Φ u| ≤ 1 := hX.abs_le_one _
  have hdiff (θ θ' : ℝ) : z θ - z θ' = inj p q (c * (ex θ - ex θ')) := by
    have h2 : c * (ex θ - ex θ') = t • ((ex θ - 1) * prj p q y) - t • ((ex θ' - 1) * prj p q y) := by
      simp only [c, Complex.real_smul]
      ring
    simp only [z, rot_apply, smul_add]
    rw [h2, map_sub, map_smul, map_smul]
    abel
  have hJ : c * δ = w := mul_div_cancel₀ w hy
  have h3 (r : ℝ × ℝ) : φ (z r.1 - z r.2) - φ (z r.1 - z r.2 - inj p q w) -
      (φ (z r.1 - z r.2 + inj p q w) - φ (z r.1 - z r.2)) =
        -(Φ (ex r.1 - ex r.2 + -δ) - Φ (ex r.1 - ex r.2)) -
          (Φ (ex r.1 - ex r.2 + δ) - Φ (ex r.1 - ex r.2)) := by
    have e1 : z r.1 - z r.2 + inj p q w = inj p q (c * (ex r.1 - ex r.2 + δ)) := by
      rw [mul_add, hJ, map_add, hdiff]
    have e2 : z r.1 - z r.2 - inj p q w = inj p q (c * (ex r.1 - ex r.2 + -δ)) := by
      rw [mul_add, mul_neg, hJ, map_add, map_neg, hdiff, sub_eq_add_neg]
    rw [e1, e2, hdiff]
    ring
  have hint (δ : ℂ) : Integrable
      (fun r : ℝ × ℝ => Φ (ex r.1 - ex r.2 + δ) - Φ (ex r.1 - ex r.2)) (arc.prod arc) := by
    have h4 : Continuous fun r : ℝ × ℝ => ex r.1 - ex r.2 :=
      (continuous_ex.comp continuous_fst).sub (continuous_ex.comp continuous_snd)
    refine integrable_of_abs_le _ ((hΦ.comp (h4.add continuous_const)).sub (hΦ.comp h4)).measurable
      2 fun r => ?_
    exact (abs_sub _ _).trans (by linarith [hΦ1 (ex r.1 - ex r.2 + δ), hΦ1 (ex r.1 - ex r.2)])
  simp only [h3] at h1
  have i1 : Integrable (fun r : ℝ × ℝ => -(Φ (ex r.1 - ex r.2 + -δ) - Φ (ex r.1 - ex r.2)))
      (arc.prod arc) := (hint (-δ)).neg
  rw [integral_sub i1 (hint δ), integral_neg] at h1
  have h4 := abs_le.mp (hΨ Φ hΦ hΦ1 δ)
  have h5 := abs_le.mp (hΨ Φ hΦ hΦ1 (-δ))
  exact Real.abs_le_sqrt (h1.trans (by linarith [h4.1, h5.1]))

/-- A law on `ℝᵈ` that is invariant under all linear isometries and lives on a sphere. -/
structure IsSpherical (L : Measure (Eu d)) (r : ℝ) : Prop where
  prob : IsProbabilityMeasure L
  inv : ∀ R : Eu d ≃ₗᵢ[ℝ] Eu d, MeasurePreserving R L L
  pos : 0 < r
  norm : ∀ᵐ y ∂L, ‖y‖ = r

/-- At most one angle in the arc makes the real part of a rotated nonzero number vanish. -/
theorem arc_re_eq_zero (ζ : ℂ) (hζ : ζ ≠ 0) : arc {θ | (ex θ * ζ).re = 0} = 0 := by
  have hm : MeasurableSet {θ : ℝ | (ex θ * ζ).re = 0} :=
    (Complex.continuous_re.comp (continuous_ex.mul continuous_const)).measurable
      (measurableSet_singleton 0)
  rw [arc, Measure.restrict_apply hm]
  refine Set.Subsingleton.measure_zero (fun x hx y hy => ?_) _
  by_contra hxy
  have hs := sin_ne_zero hx.2 hy.2 hxy
  have key (t : ℝ) (ht : (ex t * ζ).re = 0) : Real.cos t * ζ.re = Real.sin t * ζ.im := by
    rw [Complex.mul_re, ex, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at ht
    linarith
  have h1 := key x hx.1
  have h2 := key y hy.1
  rw [Real.sin_sub] at hs
  have h3 : (Real.sin x * Real.cos y - Real.cos x * Real.sin y) * ζ.re = 0 := by
    linear_combination Real.sin x * h2 - Real.sin y * h1
  have h4 : (Real.sin x * Real.cos y - Real.cos x * Real.sin y) * ζ.im = 0 := by
    linear_combination Real.cos x * h2 - Real.cos y * h1
  exact hζ (Complex.ext ((mul_eq_zero.mp h3).resolve_left hs) ((mul_eq_zero.mp h4).resolve_left hs))

namespace IsSpherical

variable {L : Measure (Eu d)} {r : ℝ}

/-- Almost surely, a coordinate vanishes only together with any other coordinate. -/
theorem ae_coord (hL : IsSpherical L r) (p q : Fin d) (hpq : p ≠ q) :
    ∀ᵐ y ∂L, y p = 0 → y q = 0 := by
  have := hL.prob
  let N : Set (Eu d) := {y | y p = 0 ∧ y q ≠ 0}
  have hN : MeasurableSet N := by
    have h1 (i : Fin d) : Measurable fun y : Eu d => y i :=
      (EuclideanSpace.proj i : Eu d →L[ℝ] ℝ).continuous.measurable
    exact (h1 p (measurableSet_singleton 0)).inter (h1 q (measurableSet_singleton 0)).compl
  let M : Set (ℝ × Eu d) := {x | rot p q hpq x.1 x.2 ∈ N}
  have hM : MeasurableSet M := (continuous_rot p q hpq).measurable hN
  have h1 : (arc.prod L) M = L N := by
    rw [Measure.prod_apply hM]
    have h2 (θ : ℝ) : L (Prod.mk θ ⁻¹' M) = L N :=
      (hL.inv (rot p q hpq θ)).measure_preimage hN.nullMeasurableSet
    simp [h2]
  have h3 : (arc.prod L) M = 0 := by
    rw [Measure.prod_apply_symm hM, lintegral_eq_zero_iff (measurable_measure_prodMk_right hM)]
    refine .of_forall fun y => ?_
    by_cases hy : prj p q y = 0
    · have h4 : (fun θ => (θ, y)) ⁻¹' M = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun θ hθ => hθ.2 ?_
        have h5 := congrArg Complex.im (prj_rot p q hpq θ y)
        rwa [hy, mul_zero, prj_im, Complex.zero_im] at h5
      simp [h4]
    · refine measure_mono_null (fun θ hθ => ?_) (arc_re_eq_zero _ hy)
      have h5 := congrArg Complex.re (prj_rot p q hpq θ y)
      rw [prj_re] at h5
      exact h5.symm.trans hθ.1
  rw [h1] at h3
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h3] with y hy hp
  by_contra hq
  exact hy ⟨hp, hq⟩

/-- Almost surely, the component in a coordinate plane does not vanish. -/
theorem ae_prj_ne_zero (hL : IsSpherical L r) (p q : Fin d) : ∀ᵐ y ∂L, prj p q y ≠ 0 := by
  have h1 : ∀ᵐ y ∂L, ∀ i, p ≠ i → y p = 0 → y i = 0 :=
    ae_all_iff.mpr fun i => by
      by_cases h : p = i
      · exact .of_forall fun y hy => absurd h hy
      · filter_upwards [hL.ae_coord p i h] with y hy _ using hy
  filter_upwards [h1, hL.norm] with y hy hn h0
  have hp : y p = 0 := by simpa using congrArg Complex.re h0
  have h2 : y = 0 := by
    ext i
    by_cases h : p = i
    · subst h; exact hp
    · exact hy i h hp
  rw [h2, norm_zero] at hn
  exact hL.pos.ne hn

/-- **One coordinate.** Shifts along an axis change the average of the autocorrelation over a large
sphere little, uniformly in the field and in the centre of the sphere. -/
theorem axis_shift (hL : IsSpherical L r) (p q : Fin d) (hpq : p ≠ q) (w : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T, ∀ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω)
      (X : Eu d → Ω → ℝ) (φ : Eu d → ℝ) (a : ℝ), IsField ν X φ a → ∀ s : Eu d,
        |∫ y, (φ (t • y + s + inj p q w) - φ (t • y + s)) ∂L| ≤ ε := by
  have := hL.prob
  obtain ⟨Ψ, hc, h0, hnn, ⟨C, hC⟩, hΨ⟩ := exists_chord_modulus
  let H : ℝ → Eu d → ℝ := fun t y =>
    Real.sqrt (Ψ (w / (t * prj p q y)) + Ψ (-(w / (t * prj p q y))))
  have hm (t : ℝ) : Measurable (H t) := by
    have h1 : Measurable fun y : Eu d => w / (t * prj p q y) :=
      measurable_const.div (measurable_const.mul (continuous_prj p q).measurable)
    exact Real.continuous_sqrt.measurable.comp
      ((hc.measurable.comp h1).add (hc.measurable.comp h1.neg))
  have hH (t : ℝ) (y : Eu d) : |H t y| ≤ Real.sqrt (C + C) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (add_le_add (hC _) (hC _))
  have hlim : Tendsto (fun t => ∫ y, H t y ∂L) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => ∫ y, H t y ∂L) atTop (𝓝 (∫ _, (0 : ℝ) ∂L)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.sqrt (C + C))
        (.of_forall fun t => (hm t).aestronglyMeasurable) (.of_forall fun t => .of_forall (hH t))
        (integrable_const _) ?_
      refine .of_forall fun y => ?_
      have h2 : Tendsto (fun t : ℝ => w / (t * prj p q y)) atTop (𝓝 0) := by
        have h3 : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) * (w / prj p q y)) atTop (𝓝 0) := by
          have h4 := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
          simpa using h4.mul_const (w / prj p q y)
        refine h3.congr fun t => ?_
        rw [Complex.ofReal_inv, div_mul_eq_div_div_swap, div_eq_mul_inv _ (t : ℂ), mul_comm]
      have h5 : Continuous fun δ : ℂ => Real.sqrt (Ψ δ + Ψ (-δ)) :=
        Real.continuous_sqrt.comp (hc.add (hc.comp continuous_neg))
      have h6 := (h5.tendsto 0).comp h2
      simp only [neg_zero, h0, add_zero, Real.sqrt_zero] at h6
      exact h6
    simpa using h1
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually_le_const hε)
  refine ⟨max T 1, by positivity, fun t ht Ω _ ν X φ a hX s => ?_⟩
  have ht0 : (0 : ℝ) < t := one_pos.trans_le ((le_max_right _ _).trans ht)
  let D : Eu d → ℝ := fun y => φ (t • y + s + inj p q w) - φ (t • y + s)
  have hDc : Continuous D := by
    have h1 : Continuous fun y : Eu d => t • y + s := by fun_prop
    exact (hX.cont.comp (h1.add continuous_const)).sub (hX.cont.comp h1)
  have hDb (y : Eu d) : |D y| ≤ 2 :=
    (abs_sub _ _).trans (by
      linarith [hX.abs_le_one (t • y + s + inj p q w), hX.abs_le_one (t • y + s)])
  have h1 : ∫ y, D y ∂L = ∫ y, ∫ θ, D (rot p q hpq θ y) ∂arc ∂L := by
    have h2 (θ : ℝ) : ∫ y, D (rot p q hpq θ y) ∂L = ∫ y, D y ∂L :=
      (hL.inv (rot p q hpq θ)).integral_comp
        (rot p q hpq θ).toHomeomorph.measurableEmbedding D
    rw [integral_integral_swap]
    · simp [h2]
    · refine integrable_of_abs_le _ ?_ 2 fun x => hDb _
      exact (hDc.comp ((continuous_rot p q hpq).comp continuous_swap)).measurable
  change |∫ y, D y ∂L| ≤ ε
  rw [h1]
  calc |∫ y, ∫ θ, D (rot p q hpq θ y) ∂arc ∂L| ≤ ∫ y, |∫ θ, D (rot p q hpq θ y) ∂arc| ∂L :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, H t y ∂L := by
        refine integral_mono_of_nonneg (.of_forall fun y => abs_nonneg _)
          (integrable_of_abs_le L (hm t) _ (hH t)) ?_
        filter_upwards [hL.ae_prj_ne_zero p q] with y hy
        exact plane_shift hΨ hX p q hpq s y w t (mul_ne_zero (by exact_mod_cast ht0.ne') hy)
    _ ≤ ε := hT t ((le_max_left _ _).trans ht)

/-- **Decay near a large sphere.** If the autocorrelation vanishes on the sphere of radius `t r`,
then its average over a fixed translate is small for large `t`, uniformly in the field. -/
theorem decay (hd : 2 ≤ d) (hL : IsSpherical L r) (w : Eu d) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T, ∀ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω)
      (X : Eu d → Ω → ℝ) (φ : Eu d → ℝ) (a : ℝ), IsField ν X φ a →
        (∀ z : Eu d, ‖z‖ = t * r → φ z = 0) → ∫ y, φ (t • y + w) ∂L ≤ ε := by
  classical
  have := hL.prob
  have key (S : Finset (Fin d)) : ∀ ε > 0, ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T, ∀ (Ω : Type)
      (_ : MeasurableSpace Ω) (ν : Measure Ω) (X : Eu d → Ω → ℝ) (φ : Eu d → ℝ) (a : ℝ),
        IsField ν X φ a → (∀ z : Eu d, ‖z‖ = t * r → φ z = 0) →
          ∫ y, φ (t • y + ∑ i ∈ S, EuclideanSpace.single i (w i)) ∂L ≤ ε := by
    induction S using Finset.induction_on with
    | empty =>
      intro ε hε
      refine ⟨1, one_pos, fun t ht Ω _ ν X φ a hX h0 => ?_⟩
      have h1 : ∫ y, φ (t • y + ∑ i ∈ (∅ : Finset (Fin d)), EuclideanSpace.single i (w i)) ∂L =
          ∫ _, (0 : ℝ) ∂L := by
        refine integral_congr_ae ?_
        filter_upwards [hL.norm] with y hy
        rw [Finset.sum_empty, add_zero]
        refine h0 _ ?_
        rw [norm_smul, hy, Real.norm_of_nonneg (by linarith)]
      rw [h1, integral_zero]
      exact hε.le
    | insert i S hi ih =>
      intro ε hε
      obtain ⟨T₁, hT₁, h1⟩ := ih (ε / 2) (by positivity)
      obtain ⟨q, hq⟩ : ∃ q : Fin d, i ≠ q := by
        have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
        obtain ⟨q, hq⟩ := exists_ne i
        exact ⟨q, hq.symm⟩
      obtain ⟨T₂, hT₂, h2⟩ := hL.axis_shift i q hq ((w i : ℝ) : ℂ) (ε / 2) (by positivity)
      refine ⟨max T₁ T₂, by positivity, fun t ht Ω _ ν X φ a hX h0 => ?_⟩
      have h3 := h1 t ((le_max_left _ _).trans ht) Ω _ ν X φ a hX h0
      have h4 := h2 t ((le_max_right _ _).trans ht) Ω _ ν X φ a hX
        (∑ i ∈ S, EuclideanSpace.single i (w i))
      have hint (s : Eu d) : Integrable (fun y : Eu d => φ (t • y + s)) L :=
        integrable_of_abs_le L (hX.cont.comp (by fun_prop)).measurable 1 fun y => hX.abs_le_one _
      simp only [add_assoc] at h4
      rw [integral_sub (hint _) (hint _), inj_ofReal] at h4
      rw [Finset.sum_insert hi, add_comm (EuclideanSpace.single i (w i))]
      linarith [(abs_le.mp h4).2]
  obtain ⟨T, hT, h⟩ := key Finset.univ ε hε
  refine ⟨T, hT, fun t ht Ω _ ν X φ a hX h0 => ?_⟩
  have h1 : ∑ i, EuclideanSpace.single i (w i) = w := by
    ext j
    simp
  have h2 := h t ht Ω _ ν X φ a hX h0
  rwa [h1] at h2

end IsSpherical

end BukhRate
