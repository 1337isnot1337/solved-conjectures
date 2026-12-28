import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Quasiconformal maps of the plane and the sphere

The metric definition: a homeomorphism is quasiconformal if its linear dilatation is bounded.
For a distance `d` the linear dilatation of `F` at `x` is the upper limit, as `r → 0+`, of the
quotient of the largest and the smallest distance `d (F a) (F x)` with `d a x = r`. The plane
carries the Euclidean distance and the sphere `ℂ ∪ {∞}` the chordal distance.

The main lemmas give criteria for a bounded dilatation in terms of power-type two-sided estimates.
-/

open Filter Topology OnePoint
open scoped ENNReal NNReal

namespace BeckerSchwarzianConvergence

noncomputable section

/-- The linear dilatation of `F` at `x` with respect to the distance `d`:
`limsup_{r → 0+} (sup_{d(a,x) = r} d(F a, F x)) / (inf_{d(b,x) = r} d(F b, F x))`. -/
def linearDilatation {X : Type*} (d : X → X → ℝ) (F : X → X) (x : X) : ℝ≥0∞ :=
  limsup (fun r : ℝ =>
    (⨆ (a : X) (_ : d a x = r), ENNReal.ofReal (d (F a) (F x))) /
      (⨅ (b : X) (_ : d b x = r), ENNReal.ofReal (d (F b) (F x)))) (𝓝[>] 0)

/-- Quasiconformality by the metric definition: a homeomorphism with bounded linear dilatation. -/
def IsQuasiconformal {X : Type*} [TopologicalSpace X] (d : X → X → ℝ) (F : X → X) : Prop :=
  IsHomeomorph F ∧ ∃ H : ℝ≥0, ∀ x, linearDilatation d F x ≤ H

/-- The chordal distance on the sphere `ℂ ∪ {∞}`: `2|z - w| / (√(1 + |z|²) √(1 + |w|²))` for
finite points and `2 / √(1 + |z|²)` for the distance of `z` and `∞`. -/
def chordal : OnePoint ℂ → OnePoint ℂ → ℝ
  | OnePoint.some z, OnePoint.some w => 2 * ‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2))
  | OnePoint.some z, ∞ => 2 / √(1 + ‖z‖ ^ 2)
  | ∞, OnePoint.some w => 2 / √(1 + ‖w‖ ^ 2)
  | ∞, ∞ => 0

lemma chordal_coe (z w : ℂ) : chordal (z : OnePoint ℂ) (w : OnePoint ℂ) =
    2 * ‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2)) := rfl

lemma chordal_coe_infty (z : ℂ) : chordal (z : OnePoint ℂ) ∞ = 2 / √(1 + ‖z‖ ^ 2) := rfl

lemma chordal_infty_coe (z : ℂ) : chordal ∞ (z : OnePoint ℂ) = 2 / √(1 + ‖z‖ ^ 2) := rfl

lemma chordal_infty_infty : chordal ∞ ∞ = 0 := rfl

/-- A bound for the linear dilatation from comparisons on small spheres. -/
lemma linearDilatation_le {X : Type*} {d : X → X → ℝ} {F : X → X} {x : X} {H : ℝ≥0} {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ a b, 0 < d a x → d a x < δ → d a x = d b x →
      d (F a) (F x) ≤ H * d (F b) (F x)) :
    linearDilatation d F x ≤ H := by
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  refine ENNReal.div_le_of_le_mul ?_
  refine iSup₂_le fun a ha => ?_
  have key : ∀ b, d b x = r →
      ENNReal.ofReal (d (F a) (F x)) ≤ H * ENNReal.ofReal (d (F b) (F x)) := by
    intro b hb
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul H.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal
      (h a b (ha ▸ hr.1) (ha ▸ hr.2) (ha.trans hb.symm))
  rcases eq_or_ne H 0 with rfl | hH
  · simpa using key a ha
  · have hH' : (H : ℝ≥0∞) ≠ 0 := by exact_mod_cast hH
    rw [← ENNReal.mul_div_cancel hH' ENNReal.coe_ne_top
      (b := ENNReal.ofReal (d (F a) (F x)))]
    refine mul_le_mul_right (le_iInf₂ fun b hb => ?_) _
    exact ENNReal.div_le_of_le_mul' (key b hb)

/-- Two-sided comparison of `|F a - F x|` with a power of `|a - x|` near `x`. -/
def PowerLike (F : ℂ → ℂ) (x : ℂ) (ρ M : ℝ) : Prop :=
  ∃ c > 0, ∀ᶠ a in 𝓝 x, c * ‖a - x‖ ^ ρ ≤ ‖F a - F x‖ ∧ ‖F a - F x‖ ≤ M * c * ‖a - x‖ ^ ρ

/-- Near `x`, points `a, b` with `|a - x| ≤ 4 |b - x|` satisfy `|F a - F x| ≤ H |F b - F x|`. -/
def LocallyDistorted (F : ℂ → ℂ) (x : ℂ) (H : ℝ) : Prop :=
  ∃ δ > 0, ∀ a b, ‖a - x‖ < δ → ‖b - x‖ < δ → ‖a - x‖ ≤ 4 * ‖b - x‖ →
    ‖F a - F x‖ ≤ H * ‖F b - F x‖

lemma PowerLike.locallyDistorted {F : ℂ → ℂ} {x : ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hM : 0 ≤ M) (h : PowerLike F x ρ M) : LocallyDistorted F x (4 * M) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ, hδ, fun a b ha hb hab => ?_⟩
  have h1 := (h (y := a) (by rwa [dist_eq_norm])).2
  have h2 := (h (y := b) (by rwa [dist_eq_norm])).1
  have h3 : ‖a - x‖ ^ ρ ≤ 4 * ‖b - x‖ ^ ρ := by
    refine (Real.rpow_le_rpow (norm_nonneg _) hab hρ.le).trans ?_
    rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    calc (4 : ℝ) ^ ρ ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hρ1
      _ = 4 := Real.rpow_one 4
  calc ‖F a - F x‖ ≤ M * c * ‖a - x‖ ^ ρ := h1
    _ ≤ M * c * (4 * ‖b - x‖ ^ ρ) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 4 * M * (c * ‖b - x‖ ^ ρ) := by ring
    _ ≤ 4 * M * ‖F b - F x‖ := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma PowerLike.continuousAt {F : ℂ → ℂ} {x : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (h : PowerLike F x ρ M) : ContinuousAt F x := by
  obtain ⟨c, -, h⟩ := h
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun a => M * c * ‖a - x‖ ^ ρ) (𝓝 x) (𝓝 0) := by
    have h2 : ContinuousAt (fun a : ℂ => M * c * ‖a - x‖ ^ ρ) x := by
      refine continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inr hρ.le))
    simpa [ContinuousAt, Real.zero_rpow hρ.ne'] using h2
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (h.mono fun _ h => h.2) h1

/-- Compositions of maps comparable with similarities. -/
lemma PowerLike.comp {F G : ℂ → ℂ} {x : ℂ} {M M' : ℝ} (hG : PowerLike G (F x) 1 M')
    (hF : PowerLike F x 1 M) (hM' : 0 ≤ M') : PowerLike (fun z => G (F z)) x 1 (M * M') := by
  have hcont := hF.continuousAt one_pos
  obtain ⟨c, hc, hF⟩ := hF
  obtain ⟨c', hc', hG⟩ := hG
  refine ⟨c * c', mul_pos hc hc', ?_⟩
  filter_upwards [hF, hcont.eventually hG] with a h1 h2
  simp only [Real.rpow_one] at *
  constructor
  · calc c * c' * ‖a - x‖ = c' * (c * ‖a - x‖) := by ring
      _ ≤ c' * ‖F a - F x‖ := mul_le_mul_of_nonneg_left h1.1 hc'.le
      _ ≤ _ := h2.1
  · calc _ ≤ M' * c' * ‖F a - F x‖ := h2.2
      _ ≤ M' * c' * (M * c * ‖a - x‖) := mul_le_mul_of_nonneg_left h1.2 (by positivity)
      _ = _ := by ring

lemma PowerLike.congr {F G : ℂ → ℂ} {x : ℂ} {ρ M : ℝ} (hF : PowerLike F x ρ M)
    (h : F =ᶠ[𝓝 x] G) : PowerLike G x ρ M := by
  obtain ⟨c, hc, hF⟩ := hF
  refine ⟨c, hc, ?_⟩
  filter_upwards [hF, h] with a h1 h2
  rwa [← h2, ← h.eq_of_nhds]

/-- A map with a nonzero complex derivative is comparable with a similarity. -/
lemma powerLike_of_hasDerivAt {F : ℂ → ℂ} {x d : ℂ} (h : HasDerivAt F d x) (hd : d ≠ 0) :
    PowerLike F x 1 3 := by
  have hd' : 0 < ‖d‖ := norm_pos_iff.mpr hd
  refine ⟨‖d‖ / 2, by positivity, ?_⟩
  filter_upwards [h.isLittleO.def (half_pos hd')] with a ha
  simp only [Real.rpow_one]
  rw [smul_eq_mul] at ha
  have e : ‖(a - x) * d‖ = ‖d‖ * ‖a - x‖ := by rw [norm_mul, mul_comm]
  have h1 := norm_sub_norm_le ((a - x) * d) (F a - F x)
  have h2 := norm_sub_norm_le (F a - F x) ((a - x) * d)
  rw [norm_sub_rev ((a - x) * d)] at h1
  rw [e] at h1 h2
  constructor <;> nlinarith

/-- Uniform local distortion bounds give bounded dilatation in the plane. -/
lemma linearDilatation_dist_le {F : ℂ → ℂ} {x : ℂ} {H : ℝ≥0} (h : LocallyDistorted F x H) :
    linearDilatation dist F x ≤ H := by
  obtain ⟨δ, hδ, h⟩ := h
  refine linearDilatation_le hδ fun a b _ ha hab => ?_
  simp only [dist_eq_norm] at *
  exact h a b ha (hab ▸ ha) (by rw [← hab]; linarith [norm_nonneg (a - x)])

/-! ### Transfer to the sphere -/

lemma sqrt_pos' (z : ℂ) : 0 < √(1 + ‖z‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)

lemma sqrt_le_one_add (z : ℂ) : √(1 + ‖z‖ ^ 2) ≤ 1 + ‖z‖ :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg z]⟩

lemma eventually_sqrt_comparable (x : ℂ) :
    ∀ᶠ a in 𝓝 x, √(1 + ‖x‖ ^ 2) ≤ 2 * √(1 + ‖a‖ ^ 2) ∧ √(1 + ‖a‖ ^ 2) ≤ 2 * √(1 + ‖x‖ ^ 2) := by
  have hc : ContinuousAt (fun a : ℂ => √(1 + ‖a‖ ^ 2)) x := by fun_prop
  have h0 := sqrt_pos' x
  filter_upwards [hc.eventually_const_lt (show √(1 + ‖x‖ ^ 2) / 2 < √(1 + ‖x‖ ^ 2) by linarith),
    hc.eventually_lt_const (show √(1 + ‖x‖ ^ 2) < 2 * √(1 + ‖x‖ ^ 2) by linarith)] with a h1 h2
  exact ⟨by linarith, h2.le⟩

/-- Points at a small chordal distance from a finite point are finite and close to it. -/
lemma exists_chordal_lt (x : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ a : OnePoint ℂ, chordal a x < r → ∃ a' : ℂ, a = a' ∧ ‖a' - x‖ < δ := by
  have hx := sqrt_pos' x
  have hden : 0 < 1 + ‖x‖ + δ := by positivity
  refine ⟨2 * δ / ((1 + ‖x‖ + δ) * √(1 + ‖x‖ ^ 2)), by positivity, fun a ha => ?_⟩
  induction a using OnePoint.rec with
  | infty =>
    exfalso
    rw [chordal_infty_coe, div_lt_div_iff₀ hx (by positivity)] at ha
    nlinarith [norm_nonneg x, mul_pos hx hδ, mul_nonneg hx.le (norm_nonneg x)]
  | coe a =>
    refine ⟨a, rfl, ?_⟩
    by_contra hcon
    push Not at hcon
    have hsa := sqrt_pos' a
    have h1 : √(1 + ‖a‖ ^ 2) ≤ 1 + ‖x‖ + ‖a - x‖ := by
      have := norm_le_norm_add_norm_sub' a x
      linarith [sqrt_le_one_add a]
    rw [chordal_coe, div_lt_div_iff₀ (by positivity) (by positivity)] at ha
    have h2 : δ * √(1 + ‖a‖ ^ 2) ≤ ‖a - x‖ * (1 + ‖x‖ + δ) := by
      calc δ * √(1 + ‖a‖ ^ 2) ≤ δ * (1 + ‖x‖ + ‖a - x‖) := mul_le_mul_of_nonneg_left h1 hδ.le
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hcon
                      (show 0 ≤ 1 + ‖x‖ by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h2 hx.le]

/-- Local distortion bounds in the plane bound the chordal dilatation at finite points. -/
lemma linearDilatation_chordal_coe_le {F : ℂ → ℂ} {x : ℂ} {H : ℝ≥0} (hF : ContinuousAt F x)
    (h : LocallyDistorted F x H) :
    linearDilatation chordal (OnePoint.map F) x ≤ (4 * H : ℝ≥0) := by
  obtain ⟨δ₁, hδ₁, h⟩ := h
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_sqrt_comparable x).and (hF.eventually (eventually_sqrt_comparable (F x))))
  obtain ⟨r, hr, hr'⟩ := exists_chordal_lt x (lt_min hδ₁ hδ₂)
  refine linearDilatation_le hr fun a b _ ha hab => ?_
  obtain ⟨a, rfl, ha'⟩ := hr' a ha
  obtain ⟨b, rfl, hb'⟩ := hr' b (hab ▸ ha)
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h2 (y := a) (by rw [dist_eq_norm]; exact ha'.trans_le (min_le_right _ _))
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h2 (y := b) (by rw [dist_eq_norm]; exact hb'.trans_le (min_le_right _ _))
  have px := sqrt_pos' x
  have pa := sqrt_pos' a
  have pb := sqrt_pos' b
  have pFx := sqrt_pos' (F x)
  have pFa := sqrt_pos' (F a)
  have pFb := sqrt_pos' (F b)
  have hcmp : ‖a - x‖ ≤ 4 * ‖b - x‖ := by
    rw [chordal_coe, chordal_coe, div_eq_div_iff (by positivity) (by positivity)] at hab
    have e : ‖a - x‖ * √(1 + ‖b‖ ^ 2) = ‖b - x‖ * √(1 + ‖a‖ ^ 2) := by
      apply mul_right_cancel₀ px.ne'
      linarith
    have h3 : √(1 + ‖a‖ ^ 2) ≤ 4 * √(1 + ‖b‖ ^ 2) := by linarith
    refine le_of_mul_le_mul_right ?_ pb
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h3 (norm_nonneg (b - x))]
  have h4 := h a b (ha'.trans_le (min_le_left _ _)) (hb'.trans_le (min_le_left _ _)) hcmp
  have h5 : √(1 + ‖F b‖ ^ 2) ≤ 4 * √(1 + ‖F a‖ ^ 2) := by linarith
  rw [OnePoint.map_some, OnePoint.map_some, OnePoint.map_some, chordal_coe, chordal_coe,
    mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have h6 : ‖F a - F x‖ * √(1 + ‖F b‖ ^ 2) ≤
      (H * ‖F b - F x‖) * (4 * √(1 + ‖F a‖ ^ 2)) :=
    mul_le_mul h4 h5 pFb.le (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right h6 pFx.le]

/-- If `|z| / 2 ≤ |F(z)| ≤ 2 |z|` for large `|z|`, then the chordal dilatation at infinity is at
most `4`. -/
lemma linearDilatation_chordal_infty_le {F : ℂ → ℂ}
    (h : ∃ R > 0, ∀ z, R ≤ ‖z‖ → ‖z‖ ≤ 2 * ‖F z‖ ∧ ‖F z‖ ≤ 2 * ‖z‖) :
    linearDilatation chordal (OnePoint.map F) ∞ ≤ (4 : ℝ≥0) := by
  obtain ⟨R, hR, h⟩ := h
  have hR' : 0 < √(1 + R ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine linearDilatation_le (δ := 2 / √(1 + R ^ 2)) (by positivity) fun a b h0 ha hab => ?_
  induction a using OnePoint.rec with
  | infty => simp [chordal_infty_infty] at h0
  | coe a =>
  induction b using OnePoint.rec with
  | infty => rw [hab] at h0; simp [chordal_infty_infty] at h0
  | coe b =>
  have pa := sqrt_pos' a
  have pb := sqrt_pos' b
  have pFa := sqrt_pos' (F a)
  have pFb := sqrt_pos' (F b)
  rw [chordal_coe_infty] at ha
  have hlt : R < ‖a‖ := by
    rw [div_lt_div_iff_of_pos_left two_pos pa hR', Real.sqrt_lt_sqrt_iff (by positivity)] at ha
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have hn : ‖a‖ = ‖b‖ := by
    rw [chordal_coe_infty, chordal_coe_infty, div_eq_div_iff pa.ne' pb.ne'] at hab
    have h1 : √(1 + ‖a‖ ^ 2) = √(1 + ‖b‖ ^ 2) := by linarith
    rw [Real.sqrt_inj (by positivity) (by positivity)] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)
  have h1 := (h a hlt.le).1
  have h2 := (h b (hn ▸ hlt.le)).2
  have h3 : ‖F b‖ ≤ 4 * ‖F a‖ := by linarith
  have h4 : √(1 + ‖F b‖ ^ 2) ≤ 4 * √(1 + ‖F a‖ ^ 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [norm_nonneg (F a), norm_nonneg (F b)]
  rw [OnePoint.map_some, OnePoint.map_some, OnePoint.map_infty, chordal_coe_infty,
    chordal_coe_infty, mul_div_assoc', div_le_div_iff₀ pFa pFb]
  push_cast
  linarith

/-- A criterion for quasiconformality in the plane and on the sphere. -/
theorem isQuasiconformal_of_bounds {F : ℂ → ℂ} (hF : IsHomeomorph F) {H : ℝ≥0}
    (h : ∀ x, LocallyDistorted F x H)
    (hinf : ∃ R > 0, ∀ z, R ≤ ‖z‖ → ‖z‖ ≤ 2 * ‖F z‖ ∧ ‖F z‖ ≤ 2 * ‖z‖) :
    IsQuasiconformal dist F ∧ IsQuasiconformal chordal (OnePoint.map F) := by
  refine ⟨⟨hF, H, fun x => linearDilatation_dist_le (h x)⟩, ?_, 4 * H + 4, fun x => ?_⟩
  · exact (Homeomorph.onePointCongr hF.homeomorph).isHomeomorph
  · induction x using OnePoint.rec with
    | infty =>
      refine (linearDilatation_chordal_infty_le hinf).trans ?_
      exact_mod_cast le_add_of_nonneg_left (zero_le (a := 4 * H))
    | coe x =>
      refine (linearDilatation_chordal_coe_le hF.continuous.continuousAt (h x)).trans ?_
      exact_mod_cast le_add_of_nonneg_right (zero_le (a := (4 : ℝ≥0)))

end

end BeckerSchwarzianConvergence
