import Conjectures.MauldinMatrixSubrings.FrostmanBall
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Linear images of positive measure

Let `𝕜` be the real or the complex field, of real dimension `D`. If a compactly supported measure
on `𝕜^(n+1)` gives mass `O(r^s)` to balls of radius `r`, with `s > D`, then some `𝕜`-linear
functional maps its support to a set of positive Haar measure.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology Metric Module
open scoped ENNReal NNReal

noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- The functional with coefficients `θ`. -/
def dotp {n : ℕ} (θ x : Fin n → 𝕜) : 𝕜 := ∑ i, θ i * x i

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem continuous_dotp {n : ℕ} : Continuous fun p : (Fin n → 𝕜) × (Fin n → 𝕜) =>
    dotp p.1 p.2 := by unfold dotp; fun_prop

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem dotp_sub {n : ℕ} (θ x y : Fin n → 𝕜) : dotp θ (x - y) = dotp θ x - dotp θ y := by
  simp [dotp, mul_sub]

variable (𝕜) in
/-- Normalised Haar measure on the unit ball. -/
def unif : Measure 𝕜 :=
  ((Measure.addHaar : Measure 𝕜) (closedBall 0 1))⁻¹ • (Measure.addHaar).restrict (closedBall 0 1)

theorem haar_ball_pos {r : ℝ} (hr : 0 < r) : 0 < (Measure.addHaar : Measure 𝕜) (closedBall 0 r) :=
  measure_closedBall_pos _ _ hr

theorem haar_ball_ne_top (r : ℝ) : (Measure.addHaar : Measure 𝕜) (closedBall 0 r) ≠ ∞ :=
  (isCompact_closedBall (0 : 𝕜) r).measure_lt_top.ne

instance : IsProbabilityMeasure (unif 𝕜) := ⟨by
  rw [unif, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (haar_ball_pos one_pos).ne' (haar_ball_ne_top 1)⟩

theorem unif_ball_le (c : 𝕜) {r : ℝ} (hr : 0 ≤ r) :
    unif 𝕜 (closedBall c r) ≤ ENNReal.ofReal (r ^ finrank ℝ 𝕜) := by
  rw [unif, Measure.smul_apply, smul_eq_mul]
  calc _ ≤ ((Measure.addHaar : Measure 𝕜) (closedBall 0 1))⁻¹ *
        (ENNReal.ofReal (r ^ finrank ℝ 𝕜) * (Measure.addHaar : Measure 𝕜) (closedBall 0 1)) := by
        gcongr
        rw [← Measure.addHaar_closedBall' _ c hr]
        exact Measure.restrict_apply_le _ _
    _ = ENNReal.ofReal (r ^ finrank ℝ 𝕜) * (((Measure.addHaar : Measure 𝕜) (closedBall 0 1))⁻¹ *
        (Measure.addHaar : Measure 𝕜) (closedBall 0 1)) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel (haar_ball_pos one_pos).ne' (haar_ball_ne_top 1), mul_one]

variable (𝕜) in
/-- Independent coefficients, uniform in the unit ball. -/
def coeffs (n : ℕ) : Measure (Fin n → 𝕜) := Measure.pi fun _ => unif 𝕜

instance (n : ℕ) : IsProbabilityMeasure (coeffs 𝕜 n) := by unfold coeffs; infer_instance

theorem coeffs_small_le {n : ℕ} (z : Fin (n + 1) → 𝕜) (hz : z ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    coeffs 𝕜 (n + 1) {θ | ‖dotp θ z‖ ≤ r} ≤ ENNReal.ofReal ((r / ‖z‖) ^ finrank ℝ 𝕜) := by
  obtain ⟨i, hi⟩ : ∃ i, ‖z i‖ = ‖z‖ := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => ‖z i‖
    refine ⟨i, le_antisymm (norm_le_pi_norm z i) ?_⟩
    rw [← hi]
    exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans
      (Finset.le_sup' (fun i => ‖z i‖) (Finset.mem_univ 0)))).2 fun j =>
        Finset.le_sup' (fun i => ‖z i‖) (Finset.mem_univ j)
  have hzi : z i ≠ 0 := by rw [← norm_ne_zero_iff, hi, norm_ne_zero_iff]; exact hz
  have hz0 : 0 < ‖z i‖ := norm_pos_iff.2 hzi
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unif 𝕜) i
  have hS : MeasurableSet {θ : Fin (n + 1) → 𝕜 | ‖dotp θ z‖ ≤ r} := by
    refine measurableSet_le ?_ measurable_const
    have : Continuous fun θ : Fin (n + 1) → 𝕜 => dotp θ z := by unfold dotp; fun_prop
    exact this.norm.measurable
  have h1 := hmp.symm.measure_preimage hS.nullMeasurableSet
  rw [coeffs, ← h1, Measure.prod_apply_symm ((MeasurableEquiv.measurable _) hS)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((r / ‖z‖) ^ finrank ℝ 𝕜))
    fun η => ?_).trans (by simp)
  refine (measure_mono fun t ht => ?_).trans
    (unif_ball_le (-(∑ j, η j * z (i.succAbove j)) / z i) (r := r / ‖z‖) (by positivity))
  have h2 : ‖t * z i + ∑ j, η j * z (i.succAbove j)‖ ≤ r := by
    have h3 : ‖dotp (i.insertNth t η) z‖ ≤ r := ht
    rw [dotp, Fin.sum_univ_succAbove _ i] at h3
    simpa using h3
  rw [mem_closedBall, dist_eq_norm, ← hi, le_div_iff₀ hz0, ← norm_mul]
  convert h2 using 2
  field_simp; ring

/-- A dyadic majorant of `1 + ‖z‖^(-D)`. -/
def sing {V : Type*} [NormedAddCommGroup V] (D : ℕ) (z : V) : ℝ≥0∞ :=
  1 + ∑' ℓ : ℕ, (closedBall (0 : V) ((2 ^ ℓ)⁻¹)).indicator (fun _ => (2 : ℝ≥0∞) ^ (D * (ℓ + 1))) z


theorem coeffs_small_le_sing {n : ℕ} (z : Fin (n + 1) → 𝕜) {r : ℝ} (hr : 0 < r) :
    coeffs 𝕜 (n + 1) {θ | ‖dotp θ z‖ ≤ r} ≤
      ENNReal.ofReal (r ^ finrank ℝ 𝕜) * sing (finrank ℝ 𝕜) z := by
  have hD : 0 < finrank ℝ 𝕜 := finrank_pos
  have hr0 : ENNReal.ofReal (r ^ finrank ℝ 𝕜) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  rcases eq_or_ne z 0 with rfl | hz
  · have : sing (finrank ℝ 𝕜) (0 : Fin (n + 1) → 𝕜) = ∞ := by
      rw [sing, ENNReal.add_eq_top]; right
      refine top_le_iff.1 ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero).ge.trans
        (ENNReal.tsum_le_tsum fun ℓ => ?_))
      rw [indicator_of_mem (by simp)]
      exact one_le_pow₀ one_le_two
    rw [this, ENNReal.mul_top hr0]; exact le_top
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine (coeffs_small_le z hz hr.le).trans ?_
  rw [div_pow, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
  gcongr
  rcases le_or_gt 1 ‖z‖ with h1 | h1
  · refine le_trans ?_ le_self_add
    rw [ENNReal.ofReal_le_one]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  · obtain ⟨ℓ, n1, n2⟩ := exists_nat_pow_near_of_lt_one hz0 h1.le (y := (2 : ℝ)⁻¹) (by positivity)
      (by norm_num)
    refine le_trans ?_ ((ENNReal.le_tsum ℓ).trans le_add_self)
    rw [indicator_of_mem (by simpa using n2)]
    rw [show ((2 : ℝ≥0∞) ^ (finrank ℝ 𝕜 * (ℓ + 1))) =
      ENNReal.ofReal ((2 : ℝ) ^ (finrank ℝ 𝕜 * (ℓ + 1))) by
        rw [ENNReal.ofReal_pow (by norm_num)]; simp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm, pow_mul, ← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [inv_le_comm₀ hz0 (by positivity), ← inv_pow]
    exact n1.le

theorem lintegral_sing_le {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {μ : Measure V} [IsProbabilityMeasure μ] {s : ℝ} {D : ℕ}
    (hs : (D : ℝ) < s) (h : BallBound μ s) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x, ∫⁻ y, sing D (x - y) ∂μ ≤ C := by
  obtain ⟨C, hC, hb⟩ := h
  have hq : Summable fun ℓ : ℕ => ((2 : ℝ) ^ ((D : ℝ) - s)) ^ ℓ :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  refine ⟨1 + ∑' ℓ : ℕ, 2 ^ D * C * ENNReal.ofReal (((2 : ℝ) ^ ((D : ℝ) - s)) ^ ℓ), ?_, fun x => ?_⟩
  · rw [ENNReal.tsum_mul_left]
    have := hq.tsum_ofReal_ne_top
    finiteness
  have hmeas : ∀ ℓ : ℕ, Measurable fun y => (closedBall (0 : V) ((2 ^ ℓ)⁻¹)).indicator
      (fun _ => (2 : ℝ≥0∞) ^ (D * (ℓ + 1))) (x - y) := fun ℓ =>
    (measurable_const.indicator measurableSet_closedBall).comp (measurable_const.sub measurable_id)
  simp only [sing]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun ℓ => (hmeas ℓ).aemeasurable]
  gcongr with ℓ
  have e : (fun y => (closedBall (0 : V) ((2 ^ ℓ)⁻¹)).indicator
      (fun _ => (2 : ℝ≥0∞) ^ (D * (ℓ + 1))) (x - y)) =
      (closedBall x ((2 ^ ℓ)⁻¹)).indicator fun _ => (2 : ℝ≥0∞) ^ (D * (ℓ + 1)) := by
    ext y
    simp only [indicator, mem_closedBall, dist_eq_norm, sub_zero, norm_sub_rev y x]
  rw [e, lintegral_indicator measurableSet_closedBall, setLIntegral_const]
  calc _ ≤ (2 : ℝ≥0∞) ^ (D * (ℓ + 1)) * (C * ENNReal.ofReal (((2 ^ ℓ)⁻¹ : ℝ) ^ s)) := by
        gcongr; exact hb x _ (by positivity)
    _ = 2 ^ D * C * ((2 : ℝ≥0∞) ^ (D * ℓ) * ENNReal.ofReal (((2 ^ ℓ)⁻¹ : ℝ) ^ s)) := by
        rw [mul_add, pow_add, mul_one]; ring
    _ = _ := by
        congr 1
        rw [show ((2 : ℝ≥0∞) ^ (D * ℓ)) = ENNReal.ofReal ((2 : ℝ) ^ (D * ℓ)) by
          rw [ENNReal.ofReal_pow (by norm_num)]; simp, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← two_rpow_neg_mul, ← Real.rpow_natCast 2 (D * ℓ), ← Real.rpow_add two_pos,
          ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        congr 1; push_cast; ring

/-- The mass of pairs whose images under a functional are close. -/
def near {n : ℕ} (μ : Measure (Fin n → 𝕜)) (θ : Fin n → 𝕜) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, μ {y | ‖dotp θ (x - y)‖ ≤ r} ∂μ

theorem near_measurable {n : ℕ} (μ : Measure (Fin n → 𝕜)) [IsProbabilityMeasure μ] (r : ℝ) :
    Measurable fun θ => near μ θ r := by
  have h1 : MeasurableSet {p : ((Fin n → 𝕜) × (Fin n → 𝕜)) × (Fin n → 𝕜) |
      ‖dotp p.1.1 (p.1.2 - p.2)‖ ≤ r} := by
    refine measurableSet_le ?_ measurable_const
    exact (continuous_dotp.comp (f := fun p : ((Fin n → 𝕜) × (Fin n → 𝕜)) × (Fin n → 𝕜) =>
      (p.1.1, p.1.2 - p.2)) (by fun_prop)).norm.measurable
  exact (measurable_measure_prodMk_left h1).lintegral_prod_right'

theorem lintegral_near_le {n : ℕ} {μ : Measure (Fin (n + 1) → 𝕜)} [IsProbabilityMeasure μ] {s : ℝ}
    (hs : (finrank ℝ 𝕜 : ℝ) < s) (h : BallBound μ s) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ r : ℝ, 0 < r →
      ∫⁻ θ, near μ θ r ∂(coeffs 𝕜 (n + 1)) ≤ C * ENNReal.ofReal (r ^ finrank ℝ 𝕜) := by
  obtain ⟨C, hC, hb⟩ := lintegral_sing_le hs h
  refine ⟨C, hC, fun r hr => ?_⟩
  have h1 : MeasurableSet {p : ((Fin (n + 1) → 𝕜) × (Fin (n + 1) → 𝕜)) × (Fin (n + 1) → 𝕜) |
      ‖dotp p.1.1 (p.1.2 - p.2)‖ ≤ r} := by
    refine measurableSet_le ?_ measurable_const
    exact (continuous_dotp.comp (f := fun p : ((Fin (n + 1) → 𝕜) × (Fin (n + 1) → 𝕜)) ×
      (Fin (n + 1) → 𝕜) => (p.1.1, p.1.2 - p.2)) (by fun_prop)).norm.measurable
  have h2 : ∀ x : Fin (n + 1) → 𝕜, MeasurableSet {p : (Fin (n + 1) → 𝕜) × (Fin (n + 1) → 𝕜) |
      ‖dotp p.1 (x - p.2)‖ ≤ r} := by
    intro x
    refine measurableSet_le ?_ measurable_const
    exact (continuous_dotp.comp (f := fun p : (Fin (n + 1) → 𝕜) × (Fin (n + 1) → 𝕜) =>
      (p.1, x - p.2)) (by fun_prop)).norm.measurable
  calc ∫⁻ θ, near μ θ r ∂(coeffs 𝕜 (n + 1))
      = ∫⁻ x, ∫⁻ θ, μ {y | ‖dotp θ (x - y)‖ ≤ r} ∂(coeffs 𝕜 (n + 1)) ∂μ :=
        lintegral_lintegral_swap (measurable_measure_prodMk_left h1).aemeasurable
    _ = ∫⁻ x, ∫⁻ y, coeffs 𝕜 (n + 1) {θ | ‖dotp θ (x - y)‖ ≤ r} ∂μ ∂μ := by
        refine lintegral_congr fun x => ?_
        have e1 := Measure.prod_apply (μ := coeffs 𝕜 (n + 1)) (ν := μ) (h2 x)
        have e2 := Measure.prod_apply_symm (μ := coeffs 𝕜 (n + 1)) (ν := μ) (h2 x)
        exact e1.symm.trans e2
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (r ^ finrank ℝ 𝕜) * sing (finrank ℝ 𝕜) (x - y) ∂μ ∂μ :=
        lintegral_mono fun x => lintegral_mono fun y => coeffs_small_le_sing _ hr
    _ ≤ ∫⁻ _, ENNReal.ofReal (r ^ finrank ℝ 𝕜) * C ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr; exact hb x
    _ = _ := by rw [lintegral_const, measure_univ, mul_one, mul_comm]

/-- Cauchy–Schwarz: a set carrying the image measure cannot be small unless many pairs are near. -/
theorem haar_ball_le_near {n : ℕ} {μ : Measure (Fin n → 𝕜)} [IsProbabilityMeasure μ]
    {K : Set (Fin n → 𝕜)} (hK : μ Kᶜ = 0) (θ : Fin n → 𝕜) {r : ℝ} (hr : 0 < r) :
    (Measure.addHaar : Measure 𝕜) (closedBall 0 r) ≤
      (Measure.addHaar : Measure 𝕜) (cthickening r (dotp θ '' K)) * near μ θ (2 * r) := by
  set ν : Measure 𝕜 := Measure.addHaar with hν
  set v := ν (closedBall 0 r) with hv
  have hv0 : v ≠ 0 := (haar_ball_pos hr).ne'
  have hvt : v ≠ ∞ := haar_ball_ne_top r
  have hcont : Continuous (dotp θ) := by unfold dotp; fun_prop
  set T := cthickening r (dotp θ '' K) with hT
  have hTm : MeasurableSet T := isClosed_cthickening.measurableSet
  set g : 𝕜 → ℝ≥0∞ := fun t => μ {x | ‖dotp θ x - t‖ ≤ r} with hg
  have hSm : MeasurableSet {p : 𝕜 × (Fin n → 𝕜) | ‖dotp θ p.2 - p.1‖ ≤ r} :=
    measurableSet_le ((hcont.comp continuous_snd).sub continuous_fst).norm.measurable
      measurable_const
  have hgm : Measurable g := measurable_measure_prodMk_left hSm
  have hslice : ∀ x, ν {t | ‖dotp θ x - t‖ ≤ r} = v := by
    intro x
    rw [hv, ← Measure.addHaar_closedBall_center ν (dotp θ x) r]
    congr 1; ext t; simp [dist_eq_norm, norm_sub_rev]
  have h1 : ∫⁻ t, g t ∂ν = v := by
    have e1 := Measure.prod_apply (μ := ν) (ν := μ) hSm
    have e2 := Measure.prod_apply_symm (μ := ν) (ν := μ) hSm
    calc _ = ∫⁻ x, ν {t | ‖dotp θ x - t‖ ≤ r} ∂μ := e1.symm.trans e2
      _ = v := by simp [hslice]
  have hgT : ∀ t ∉ T, g t = 0 := by
    intro t ht
    refine measure_mono_null (t := Kᶜ) (fun x hx hxK => ht ?_) hK
    exact mem_cthickening_of_dist_le t (dotp θ x) r _ (mem_image_of_mem _ hxK)
      (by rw [dist_comm, dist_eq_norm]; exact hx)
  have h2 : ∫⁻ t, g t ^ (2 : ℝ) ∂ν ≤ v * near μ θ (2 * r) := by
    have hm3 : MeasurableSet {p : (𝕜 × (Fin n → 𝕜)) × (Fin n → 𝕜) |
        ‖dotp θ p.1.2 - p.1.1‖ ≤ r ∧ ‖dotp θ p.2 - p.1.1‖ ≤ r} := by
      have a1 : MeasurableSet {p : (𝕜 × (Fin n → 𝕜)) × (Fin n → 𝕜) |
          ‖dotp θ p.1.2 - p.1.1‖ ≤ r} :=
        measurableSet_le ((hcont.comp (continuous_snd.comp continuous_fst)).sub
          (continuous_fst.comp continuous_fst)).norm.measurable measurable_const
      have a2 : MeasurableSet {p : (𝕜 × (Fin n → 𝕜)) × (Fin n → 𝕜) |
          ‖dotp θ p.2 - p.1.1‖ ≤ r} :=
        measurableSet_le ((hcont.comp continuous_snd).sub
          (continuous_fst.comp continuous_fst)).norm.measurable measurable_const
      exact a1.inter a2
    have hm4 : ∀ x, MeasurableSet {p : 𝕜 × (Fin n → 𝕜) |
        ‖dotp θ x - p.1‖ ≤ r ∧ ‖dotp θ p.2 - p.1‖ ≤ r} := fun x =>
      (measurableSet_le (continuous_const.sub continuous_fst).norm.measurable
        measurable_const).inter hSm
    have e0 : ∀ t, g t ^ (2 : ℝ) =
        ∫⁻ x, μ {y | ‖dotp θ x - t‖ ≤ r ∧ ‖dotp θ y - t‖ ≤ r} ∂μ := by
      intro t
      have hA : MeasurableSet {x : Fin n → 𝕜 | ‖dotp θ x - t‖ ≤ r} :=
        measurableSet_le (hcont.sub continuous_const).norm.measurable measurable_const
      have : ∀ x, μ {y | ‖dotp θ x - t‖ ≤ r ∧ ‖dotp θ y - t‖ ≤ r} =
          {x : Fin n → 𝕜 | ‖dotp θ x - t‖ ≤ r}.indicator (fun _ => g t) x := by
        intro x
        by_cases h : ‖dotp θ x - t‖ ≤ r <;> simp [h, hg]
      simp_rw [this]
      rw [lintegral_indicator hA, setLIntegral_const, ENNReal.rpow_two, sq]
    calc ∫⁻ t, g t ^ (2 : ℝ) ∂ν
        = ∫⁻ t, ∫⁻ x, μ {y | ‖dotp θ x - t‖ ≤ r ∧ ‖dotp θ y - t‖ ≤ r} ∂μ ∂ν := by simp_rw [e0]
      _ = ∫⁻ x, ∫⁻ t, μ {y | ‖dotp θ x - t‖ ≤ r ∧ ‖dotp θ y - t‖ ≤ r} ∂ν ∂μ :=
          lintegral_lintegral_swap (measurable_measure_prodMk_left hm3).aemeasurable
      _ = ∫⁻ x, ∫⁻ y, ν {t | ‖dotp θ x - t‖ ≤ r ∧ ‖dotp θ y - t‖ ≤ r} ∂μ ∂μ := by
          refine lintegral_congr fun x => ?_
          have e1 := Measure.prod_apply (μ := ν) (ν := μ) (hm4 x)
          have e2 := Measure.prod_apply_symm (μ := ν) (ν := μ) (hm4 x)
          exact e1.symm.trans e2
      _ ≤ ∫⁻ x, ∫⁻ y, {y | ‖dotp θ (x - y)‖ ≤ 2 * r}.indicator (fun _ => v) y ∂μ ∂μ := by
          refine lintegral_mono fun x => lintegral_mono fun y => ?_
          by_cases h : ‖dotp θ (x - y)‖ ≤ 2 * r
          · rw [indicator_of_mem (by exact h), ← hslice x]
            exact measure_mono fun t ht => ht.1
          · rw [indicator_of_notMem (by exact h), nonpos_iff_eq_zero]
            convert measure_empty (μ := ν) using 2
            refine eq_empty_of_forall_notMem fun t ht => h ?_
            rw [dotp_sub, show dotp θ x - dotp θ y = (dotp θ x - t) - (dotp θ y - t) by ring]
            exact (norm_sub_le _ _).trans (by linarith [ht.1, ht.2])
      _ = ∫⁻ x, v * μ {y | ‖dotp θ (x - y)‖ ≤ 2 * r} ∂μ := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_indicator, setLIntegral_const]
          exact measurableSet_le (hcont.comp (continuous_const.sub continuous_id)).norm.measurable
            measurable_const
      _ = v * near μ θ (2 * r) := by
          rw [lintegral_const_mul' _ _ hvt]; rfl
  have h3 : v ≤ (∫⁻ t, g t ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) * (ν T) ^ (1 / (2 : ℝ)) := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hgm.aemeasurable
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hTm).aemeasurable
    calc v = ∫⁻ t, (g * (T.indicator fun _ => (1 : ℝ≥0∞))) t ∂ν := by
          rw [← h1]
          refine lintegral_congr fun t => ?_
          by_cases h : t ∈ T <;> simp [h, hgT]
      _ ≤ _ := this
      _ = _ := by
          congr 2
          have : ∀ t, (T.indicator (fun _ => (1 : ℝ≥0∞)) t) ^ (2 : ℝ) = T.indicator (fun _ => 1) t := by
            intro t; by_cases h : t ∈ T <;> simp [h]
          simp_rw [this]
          rw [lintegral_indicator hTm, setLIntegral_const, one_mul]
  have h4 : v * v ≤ v * (ν T * near μ θ (2 * r)) := by
    have h5 := ENNReal.rpow_le_rpow h3 (z := 2) (by norm_num)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h5
    norm_num at h5
    calc v * v = v ^ 2 := (sq v).symm
      _ ≤ _ := h5
      _ ≤ (v * near μ θ (2 * r)) * ν T := by
          gcongr
          refine le_trans (le_of_eq ?_) h2
          simp
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right hv0 hvt).1 h4

/-- **Projection theorem** for one functional. -/
theorem exists_dotp_image_pos {n : ℕ} {μ : Measure (Fin (n + 1) → 𝕜)} [IsProbabilityMeasure μ]
    {K : Set (Fin (n + 1) → 𝕜)} (hKc : IsCompact K) (hK : μ Kᶜ = 0) {s : ℝ}
    (hs : (finrank ℝ 𝕜 : ℝ) < s) (h : BallBound μ s) :
    ∃ θ : Fin (n + 1) → 𝕜, 0 < (Measure.addHaar : Measure 𝕜) (dotp θ '' K) := by
  by_contra hcon
  push Not at hcon
  set ν : Measure 𝕜 := Measure.addHaar with hν
  obtain ⟨C, hC, hb⟩ := lintegral_near_le hs h
  set r : ℕ → ℝ := fun j => (2 ^ j)⁻¹ with hr
  have hr0 : ∀ j, 0 < r j := fun j => by positivity
  have hrl : Tendsto r atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
    simpa [hr, inv_pow] using this
  set v : ℕ → ℝ≥0∞ := fun j => ν (closedBall 0 (r j)) with hv
  have hv0 : ∀ j, v j ≠ 0 := fun j => (haar_ball_pos (hr0 j)).ne'
  have hvt : ∀ j, v j ≠ ∞ := fun j => haar_ball_ne_top _
  have hinf : ∀ θ, liminf (fun j => near μ θ (2 * r j) / v j) atTop = ∞ := by
    intro θ
    have hcont : Continuous (dotp θ) := by unfold dotp; fun_prop
    have h1 : Tendsto (fun j => ν (cthickening (r j) (dotp θ '' K))) atTop (𝓝 0) := by
      have := (tendsto_measure_cthickening_of_isCompact (μ := ν) (hKc.image hcont)).comp hrl
      rwa [nonpos_iff_eq_zero.1 (hcon θ)] at this
    have h2 := tendsto_inv_iff.2 h1
    rw [ENNReal.inv_zero] at h2
    refine top_le_iff.1 (h2.liminf_eq.ge.trans (liminf_le_liminf (Eventually.of_forall fun j => ?_)))
    have h3 := haar_ball_le_near hK θ (hr0 j)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (hv0 j)) (Or.inl (hvt j))]
    calc _ ≤ (ν (cthickening (r j) (dotp θ '' K)))⁻¹ *
          (ν (cthickening (r j) (dotp θ '' K)) * near μ θ (2 * r j)) := by gcongr
      _ = ((ν (cthickening (r j) (dotp θ '' K)))⁻¹ * ν (cthickening (r j) (dotp θ '' K))) *
          near μ θ (2 * r j) := by ring
      _ ≤ 1 * near μ θ (2 * r j) := by gcongr; exact ENNReal.inv_mul_le_one _
      _ = _ := one_mul _
  have hF := lintegral_liminf_le (μ := coeffs 𝕜 (n + 1)) (u := atTop)
    (f := fun j θ => near μ θ (2 * r j) / v j) fun j => (near_measurable μ _).div_const _
  simp_rw [hinf] at hF
  rw [lintegral_const, measure_univ, mul_one, top_le_iff] at hF
  set B := C * ENNReal.ofReal (2 ^ finrank ℝ 𝕜) / ν (closedBall 0 1) with hB
  have hBt : B ≠ ∞ := ENNReal.div_ne_top (by finiteness) (haar_ball_pos one_pos).ne'
  refine hBt (top_le_iff.1 (hF.ge.trans ((liminf_le_liminf (Eventually.of_forall fun j => ?_)).trans
    (le_of_eq (tendsto_const_nhds (x := B)).liminf_eq))))
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ (near_measurable μ _)]
  have h1 := hb (2 * r j) (by have := hr0 j; positivity)
  have h2 : v j = ENNReal.ofReal (r j ^ finrank ℝ 𝕜) * ν (closedBall 0 1) :=
    Measure.addHaar_closedBall' ν 0 (hr0 j).le
  have h3 : ENNReal.ofReal (r j ^ finrank ℝ 𝕜) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact pow_pos (hr0 j) _
  calc _ ≤ C * ENNReal.ofReal ((2 * r j) ^ finrank ℝ 𝕜) * (v j)⁻¹ := by gcongr
    _ = C * ENNReal.ofReal (2 ^ finrank ℝ 𝕜) * (ν (closedBall 0 1))⁻¹ *
        (ENNReal.ofReal (r j ^ finrank ℝ 𝕜) * (ENNReal.ofReal (r j ^ finrank ℝ 𝕜))⁻¹) := by
        rw [h2, ENNReal.mul_inv (Or.inl h3) (Or.inl ENNReal.ofReal_ne_top), mul_pow,
          ENNReal.ofReal_mul (by positivity)]
        ring
    _ = B := by rw [ENNReal.mul_inv_cancel h3 ENNReal.ofReal_ne_top, mul_one, hB, div_eq_mul_inv]

end

end MauldinMatrixSubrings
