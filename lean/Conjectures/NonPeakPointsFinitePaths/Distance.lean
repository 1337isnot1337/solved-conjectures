import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Weighted distances and vector fields

For a bounded continuous weight `w ≥ 0` on the plane, `weightDist w x₀ y` is the infimum of
`∫₀ᴸ w(η(s)) ds` over all 1-Lipschitz curves `η` with `η(0) = x₀` and `η(L) = y`.  The main result
is `integral_weightDist_le`: if `X` is an integrable vector field that vanishes outside the compact
set `K` and has divergence `δ - μ`, then `∫ weightDist w x₀ dμ ≤ ∫ w |X| dA`.  This replaces the
flow of Dacorogna and Moser that the paper uses.
-/

open MeasureTheory Set Filter Topology Metric
open scoped BoundedContinuousFunction NNReal ContDiff Convolution

namespace NonPeakPointsFinitePaths

/-- `η` is a 1-Lipschitz curve that starts at `x₀` and is at `y` at the time `L`. -/
structure IsCurve (x₀ : ℂ) (L : ℝ) (η : ℝ → ℂ) (y : ℂ) : Prop where
  nonneg : 0 ≤ L
  lip : LipschitzWith 1 η
  start : η 0 = x₀
  stop : η L = y

/-- The cost `∫₀ᴸ w(η(s)) ds` of a curve. -/
noncomputable def cost (w : ℂ →ᵇ ℝ≥0) (L : ℝ) (η : ℝ → ℂ) : ℝ := ∫ s in (0 : ℝ)..L, (w (η s) : ℝ)

/-- The curve that follows `η` up to the time `L` and then moves by `v` during the time `l`. -/
noncomputable def joinCurve (L l : ℝ) (η : ℝ → ℂ) (v : ℂ) (s : ℝ) : ℂ :=
  η (min s L) + ((max 0 (min (s - L) l) / l : ℝ) : ℂ) * v

section curves

variable {x₀ y v : ℂ} {L l : ℝ} {η : ℝ → ℂ} {w : ℂ →ᵇ ℝ≥0}

lemma cost_nonneg (hL : 0 ≤ L) : 0 ≤ cost w L η :=
  intervalIntegral.integral_nonneg hL fun _ _ => NNReal.coe_nonneg _

lemma intervalIntegrable_weight (w : ℂ →ᵇ ℝ≥0) (hη : Continuous η) (a b : ℝ) :
    IntervalIntegrable (fun s => (w (η s) : ℝ)) volume a b :=
  (NNReal.continuous_coe.comp (w.continuous.comp hη)).intervalIntegrable a b

lemma isCurve_joinCurve (h : IsCurve x₀ L η y) (hl : 0 < l) (hv : ‖v‖ ≤ l) :
    IsCurve x₀ (L + l) (joinCurve L l η v) (y + v) := by
  have hL := h.nonneg
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [NNReal.coe_one, one_mul]
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, dist_comm s]; exact this t s (le_of_not_ge hst)
    have h1 := h.lip.dist_le_mul (min s L) (min t L)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq] at h1
    rw [dist_eq_norm, Real.dist_eq, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 hst)]
    have e : joinCurve L l η v s - joinCurve L l η v t = (η (min s L) - η (min t L)) +
        (((max 0 (min (s - L) l) - max 0 (min (t - L) l)) / l : ℝ) : ℂ) * v := by
      simp only [joinCurve]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖(((max 0 (min (s - L) l) - max 0 (min (t - L) l)) / l : ℝ) : ℂ) * v‖ ≤
        |max 0 (min (s - L) l) - max 0 (min (t - L) l)| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hl]
      calc _ ≤ |max 0 (min (s - L) l) - max 0 (min (t - L) l)| / l * l := by gcongr
        _ = _ := by field_simp
    refine (add_le_add h1 h2).trans ?_
    have m1 : min s L ≤ min t L := min_le_min_right _ hst
    have m2 : max 0 (min (s - L) l) ≤ max 0 (min (t - L) l) :=
      max_le_max_left _ (min_le_min_right _ (by linarith))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 m1), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 m2)]
    rcases le_total t L with h3 | h3
    · have : max 0 (min (t - L) l) = 0 := max_eq_left ((min_le_left _ _).trans (by linarith))
      have h4 : 0 ≤ max 0 (min (s - L) l) := le_max_left _ _
      rw [min_eq_left h3, min_eq_left (hst.trans h3), this]; linarith
    · have h5 : max 0 (min (t - L) l) ≤ t - L := max_le (by linarith) (min_le_left _ _)
      rcases le_total s L with h4 | h4
      · have h6 : 0 ≤ max 0 (min (s - L) l) := le_max_left _ _
        rw [min_eq_right h3, min_eq_left h4]; linarith
      · rw [min_eq_right h3, min_eq_right h4]
        have : max 0 (min (t - L) l) ≤ max 0 (min (s - L) l) + (t - s) := by
          refine max_le (add_nonneg (le_max_left _ _) (by linarith)) ?_
          rcases le_total (s - L) l with h7 | h7
          · rw [min_eq_left h7]
            exact (min_le_left _ _).trans (by linarith [le_max_right 0 (s - L)])
          · rw [min_eq_right h7]
            exact (min_le_right _ _).trans (by linarith [le_max_right 0 l])
        linarith
  · rw [joinCurve, min_eq_left hL, h.start, max_eq_left ((min_le_left _ _).trans (by linarith))]
    simp
  · rw [joinCurve, min_eq_right (by linarith), h.stop, add_sub_cancel_left, min_self,
      max_eq_right hl.le, div_self hl.ne']
    simp

lemma cost_joinCurve_le (h : IsCurve x₀ L η y) (hl : 0 < l) (hv : ‖v‖ ≤ l) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, (w (y + (t : ℂ) * v) : ℝ) ≤ M) :
    cost w (L + l) (joinCurve L l η v) ≤ cost w L η + l * M := by
  have hL := h.nonneg
  have hc := (isCurve_joinCurve h hl hv).lip.continuous
  rw [cost, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_weight w hc 0 L) (intervalIntegrable_weight w hc L (L + l))]
  refine add_le_add (le_of_eq ?_) ?_
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hL] at hs
    simp only [joinCurve]
    rw [min_eq_left hs.2, max_eq_left ((min_le_left _ _).trans (by linarith [hs.2]))]
    simp
  · have : l * M = ∫ _ in L..(L + l), M := by simp
    rw [this]
    refine intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_weight w hc _ _)
      (by simp) fun s hs => ?_
    simp only [joinCurve]
    rw [min_eq_right hs.1, h.stop]
    refine hM _ ⟨by positivity, (div_le_one hl).2 (max_le hl.le (min_le_right _ _))⟩

end curves

/-- The weighted distance from `x₀` to `y`. -/
noncomputable def weightDist (w : ℂ →ᵇ ℝ≥0) (x₀ y : ℂ) : ℝ :=
  sInf {c | ∃ L η, IsCurve x₀ L η y ∧ c = cost w L η}

section distance

variable (w : ℂ →ᵇ ℝ≥0) (x₀ : ℂ)

lemma isCurve_const : IsCurve x₀ 0 (fun _ => x₀) x₀ :=
  ⟨le_rfl, LipschitzWith.const' _, rfl, rfl⟩

/-- A bound for the weight. -/
noncomputable def weightBound : ℝ≥0 := nndist w 0

lemma weight_le (z : ℂ) : (w z : ℝ) ≤ weightBound w := by
  have := BoundedContinuousFunction.dist_coe_le_dist (f := w) (g := 0) z
  have h0 : ((0 : ℂ →ᵇ ℝ≥0) z) = 0 := rfl
  rw [h0, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at this
  exact this

lemma exists_isCurve (y : ℂ) : ∃ L η, IsCurve x₀ L η y := by
  have := isCurve_joinCurve (l := ‖y - x₀‖ + 1) (v := y - x₀) (isCurve_const x₀) (by positivity)
    (by linarith)
  exact ⟨_, _, by simpa using this⟩

lemma weightDist_bddBelow (y : ℂ) : BddBelow {c | ∃ L η, IsCurve x₀ L η y ∧ c = cost w L η} :=
  ⟨0, by rintro c ⟨L, η, h, rfl⟩; exact cost_nonneg h.nonneg⟩

variable {w x₀} in
lemma weightDist_le_cost {L : ℝ} {η : ℝ → ℂ} {y : ℂ} (h : IsCurve x₀ L η y) :
    weightDist w x₀ y ≤ cost w L η :=
  csInf_le (weightDist_bddBelow w x₀ y) ⟨L, η, h, rfl⟩

lemma exists_cost_lt (y : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L η, IsCurve x₀ L η y ∧ cost w L η < weightDist w x₀ y + ε := by
  obtain ⟨L, η, h⟩ := exists_isCurve x₀ y
  obtain ⟨_, ⟨L, η, h, rfl⟩, hc⟩ :=
    exists_lt_of_csInf_lt (s := {c | ∃ L η, IsCurve x₀ L η y ∧ c = cost w L η})
      ⟨_, L, η, h, rfl⟩ (lt_add_of_pos_right _ hε)
  exact ⟨L, η, h, hc⟩

lemma weightDist_nonneg (y : ℂ) : 0 ≤ weightDist w x₀ y :=
  Real.sInf_nonneg (by rintro c ⟨L, η, h, rfl⟩; exact cost_nonneg h.nonneg)

lemma weightDist_self : weightDist w x₀ x₀ = 0 := by
  refine le_antisymm ((weightDist_le_cost (isCurve_const x₀)).trans ?_) (weightDist_nonneg _ _ _)
  simp [cost]

/-- The weighted distance is Lipschitz with the local bound of the weight. -/
lemma weightDist_le_add {y z : ℂ} {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, (w (y + (t : ℂ) * (z - y)) : ℝ) ≤ M) :
    weightDist w x₀ z ≤ weightDist w x₀ y + M * ‖z - y‖ := by
  by_cases hzy : z = y
  · simp [hzy]
  have hl : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hzy)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨L, η, h, hc⟩ := exists_cost_lt w x₀ y hε
  have h1 := isCurve_joinCurve h hl le_rfl
  rw [add_sub_cancel] at h1
  have h2 := cost_joinCurve_le (w := w) h hl le_rfl hM
  linarith [weightDist_le_cost (w := w) h1]

lemma abs_weightDist_sub_le {S : Set ℂ} (hS : Convex ℝ S) {M : ℝ} (hM : ∀ z ∈ S, (w z : ℝ) ≤ M)
    {y z : ℂ} (hy : y ∈ S) (hz : z ∈ S) :
    |weightDist w x₀ y - weightDist w x₀ z| ≤ M * ‖y - z‖ := by
  have key : ∀ y ∈ S, ∀ z ∈ S, weightDist w x₀ z ≤ weightDist w x₀ y + M * ‖z - y‖ :=
    fun y hy z hz => weightDist_le_add w x₀ fun t ht => hM _ (by
      have := hS.add_smul_sub_mem hy hz ht
      simpa using this)
  rw [abs_sub_le_iff]
  have h1 := key y hy z hz
  have h2 := key z hz y hy
  rw [norm_sub_rev] at h1
  constructor <;> linarith

lemma continuous_weightDist : Continuous (weightDist w x₀) := by
  refine (LipschitzWith.of_dist_le_mul (K := weightBound w) fun y z => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_weightDist_sub_le w x₀ convex_univ (fun z _ => weight_le w z) (mem_univ y) (mem_univ z)

end distance

/-- `X` is an integrable field that vanishes outside `K` and has divergence `δ - μ`. -/
structure IsTransportField (K : Set ℂ) (x₀ : ℂ) (μ : Measure ℂ) (X : ℂ → ℂ) : Prop where
  integrable : Integrable X
  eq_zero : ∀ z ∉ K, X z = 0
  div_eq : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ z, fderiv ℝ φ z (X z) = ∫ z, φ z ∂μ - φ x₀

/-- The key inequality: the mean weighted distance is at most the weighted integral of `|X|`. -/
theorem integral_weightDist_le {K : Set ℂ} (hK : IsCompact K) {x₀ : ℂ} (hx₀ : x₀ ∈ K)
    {μ : Measure ℂ} [IsProbabilityMeasure μ] (hμ : μ Kᶜ = 0) {X : ℂ → ℂ}
    (hX : IsTransportField K x₀ μ X) (w : ℂ →ᵇ ℝ≥0) :
    ∫ y, weightDist w x₀ y ∂μ ≤ ∫ z, (w z : ℝ) * ‖X z‖ := by
  set u := weightDist w x₀ with hu
  have huc : Continuous u := continuous_weightDist w x₀
  have hint : ∀ g : ℂ → ℝ, Continuous g → Integrable g μ := fun g hg => by
    have h1 : IntegrableOn g K μ := hg.continuousOn.integrableOn_compact hK
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (by rwa [ae_iff])] at h1
  have hwX : Integrable fun z => (w z : ℝ) * ‖X z‖ :=
    hX.integrable.norm.bdd_mul (c := weightBound w)
      (NNReal.continuous_coe.comp w.continuous).aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa using weight_le w z)
  set I := ∫ z, ‖X z‖ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have key : ∀ ε > 0, ∫ y, u y ∂μ ≤ (∫ z, (w z : ℝ) * ‖X z‖) + ε * (I + 2 * (weightBound w : ℝ)) := by
    intro ε hε
    -- uniform continuity of the weight near `K`
    obtain ⟨δ₀, hδ₀, hδw⟩ : ∃ δ₀ > 0, ∀ z ∈ K, ∀ y, dist z y < δ₀ → (w y : ℝ) ≤ w z + ε := by
      have := hK.uniformContinuousAt_of_continuousAt (fun z => (w z : ℝ))
        (fun z _ => (NNReal.continuous_coe.comp w.continuous).continuousAt) (dist_mem_uniformity hε)
      obtain ⟨δ₀, hδ₀, h⟩ := Metric.mem_uniformity_dist.1 this
      refine ⟨δ₀, hδ₀, fun z hz y hy => ?_⟩
      have h1 : dist (w z : ℝ) (w y : ℝ) < ε := h hy hz
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.1 h1).1]
    set δ := min (δ₀ / 2) ε with hδdef
    have hδ : 0 < δ := lt_min (half_pos hδ₀) hε
    let b : ContDiffBump (0 : ℂ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
    let g : ℂ → ℝ := b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
    have hg : ContDiff ℝ ∞ g :=
      b.hasCompactSupport_normed.contDiff_convolution_left _ (n := ⊤) b.contDiff_normed
        huc.locallyIntegrable
    have hgu : ∀ z, |g z - u z| ≤ (weightBound w : ℝ) * ε := fun z => by
      rw [← Real.dist_eq]
      refine b.dist_normed_convolution_le huc.aestronglyMeasurable fun y hy => ?_
      rw [Real.dist_eq]
      refine (abs_weightDist_sub_le w x₀ convex_univ (fun z _ => weight_le w z)
        (mem_univ y) (mem_univ z)).trans ?_
      have : ‖y - z‖ < δ := by rwa [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (this.le.trans (min_le_right _ _)) (NNReal.coe_nonneg _)
    have hgi : ∀ y, Integrable (fun t => b.normed volume t * u (y - t)) := fun y =>
      ((b.contDiff_normed (n := 0)).continuous.mul (huc.comp (by fun_prop))).integrable_of_hasCompactSupport
        b.hasCompactSupport_normed.mul_right
    have hgd : ∀ z ∈ K, ‖fderiv ℝ g z‖ ≤ w z + ε := by
      intro z hz
      have hM : 0 ≤ (w z : ℝ) + ε := by positivity
      refine norm_fderiv_le_of_lip' ℝ hM ?_
      filter_upwards [ball_mem_nhds z hδ] with y hy
      have hgv : ∀ y, g y = ∫ t, b.normed volume t * u (y - t) := fun y => rfl
      rw [hgv, hgv, ← integral_sub (hgi y) (hgi z)]
      have h3 : ∫ t, b.normed volume t * ((w z + ε) * ‖y - z‖) = (w z + ε) * ‖y - z‖ := by
        rw [integral_mul_const, b.integral_normed, one_mul]
      rw [← h3]
      refine norm_integral_le_of_norm_le ((b.integrable_normed).mul_const _)
        (Eventually.of_forall fun t => ?_)
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (b.nonneg_normed t)]
      by_cases ht : t ∈ ball (0 : ℂ) δ
      · refine mul_le_mul_of_nonneg_left ?_ (b.nonneg_normed t)
        have ht' : ‖t‖ < δ := by simpa using ht
        have hy' : ‖y - z‖ < δ := by rwa [← dist_eq_norm]
        have hδ2 : δ ≤ δ₀ / 2 := min_le_left _ _
        have h4 := abs_weightDist_sub_le w x₀ (convex_ball z δ₀)
          (fun q hq => hδw z hz q (by rwa [dist_comm])) (y := y - t) (z := z - t)
          (by
            rw [mem_ball, dist_eq_norm, show y - t - z = (y - z) - t by ring]
            exact (norm_sub_le _ _).trans_lt (by linarith))
          (by
            rw [mem_ball, dist_eq_norm, show z - t - z = -t by ring, norm_neg]
            linarith)
        rwa [sub_sub_sub_cancel_right] at h4
      · have : b.normed volume t = 0 := by
          rw [← Function.notMem_support, b.support_normed_eq]; exact ht
        rw [this, zero_mul, zero_mul]
    -- cut-off
    obtain ⟨r, hr0, hr⟩ : ∃ r > 0, K ⊆ ball (0 : ℂ) r := by
      obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
      exact ⟨max r 1, by positivity, hr.trans (ball_subset_ball (le_max_left _ _))⟩
    let c : ContDiffBump (0 : ℂ) := ⟨r, r + 1, hr0, by linarith⟩
    let φ : ℂ → ℝ := fun z => c z * g z
    have hφ : ContDiff ℝ ∞ φ := c.contDiff.mul hg
    have hφc : HasCompactSupport φ := c.hasCompactSupport.mul_right
    have hφg : ∀ z ∈ K, φ =ᶠ[𝓝 z] g := fun z hz => by
      filter_upwards [c.eventuallyEq_one_of_mem_ball (hr hz)] with y hy
      simp only [φ, hy, Pi.one_apply, one_mul]
    have h1 := hX.div_eq φ hφ hφc
    have h2 : ∫ z, φ z ∂μ = ∫ z, g z ∂μ := by
      refine integral_congr_ae ?_
      have : ∀ᵐ z ∂μ, z ∈ K := by rwa [ae_iff]
      exact this.mono fun z hz => (hφg z hz).self_of_nhds
    rw [h2, (hφg x₀ hx₀).self_of_nhds] at h1
    have h3 : ∫ z, fderiv ℝ φ z (X z) ≤ ∫ z, ((w z : ℝ) * ‖X z‖ + ε * ‖X z‖) := by
      have hi2 : Integrable fun z => (w z : ℝ) * ‖X z‖ + ε * ‖X z‖ :=
        hwX.add (hX.integrable.norm.const_mul ε)
      refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le hi2
        (Eventually.of_forall fun z => ?_))
      by_cases hz : z ∈ K
      · rw [(hφg z hz).fderiv_eq]
        refine ((fderiv ℝ g z).le_opNorm _).trans ?_
        exact (mul_le_mul_of_nonneg_right (hgd z hz) (norm_nonneg _)).trans (by rw [add_mul])
      · simp [hX.eq_zero z hz]
    rw [integral_add hwX (hX.integrable.norm.const_mul ε), integral_const_mul, ← hI] at h3
    have h4 : ∫ z, u z ∂μ ≤ ∫ z, g z ∂μ + (weightBound w : ℝ) * ε := by
      have h5 : ∫ z, u z ∂μ ≤ ∫ z, (g z + (weightBound w : ℝ) * ε) ∂μ :=
        integral_mono (hint u huc) (hint _ (hg.continuous.add continuous_const)) fun z => by
          linarith [(abs_le.1 (hgu z)).1]
      rwa [integral_add (hint g hg.continuous) (integrable_const _), integral_const, probReal_univ,
        one_smul] at h5
    have h6 := (abs_le.1 (hgu x₀)).2
    rw [hu, weightDist_self] at h6
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hA : 0 < I + 2 * (weightBound w : ℝ) + 1 := by positivity
  refine (key (ε / (I + 2 * (weightBound w : ℝ) + 1)) (div_pos hε hA)).trans ?_
  gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ hA]
  nlinarith

end NonPeakPointsFinitePaths
