import Conjectures.FinelyOpenFinitePaths.Approx
import Conjectures.FinelyOpenFinitePaths.Mollify

/-!
# Smooth approximations

A function `U ≥ 0` with `ΔU = μ - δ_x` in the sense of distributions, where `μ` is a probability
measure, is approximated by its mollifications.
-/

open MeasureTheory Set Filter Metric Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian Gradient unitInterval

namespace FinelyOpenFinitePaths

variable {n : ℕ}

/-- `U ≥ 0` is supported in the ball `closedBall c R` and `ΔU = μ - δ_x` in the sense of
distributions. -/
structure IsSource (c : Eu n) (R : ℝ) (U : Eu n → ℝ) (μ : Measure (Eu n)) (x : Eu n) : Prop where
  pos : 0 < R
  integrable : Integrable U
  nonneg : ∀ z, 0 ≤ U z
  support : ∀ z ∉ closedBall c R, U z = 0
  mem : x ∈ closedBall c R
  lap : ∀ ψ : Eu n → ℝ, (∀ m : ℕ∞, ContDiff ℝ m ψ) → HasCompactSupport ψ →
    ∫ z, U z * Δ ψ z = ∫ z, ψ z ∂μ - ψ x

/-- The mollified point mass. -/
noncomputable def kap' (k : ℕ) (x z : Eu n) : ℝ := ker k (z - x)

lemma lap_comp_sub {f : Eu n → ℝ} (hf : ContDiff ℝ 2 f) (z y : Eu n) :
    (Δ fun y => f (z - y)) y = Δ f (z - y) := by
  have hs : ContDiff ℝ 2 fun y : Eu n => z - y := contDiff_const.sub contDiff_id
  have h1 : ∀ {g : Eu n → ℝ}, Differentiable ℝ g → ∀ y v,
      fderiv ℝ (fun y => g (z - y)) y v = -fderiv ℝ g (z - y) v := by
    intro g hg y v
    have h2 := (hg (z - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub z)
    have h3 : fderiv ℝ (fun y => g (z - y)) y v =
        (fderiv ℝ g (z - y) ∘SL (-ContinuousLinearMap.id ℝ (Eu n))) v := congrArg (· v) h2.fderiv
    rw [h3]; simp
  have hpd : ∀ i, ContDiff ℝ 1 (fun y => fderiv ℝ f y (ev i)) := fun i =>
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hcs : ContDiff ℝ 2 fun y => f (z - y) := hf.comp hs
  rw [lap_eq_sum hcs.contDiffAt, lap_eq_sum hf.contDiffAt]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : (fun y => fderiv ℝ (fun y => f (z - y)) y (ev i)) =
      fun y => -(fun w => fderiv ℝ f w (ev i)) (z - y) :=
    funext fun y => h1 (hf.differentiable two_ne_zero) y _
  rw [h3, fderiv_fun_neg, _root_.neg_apply, h1 ((hpd i).differentiable one_ne_zero), neg_neg]

namespace IsSource
variable {c x : Eu n} {R : ℝ} {U : Eu n → ℝ} {μ : Measure (Eu n)} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma sigma_eq (h : IsSource c R U μ x) (k : ℕ) (z : Eu n) :
    Δ (mol k U) z + kap' k x z = ∫ y, ker k (z - y) ∂μ := by
  have hs : ∀ m : ℕ∞, ContDiff ℝ m fun y : Eu n => ker k (z - y) := fun m =>
    (contDiff_ker k (m := m)).comp (contDiff_const.sub contDiff_id)
  have hc : HasCompactSupport fun y : Eu n => ker k (z - y) :=
    (hasCompactSupport_ker k).comp_homeomorph (Homeomorph.subLeft z)
  have h1 := h.lap _ hs hc
  rw [lap_mol k h.integrable.locallyIntegrable, kap']
  have h2 : ∫ y, Δ (ker k) (z - y) * U y = ∫ y, U y * (Δ fun y : Eu n => ker k (z - y)) y :=
    integral_congr_ae (Eventually.of_forall fun y => by
      simp only
      rw [lap_comp_sub (contDiff_ker k (m := 2)), mul_comm])
  rw [h2, h1]; ring

lemma ofReal_sigma (h : IsSource c R U μ x) (k : ℕ) (z : Eu n) :
    ENNReal.ofReal (Δ (mol k U) z + kap' k x z) = ∫⁻ y, ENNReal.ofReal (ker k (z - y)) ∂μ := by
  have hs : Continuous fun y : Eu n => ker k (z - y) :=
    (contDiff_ker k (m := 0)).continuous.comp (continuous_const.sub continuous_id)
  have hc : HasCompactSupport fun y : Eu n => ker k (z - y) :=
    (hasCompactSupport_ker k).comp_homeomorph (Homeomorph.subLeft z)
  rw [h.sigma_eq, ofReal_integral_eq_lintegral_ofReal (hs.integrable_of_hasCompactSupport hc)
    (Eventually.of_forall fun y => ker_nonneg k _)]

lemma measurable_ker_sub (k : ℕ) : Measurable fun q : Eu n × Eu n => ENNReal.ofReal (ker k (q.1 - q.2)) :=
  ENNReal.measurable_ofReal.comp ((contDiff_ker k (m := 0)).continuous.comp
    (continuous_fst.sub continuous_snd)).measurable

lemma lintegral_ker (k : ℕ) (y : Eu n) : ∫⁻ z : Eu n, ENNReal.ofReal (ker k (z - y)) = 1 := by
  rw [lintegral_sub_right_eq_self fun z => ENNReal.ofReal (ker k z),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_ker k)
      (Eventually.of_forall fun y => ker_nonneg k _), integral_ker, ENNReal.ofReal_one]

lemma lintegral_sigma (h : IsSource c R U μ x) (k : ℕ) :
    ∫⁻ z, ENNReal.ofReal (Δ (mol k U) z + kap' k x z) = 1 := by
  simp_rw [h.ofReal_sigma]
  rw [lintegral_lintegral_swap (measurable_ker_sub k).aemeasurable]
  simp [lintegral_ker]

/-- The mollified measure of a set is at most the measure of a neighbourhood. -/
lemma sigma_le (h : IsSource c R U μ x) (k : ℕ) {O : Set (Eu n)} (hO : MeasurableSet O) :
    (volume.withDensity fun z => ENNReal.ofReal (Δ (mol k U) z + kap' k x z)) O ≤
      μ (thickening (eps k) O) := by
  rw [withDensity_apply _ hO]
  simp_rw [h.ofReal_sigma]
  rw [lintegral_lintegral_swap (measurable_ker_sub k).aemeasurable,
    ← lintegral_indicator_one isOpen_thickening.measurableSet]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ thickening (eps k) O
  · rw [indicator_of_mem hy, Pi.one_apply, ← lintegral_ker k y]
    exact setLIntegral_le_lintegral _ _
  · rw [setLIntegral_congr_fun (g := 0) hO fun z hz => ?_]
    · simp
    · have h1 : ker k (z - y) = 0 := ker_eq_zero (by
        by_contra! h2
        exact hy (mem_thickening_iff.2 ⟨z, hz, by rwa [dist_comm, dist_eq_norm]⟩))
      simp [h1]

omit [IsProbabilityMeasure μ] in
lemma isAdm (h : IsSource c R U μ x) {k : ℕ} (hk : eps k ≤ R) :
    IsAdm c (2 * R) (mol k U) (kap' k x) := by
  have hU := h.integrable.locallyIntegrable
  refine ⟨contDiff_mol k hU (m := 2), fun z => le_mol hU (Eventually.of_forall fun y _ => h.nonneg y),
    fun z hz => ?_, (contDiff_ker k (m := 0)).continuous.comp (continuous_id.sub continuous_const),
    (integrable_ker k).comp_sub_right x, fun z => ker_nonneg k _, fun z => ?_, ?_⟩
  · refine le_antisymm (mol_le hU (Eventually.of_forall fun y hy => (h.support y fun hy' => hz ?_).le))
      (le_mol hU (Eventually.of_forall fun y _ => h.nonneg y))
    rw [mem_closedBall] at hy' ⊢
    rw [mem_ball'] at hy
    linarith [dist_triangle z y c]
  · rw [h.sigma_eq]; exact integral_nonneg fun y => ker_nonneg k _
  · exact (integral_sub_right_eq_self (ker k) x).trans (integral_ker k) |>.le

/-- The law of the gradient paths for the mollification. -/
lemma exists_law (h : IsSource c R U μ x) {k : ℕ} (hk : eps k ≤ R) :
    ∃ P : ProbabilityMeasure (C(I, Eu n) × ℝ), IsPathLaw (mol k U) (closedBall x (eps k)) P ∧
      ∀ O, IsOpen O → (P : Measure (C(I, Eu n) × ℝ)) {q | q.1 1 ∈ O} ≤ μ (thickening (eps k) O) := by
  have hs : ContDiff ℝ 1 (kap' k x) :=
    (contDiff_ker k (m := 1)).comp (contDiff_id.sub contDiff_const)
  have hc : HasCompactSupport (kap' k x) :=
    (hasCompactSupport_ker k).comp_homeomorph (Homeomorph.subRight x)
  obtain ⟨D, hD⟩ := hs.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨P, hP, hP1⟩ := (h.isAdm hk).exists_law hD hc isClosed_closedBall (A := closedBall x (eps k))
    (fun z hz => ker_eq_zero (by
      rw [mem_closedBall, not_le, dist_eq_norm] at hz; exact hz.le)) (h.lintegral_sigma k)
  refine ⟨P, hP, fun O hO => ?_⟩
  have h1 : (P : Measure (C(I, Eu n) × ℝ)) {q | q.1 1 ∈ O} =
      (P : Measure (C(I, Eu n) × ℝ)).map (fun q => q.1 1) O :=
    (Measure.map_apply (continuous_eval_fst 1).measurable hO.measurableSet).symm
  rw [h1, hP1]
  exact h.sigma_le k hO.measurableSet

end IsSource

end FinelyOpenFinitePaths
