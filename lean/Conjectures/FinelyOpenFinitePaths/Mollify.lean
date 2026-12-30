import Conjectures.FinelyOpenFinitePaths.Superharmonic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Mollification
-/

open MeasureTheory Set Filter Metric Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian Convolution

namespace FinelyOpenFinitePaths

variable {n : ℕ}

/-- The bump function of radius `eps k`. -/
noncomputable def bmp (n k : ℕ) : ContDiffBump (0 : Eu n) :=
  ⟨eps k / 2, eps k, by linarith [eps_pos k], by linarith [eps_pos k]⟩

/-- The mollifying kernel. -/
noncomputable def ker (k : ℕ) (y : Eu n) : ℝ := (bmp n k).normed volume y

lemma ker_nonneg (k : ℕ) (y : Eu n) : 0 ≤ ker k y := (bmp n k).nonneg_normed y

lemma contDiff_ker (k : ℕ) {m : ℕ∞} : ContDiff ℝ m (ker k : Eu n → ℝ) := (bmp n k).contDiff_normed

lemma hasCompactSupport_ker (k : ℕ) : HasCompactSupport (ker k : Eu n → ℝ) :=
  (bmp n k).hasCompactSupport_normed

lemma integral_ker (k : ℕ) : ∫ y : Eu n, ker k y = 1 := (bmp n k).integral_normed

lemma integrable_ker (k : ℕ) : Integrable (ker k : Eu n → ℝ) := (bmp n k).integrable_normed

lemma ker_eq_zero {k : ℕ} {y : Eu n} (hy : eps k ≤ ‖y‖) : ker k y = 0 := by
  have h : y ∉ Function.support (ker k : Eu n → ℝ) := by
    have e : Function.support (ker k : Eu n → ℝ) = ball 0 (eps k) := (bmp n k).support_normed_eq
    rw [e, mem_ball_zero_iff]; exact not_lt.2 hy
  exact Function.notMem_support.1 h

/-- The mollification of a function. -/
noncomputable def mol (k : ℕ) (g : Eu n → ℝ) : Eu n → ℝ :=
  (ker k) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

lemma mol_apply (k : ℕ) (g : Eu n → ℝ) (z : Eu n) : mol k g z = ∫ t, ker k t * g (z - t) := rfl

lemma contDiff_mol (k : ℕ) {g : Eu n → ℝ} (hg : LocallyIntegrable g) {m : ℕ∞} :
    ContDiff ℝ m (mol k g) :=
  (hasCompactSupport_ker k).contDiff_convolution_left _ (contDiff_ker k) hg

lemma pd_conv {f g : Eu n → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : LocallyIntegrable g) (z v : Eu n) :
    fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) z v =
      ((fun y => fderiv ℝ f y v) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) z := by
  rw [(hc.hasFDerivAt_convolution_left _ hf hg z).fderiv]
  have h1 : ConvolutionExistsAt (fderiv ℝ f) g z
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Eu n)) volume :=
    (hc.fderiv ℝ).convolutionExists_left _ (hf.continuous_fderiv one_ne_zero) hg z
  rw [convolution_def, convolution_def, ContinuousLinearMap.integral_apply h1]
  rfl

lemma lap_mol (k : ℕ) {g : Eu n → ℝ} (hg : LocallyIntegrable g) (z : Eu n) :
    Δ (mol k g) z = ∫ y, Δ (ker k) (z - y) * g y := by
  have hk : ContDiff ℝ 2 (ker k : Eu n → ℝ) := contDiff_ker k (m := 2)
  have hpd : ∀ i, ContDiff ℝ 1 (fun y : Eu n => fderiv ℝ (ker k) y (ev i)) := fun i =>
    (hk.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hpc : ∀ i, HasCompactSupport (fun y : Eu n => fderiv ℝ (ker k) y (ev i)) := fun i =>
    (hasCompactSupport_ker k).fderiv_apply ℝ (ev i)
  rw [lap_eq_sum (contDiff_mol k hg (m := 2)).contDiffAt]
  have h1 : ∀ i, (fun y => fderiv ℝ (mol k g) y (ev i)) =
      (fun y => fderiv ℝ (ker k) y (ev i)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := fun i =>
    funext fun y => pd_conv (hk.of_le (by norm_num)) (hasCompactSupport_ker k) hg y (ev i)
  have hex : ∀ i, Integrable fun t => fderiv ℝ (fun y => fderiv ℝ (ker k) y (ev i)) t (ev i) *
      g (z - t) := fun i =>
    ((hpc i).fderiv_apply ℝ (ev i)).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (((hpd i).continuous_fderiv one_ne_zero).clm_apply continuous_const) hg z
  simp_rw [h1, pd_conv (hpd _) (hpc _) hg, convolution_def, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul]
  rw [← integral_finsetSum _ fun i _ => hex i,
    ← integral_sub_left_eq_self (fun y => Δ (ker k) (z - y) * g y) volume z]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [sub_sub_cancel, lap_eq_sum hk.contDiffAt, Finset.sum_mul]

lemma integrable_ker_mul (k : ℕ) {g : Eu n → ℝ} (hg : LocallyIntegrable g) (z : Eu n) :
    Integrable fun t => ker k t * g (z - t) :=
  (hasCompactSupport_ker k).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (contDiff_ker k (m := 0)).continuous hg z

lemma le_mol {k : ℕ} {g : Eu n → ℝ} (hg : LocallyIntegrable g) {z : Eu n} {c : ℝ}
    (h : ∀ᵐ y, y ∈ ball z (eps k) → c ≤ g y) : c ≤ mol k g z := by
  have h' : ∀ᵐ t, z - t ∈ ball z (eps k) → c ≤ g (z - t) :=
    (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae h
  calc c = ∫ t : Eu n, ker k t * c := by rw [integral_mul_const, integral_ker, one_mul]
    _ ≤ _ := by
      refine integral_mono_ae ((integrable_ker k).mul_const c) (integrable_ker_mul k hg z) ?_
      filter_upwards [h'] with t ht
      rcases le_or_gt (eps k) ‖t‖ with h1 | h1
      · simp [ker_eq_zero h1]
      · exact mul_le_mul_of_nonneg_left (ht (by simpa [mem_ball, dist_eq_norm] using h1))
          (ker_nonneg k t)

lemma mol_le {k : ℕ} {g : Eu n → ℝ} (hg : LocallyIntegrable g) {z : Eu n} {c : ℝ}
    (h : ∀ᵐ y, y ∈ ball z (eps k) → g y ≤ c) : mol k g z ≤ c := by
  have h1 := le_mol (k := k) hg.neg (z := z) (c := -c) (by
    filter_upwards [h] with y hy hy'
    exact neg_le_neg (hy hy'))
  have h2 : mol k (-g) z = -mol k g z := by
    rw [mol_apply, mol_apply, ← integral_neg]
    simp
  linarith

lemma ae_tendsto_mol {g : Eu n → ℝ} (hg : LocallyIntegrable g) :
    ∀ᵐ z, Tendsto (fun k => mol k g z) atTop (𝓝 (g z)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := fun k => bmp n k) (K := 2)
    tendsto_eps (Eventually.of_forall fun k => by change eps k ≤ 2 * (eps k / 2); linarith) hg

end FinelyOpenFinitePaths
