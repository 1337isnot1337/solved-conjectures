import Conjectures.PartialCubeProfiles.Energy
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Homogeneous Sobolev functions

The space of functions of finite gradient energy in the critical Lebesgue space, and its closure under
limits of smooth functions with bounded energy. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal RealInnerProductSpace

namespace PartialCubeProfiles

variable {d : ℕ}

/-- The gradient. -/
noncomputable def grad (f : Eu d → ℝ) (x : Eu d) : Eu d := WithLp.toLp 2 fun i => pd i f x

lemma grad_apply (f : Eu d → ℝ) (x : Eu d) (i : Fin d) : grad f x i = pd i f x := rfl

lemma norm_grad_sq (f : Eu d → ℝ) (x : Eu d) : ‖grad f x‖ ^ 2 = gsq f x := by
  rw [EuclideanSpace.norm_sq_eq]; simp [grad_apply, gsq]

lemma grad_cont {f : Eu d → ℝ} (h : Smooth f) : Continuous (grad f) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (pd_smooth h i).continuous)

lemma fderiv_eq_inner (f : Eu d → ℝ) (x v : Eu d) : fderiv ℝ f x v = ⟪grad f x, v⟫ := by
  have hv : v = ∑ i, v i • ev i := by
    ext j; simp [ev, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, grad_apply]; simp [pd]

lemma norm_fderiv (f : Eu d → ℝ) (x : Eu d) : ‖fderiv ℝ f x‖ = ‖grad f x‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_) ?_
  · rw [fderiv_eq_inner]; exact norm_inner_le_norm _ _
  · rcases eq_or_ne (grad f x) 0 with h | h
    · rw [h, norm_zero]; exact norm_nonneg _
    · have h1 := (fderiv ℝ f x).le_opNorm (grad f x)
      rw [fderiv_eq_inner, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_two] at h1
      exact le_of_mul_le_mul_right h1 (norm_pos_iff.2 h)

/-- `G` is the weak gradient of `h`. -/
def WG (h : Eu d → ℝ) (G : Eu d → Eu d) : Prop :=
  ∀ (i : Fin d) (φ : Eu d → ℝ), Smooth φ → HasCompactSupport φ →
    ∫ x, h x * pd i φ x = -∫ x, G x i * φ x

/-- The critical Sobolev exponent. -/
noncomputable def ps (d : ℕ) : ℝ≥0∞ := ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2))

/-- `h` belongs to the homogeneous Sobolev space and the integral of `|∇h|²` is at most `D`. -/
def Hom (h : Eu d → ℝ) (D : ℝ) : Prop :=
  MemLp h (ps d) volume ∧ ∃ G : Eu d → Eu d, MemLp G 2 volume ∧ WG h G ∧ ∫ x, ‖G x‖ ^ 2 ≤ D

lemma Hom.mono {h : Eu d → ℝ} {D D' : ℝ} (H : Hom h D) (hD : D ≤ D') : Hom h D' := by
  obtain ⟨h1, G, h2, h3, h4⟩ := H; exact ⟨h1, G, h2, h3, h4.trans hD⟩

lemma Hom.nonneg {h : Eu d → ℝ} {D : ℝ} (H : Hom h D) : 0 ≤ D := by
  obtain ⟨_, G, _, _, h4⟩ := H; exact (integral_nonneg fun _ => by positivity).trans h4

lemma wg_smooth {f : Eu d → ℝ} (h : Smooth f) : WG f (grad f) := fun i _ hφ hc => ibp hφ hc h i

lemma sqrt_eLp {E : Type*} [NormedAddCommGroup E] {G : Eu d → E} (h : MemLp G 2 volume) :
    eLpNorm G 2 volume = ENNReal.ofReal (√(∫ x, ‖G x‖ ^ 2)) := by
  rw [h.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp [Real.sqrt_eq_rpow]

lemma memLp_of_sq {E : Type*} [NormedAddCommGroup E] {G : Eu d → E} (hm : AEStronglyMeasurable G volume)
    (h : Integrable fun x => ‖G x‖ ^ 2) : MemLp G 2 volume :=
  (memLp_two_iff_integrable_sq_norm hm).2 h

/-- The constant in the Sobolev inequality. -/
noncomputable def sobC (d : ℕ) : ℝ≥0 :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Eu d)) 2

lemma sob_cpt (hd : 3 ≤ d) {u : Eu d → ℝ} (h : Smooth u) (hc : HasCompactSupport u) :
    eLpNorm u (ps d) volume ≤ sobC d * ENNReal.ofReal (√(∫ x, gsq u x)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have e : ps d = ((Real.toNNReal (2 * (d : ℝ) / ((d : ℝ) - 2)) : ℝ≥0) : ℝ≥0∞) := rfl
  have hg : MemLp (grad u) 2 volume := memLp_of_sq (grad_cont h).aestronglyMeasurable (by
    simp only [norm_grad_sq]; exact (gsq_cont h).integrable_of_hasCompactSupport (gsq_supp hc))
  have h1 := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (μ := (volume : Measure (Eu d))) (u := u) (p := 2)
    (p' := Real.toNNReal (2 * (d : ℝ) / ((d : ℝ) - 2)))
    (h.of_le (by simp)) hc (by norm_num) (by simp; omega) (by
      rw [Real.coe_toNNReal _ (div_nonneg (by positivity) (by linarith))]
      simp only [finrank_euclideanSpace, Fintype.card_fin]; push_cast
      have : (d : ℝ) - 2 ≠ 0 := by linarith
      field_simp)
  rw [e]
  refine h1.trans (le_of_eq ?_)
  congr 1
  rw [eLpNorm_congr_norm_ae (g := grad u) (h.continuous_fderiv (by simp)).aestronglyMeasurable
    (grad_cont h).aestronglyMeasurable (ae_of_all _ fun x => norm_fderiv u x)]
  simp only [← norm_grad_sq]
  exact sqrt_eLp hg

lemma gsq_mul {φ ψ : Eu d → ℝ} (h : Smooth φ) (h' : Smooth ψ) (x : Eu d) :
    gsq (fun y => φ y * ψ y) x ≤ 2 * (φ x ^ 2 * gsq ψ x) + 2 * (gsq φ x * ψ x ^ 2) := by
  simp only [gsq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pd_mul (h.diff x) (h'.diff x)]
  nlinarith [_root_.sq_nonneg (φ x * pd i ψ x - ψ x * pd i φ x)]

/-- The Sobolev inequality for smooth functions whose squares grow quadratically. -/
lemma sob_smooth (hd : 3 ≤ d) {u : Eu d → ℝ} (h : Smooth u) {A D : ℝ} (hg : Grow volume (fun x => u x ^ 2) A)
    (hi : Integrable (gsq u)) (hD : ∫ x, gsq u x ≤ D) :
    eLpNorm u (ps d) volume ≤ sobC d * ENNReal.ofReal (√(2 * D)) := by
  have h1 : ∀ T : ℕ, 0 < T → eLpNorm (fun x => lc T x * u x) (ps d) volume ≤
      sobC d * ENNReal.ofReal (√(2 * D + 2 * (9 * chiM d * A / T))) := fun T hT => by
    have hs : Smooth fun x => lc T x * u x := (lc_smooth T).mul h
    refine (sob_cpt hd hs (lc_supp T).mul_right).trans ?_
    gcongr
    have i1 : Integrable fun x => gsq (lc T) x * u x ^ 2 :=
      int_cs (gsq_cont (lc_smooth T)) (gsq_supp (lc_supp T)) (h.pow 2).continuous
    calc _ ≤ ∫ x, (2 * gsq u x + 2 * (gsq (lc T) x * u x ^ 2)) := by
          refine integral_mono ((gsq_cont hs).integrable_of_hasCompactSupport (gsq_supp (lc_supp T).mul_right))
            ((hi.const_mul 2).add (i1.const_mul 2)) fun x => (gsq_mul (lc_smooth T) h x).trans ?_
          have : lc T x ^ 2 * gsq u x ≤ gsq u x :=
            mul_le_of_le_one_left (gsq_nonneg _ _) (pow_le_one₀ (lc_nonneg T x) (lc_le_one T x))
          linarith
      _ = 2 * (∫ x, gsq u x) + 2 * ∫ x, gsq (lc T) x * u x ^ 2 := by
          rw [integral_add (hi.const_mul 2) (i1.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ _ := by have := hg.lc_cost hT; linarith
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun T x => lc T x * u x)
    (fun T => ((lc_smooth T).mul h).continuous.aestronglyMeasurable) u
    h.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using (lc_tendsto x).mul_const (u x))).trans ?_
  have h2 : Tendsto (fun T : ℕ => (sobC d : ℝ≥0∞) * ENNReal.ofReal (√(2 * D + 2 * (9 * chiM d * A / T)))) atTop
      (𝓝 (sobC d * ENNReal.ofReal (√(2 * D + 2 * 0)))) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.coe_ne_top)
    refine (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp ?_)
    exact ((tendsto_const_div_atTop_nhds_zero_nat _).const_mul _).const_add _
  rw [mul_zero, add_zero] at h2
  rw [← h2.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop 0] with T hT using h1 T hT

/-- Weak compactness of balls in a Hilbert space, along an ultrafilter. -/
lemma weak_cpt {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (𝒰 : Ultrafilter ι) (g : ι → H) {c : ℝ} (h : ∀ c' > c, ∀ᶠ n in 𝒰, ‖g n‖ ≤ c') :
    ∃ G : H, ‖G‖ ≤ c ∧ ∀ Φ : H, Tendsto (fun n => ⟪g n, Φ⟫) 𝒰 (𝓝 ⟪G, Φ⟫) := by
  let ℓ : ι → WeakDual ℝ H := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (g n))
  have hℓ : ∀ n Φ, ℓ n Φ = ⟪g n, Φ⟫ := fun n Φ => rfl
  have h1 := WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ H) (c + 1)
  have h2 : ∀ᶠ n in 𝒰, ℓ n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) (c + 1) := by
    filter_upwards [h (c + 1) (by linarith)] with n hn
    simpa [ℓ] using hn
  obtain ⟨L, hL, hlim⟩ := h1.ultrafilter_le_nhds (𝒰.map ℓ) (le_principal_iff.2 h2)
  have hlim' : Tendsto ℓ 𝒰 (𝓝 L) := hlim
  let G := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual L)
  have hG : ∀ Φ, ⟪G, Φ⟫ = L Φ := fun Φ => InnerProductSpace.toDual_symm_apply
  refine ⟨G, le_of_forall_gt_imp_ge_of_dense fun c' hc' => ?_, fun Φ => ?_⟩
  · have h3 := (WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ H) c').isClosed.mem_of_tendsto hlim'
      (by filter_upwards [h c' hc'] with n hn; simpa [ℓ] using hn)
    have h4 : ‖WeakDual.toStrongDual L‖ ≤ c' := by simpa using h3
    simpa [G] using h4
  · rw [hG]; simp only [← hℓ]
    exact ((WeakDual.eval_continuous Φ).tendsto L).comp hlim'

/-- Almost everywhere convergence and a bound in `L²` give convergence in `L¹` on a set of finite
measure. -/
lemma l1_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {u : ℕ → α → ℝ} {C : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (u n) μ) (hi : ∀ n, Integrable (fun x => u n x ^ 2) μ)
    (hC : ∀ n, ∫ x, u n x ^ 2 ∂μ ≤ C) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |u n x| ∂μ) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (integral_nonneg fun x => by positivity).trans (hC 0)
  have hmin : ∀ M : ℝ, 0 < M → Tendsto (fun n => ∫ x, min |u n x| M ∂μ) atTop (𝓝 0) := fun M hM => by
    have := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun n x => min |u n x| M) (f := fun _ => 0)
      (fun _ => M) (fun n => ((hm n).norm.aemeasurable.min aemeasurable_const).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hM.le)]; exact min_le_right _ _)
      (by filter_upwards [hlim] with x hx
          have := (hx.abs).min (tendsto_const_nhds (x := M))
          rwa [abs_zero, min_eq_left hM.le] at this)
    simpa using this
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set M := 2 * (C + 1) / ε with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hmin M hM0)) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero] at h1 ⊢
  rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hmi : Integrable (fun x => min |u n x| M) μ :=
    (integrable_const M).mono' ((hm n).norm.aemeasurable.min aemeasurable_const).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hM0.le)]; exact min_le_right _ _)
  have h2 : ∫ x, |u n x| ∂μ ≤ ∫ x, (min |u n x| M + u n x ^ 2 / M) ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hmi.add ((hi n).div_const M))
      (ae_of_all _ fun x => ?_)
    beta_reduce
    rcases le_total |u n x| M with h | h
    · rw [min_eq_left h]; have : 0 ≤ u n x ^ 2 / M := by positivity
      linarith
    · rw [min_eq_right h]
      have : |u n x| ≤ u n x ^ 2 / M := by rw [le_div_iff₀ hM0, ← sq_abs, pow_two]; gcongr
      linarith
  rw [integral_add hmi ((hi n).div_const M), integral_div] at h2
  have h3 : (∫ x, u n x ^ 2 ∂μ) / M ≤ C / M := div_le_div_of_nonneg_right (hC n) hM0.le
  have h4 : C / M < ε / 2 := by rw [hM, div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  linarith [le_abs_self (∫ x, min |u n x| M ∂μ)]

end PartialCubeProfiles
