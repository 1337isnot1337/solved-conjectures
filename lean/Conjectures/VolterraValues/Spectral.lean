import Conjectures.VolterraValues.Psh
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Complex.AbsMax

/-!
# From operators to plurisubharmonic functions

(b) ⇒ (c) of Theorem 1, on every nontrivial complex Banach space. The logarithm of the spectral
radius of a holomorphic operator function is plurisubharmonic (Vesentini), and for compact values
the points where the spectrum is `{0}` form a relatively closed set.
-/

open Set Metric Filter Topology

namespace VolterraValues

section Radius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The functions `2⁻ᵏ log ‖a ^ 2ᵏ‖`. -/
noncomputable def radSeq (k : ℕ) (a : A) : EReal :=
  (((1 / 2) ^ k : ℝ) : EReal) * ENNReal.log ‖a ^ 2 ^ k‖ₑ

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
lemma radSeq_eq (k : ℕ) (a : A) :
    radSeq k a = ENNReal.log ((‖a ^ 2 ^ k‖₊ : ENNReal) ^ (1 / ((2 ^ k : ℕ) : ℝ))) := by
  rw [ENNReal.log_rpow, radSeq, enorm_eq_nnnorm]
  congr 3
  push_cast
  rw [div_pow, one_pow]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
lemma radSeq_antitone (a : A) : Antitone fun k => radSeq k a := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [radSeq_eq, radSeq_eq]
  refine ENNReal.log_monotone ?_
  have h1 : (‖a ^ 2 ^ (k + 1)‖₊ : ENNReal) ≤ (‖a ^ 2 ^ k‖₊ : ENNReal) ^ (2 : ℝ) := by
    rw [ENNReal.rpow_ofNat, ← ENNReal.coe_pow, ENNReal.coe_le_coe, pow_succ 2 k, pow_mul, sq, sq]
    exact nnnorm_mul_le _ _
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul]
  congr 1
  push_cast
  rw [pow_succ]; field_simp

lemma iInf_radSeq (a : A) : ⨅ k, radSeq k a = ENNReal.log (spectralRadius ℂ a) := by
  have h1 : Tendsto (fun k => radSeq k a) atTop (𝓝 (ENNReal.log (spectralRadius ℂ a))) := by
    simp only [radSeq_eq]
    refine (ENNReal.continuous_log.tendsto _).comp ?_
    exact (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius a).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact tendsto_nhds_unique (tendsto_atTop_iInf (radSeq_antitone a)) h1

/-- **Vesentini's theorem.** The logarithm of the spectral radius of a holomorphic function with
values in a Banach algebra is plurisubharmonic (or `-∞`). -/
theorem psh_log_spectralRadius {f : E → A} {D : Set E} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) :
    PSH (fun z => ENNReal.log (spectralRadius ℂ (f z))) D := by
  simp only [← iInf_radSeq]
  refine psh_iInf (fun k => ?_) fun z => radSeq_antitone (f z)
  exact (psh_log_norm hD (hf.pow (2 ^ k))).const_mul (by positivity)

lemma log_spectralRadius_eq_bot_iff [Nontrivial A] (a : A) :
    ENNReal.log (spectralRadius ℂ a) = ⊥ ↔ spectrum ℂ a = {0} := by
  rw [ENNReal.log_eq_bot_iff, spectralRadius]
  simp only [ENNReal.iSup_eq_zero, ENNReal.coe_eq_zero, nnnorm_eq_zero,
    quasispectrum_eq_spectrum_union_zero ℂ a]
  constructor
  · intro h
    exact Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨spectrum.nonempty a, fun x hx => h x (Or.inl hx)⟩
  · intro h x hx
    rw [h, union_self] at hx; exact hx

end Radius

section Compact

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The eigenvalues of a compact operator outside a disc about `0` form a finite set. -/
lemma finite_eigenvalues {T : H →L[ℂ] H} (hT : IsCompactOperator T) {δ : ℝ} (hδ : 0 < δ) :
    {μ : ℂ | δ ≤ ‖μ‖ ∧ Module.End.HasEigenvalue (T : Module.End ℂ H) μ}.Finite := by
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  let μ : ℕ → ℂ := fun n => (e n : ℂ)
  have hμinj : Function.Injective μ := Subtype.val_injective.comp e.injective
  have hμδ : ∀ n, δ ≤ ‖μ n‖ := fun n => (e n).2.1
  choose x hx using fun n => (e n).2.2.exists_hasEigenvector
  have hTx : ∀ n, T (x n) = μ n • x n := fun n => (hx n).apply_eq_smul
  have hli : LinearIndependent ℂ x :=
    Module.End.eigenvectors_linearIndependent' (T : Module.End ℂ H) μ hμinj x hx
  let V : ℕ → Submodule ℂ H := fun n => Submodule.span ℂ (x '' Set.Iio n)
  have hVmono : Monotone V := fun m n hmn => Submodule.span_mono (image_mono (Iio_subset_Iio hmn))
  have hfin : ∀ n, FiniteDimensional ℂ (V n) := fun n =>
    FiniteDimensional.span_of_finite ℂ ((Set.finite_Iio n).image x)
  have hTV : ∀ n, ∀ y ∈ V n, T y ∈ V n := by
    intro n y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      rw [hTx]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  have hTμ : ∀ n, ∀ y ∈ V (n + 1), T y - μ n • y ∈ V n := by
    intro n y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      rw [hTx, ← sub_smul]
      rcases (Nat.lt_succ_iff_lt_or_eq.1 hi) with h | rfl
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
      · rw [sub_self, zero_smul]; exact Submodule.zero_mem _
    | zero => rw [map_zero, smul_zero, sub_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
      rw [map_add, smul_add, add_sub_add_comm]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      rw [map_smul, smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ ha
  -- the sequence from Riesz's lemma
  have hy : ∀ n, ∃ y ∈ V (n + 1), ‖y‖ ≤ 3 ∧ ∀ w ∈ V n, 1 ≤ ‖y - w‖ := by
    intro n
    have h₁ : IsClosed ((V n).comap (V (n + 1)).subtype : Set (V (n + 1))) :=
      (V n).closed_of_finiteDimensional.preimage continuous_subtype_val
    have h₂ : ∃ y : V (n + 1), y ∉ (V n).comap (V (n + 1)).subtype :=
      ⟨⟨x n, Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩⟩, fun h =>
        hli.notMem_span_image (s := Set.Iio n) (x := n) (by simp) h⟩
    obtain ⟨⟨y, hyV⟩, hyn, hyw⟩ := riesz_lemma_of_norm_lt (c := (2 : ℂ)) (R := 3) (by simp)
      (by simp; norm_num) h₁ h₂
    exact ⟨y, hyV, hyn, fun w hw => hyw ⟨w, hVmono (Nat.le_succ n) hw⟩ hw⟩
  choose y hyV hyn hyw using hy
  obtain ⟨K, hK, hKs⟩ := hT.image_subset_compact_of_bounded (𝕜₁ := ℂ) (σ₁₂ := RingHom.id ℂ)
    (f := (T : H →ₗ[ℂ] H)) (S := closedBall 0 3) isBounded_closedBall
  obtain ⟨p, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun n => T (y n)) fun n =>
    hKs ⟨y n, mem_closedBall_zero_iff.2 (hyn n), rfl⟩
  have hsep : ∀ m n, m < n → δ ≤ dist (T (y n)) (T (y m)) := by
    intro m n hmn
    have hμ0 : μ n ≠ 0 := norm_pos_iff.1 (hδ.trans_le (hμδ n))
    set w := (T (y n) - μ n • y n) - T (y m) with hw
    have hwV : w ∈ V n := Submodule.sub_mem _ (hTμ n _ (hyV n))
      (hVmono (Nat.succ_le_of_lt hmn) (hTV _ _ (hyV m)))
    have h1 := hyw n (-((μ n)⁻¹ • w)) (Submodule.neg_mem _ (Submodule.smul_mem _ _ hwV))
    have h2 : T (y n) - T (y m) = μ n • (y n - -((μ n)⁻¹ • w)) := by
      rw [sub_neg_eq_add, smul_add, smul_inv_smul₀ hμ0, hw]; abel
    rw [dist_eq_norm, h2, norm_smul]
    calc δ ≤ ‖μ n‖ := hμδ n
      _ = ‖μ n‖ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq δ hδ
  exact absurd (hN (N + 1) (Nat.le_succ N) N le_rfl) (not_lt.2 (hsep _ _ (hφ (Nat.lt_succ_self N))))

/-- Near an operator that is compact and is not a Volterra operator there are no operators with
spectrum `{0}`. -/
theorem eventually_not_quasinilpotent [CompleteSpace H] {T₀ : H →L[ℂ] H} (hT₀ : IsCompactOperator T₀)
    [Nontrivial H] (hne : spectrum ℂ T₀ ≠ {0}) :
    ∀ᶠ T : H →L[ℂ] H in 𝓝 T₀, spectrum ℂ T ≠ {0} := by
  -- a nonzero eigenvalue
  obtain ⟨lam, hlam, hlam0⟩ : ∃ lam ∈ spectrum ℂ T₀, lam ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨spectrum.nonempty T₀, h⟩)
  obtain ⟨x, hx⟩ := ((hT₀.hasEigenvalue_iff_mem_spectrum hlam0).2 hlam).exists_hasEigenvector
  have hTx : T₀ x = lam • x := hx.apply_eq_smul
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx.2
  have hl : 0 < ‖lam‖ := norm_pos_iff.2 hlam0
  -- a circle in the resolvent set
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ : ∃ r ∈ Ioo 0 (‖lam‖ / 2), r ∉ (fun μ => dist μ lam) ''
      {μ : ℂ | ‖lam‖ / 2 ≤ ‖μ‖ ∧ Module.End.HasEigenvalue (T₀ : Module.End ℂ H) μ} := by
    have h1 := ((finite_eigenvalues hT₀ (half_pos hl)).image fun μ => dist μ lam)
    obtain ⟨r, h2, h3⟩ := ((Ioo_infinite (half_pos hl)).sdiff h1).nonempty
    exact ⟨r, h2, h3⟩
  have hbig : ∀ μ ∈ closedBall lam r, ‖lam‖ / 2 ≤ ‖μ‖ := fun μ hμ => by
    have h1 := norm_sub_norm_le lam μ
    rw [norm_sub_rev, ← dist_eq_norm] at h1
    linarith [mem_closedBall.1 hμ]
  have hres : ∀ μ ∈ sphere lam r, IsUnit (algebraMap ℂ (H →L[ℂ] H) μ - T₀) := by
    intro μ hμ
    have h1 := hbig μ (sphere_subset_closedBall hμ)
    have h2 : μ ≠ 0 := norm_pos_iff.1 ((half_pos hl).trans_le h1)
    rcases hT₀.hasEigenvalue_or_mem_resolventSet h2 with h | h
    · exact absurd ⟨μ, ⟨h1, h⟩, hμ⟩ hr
    · exact h
  -- uniform convergence of the resolvents on the circle
  have hunif : ∀ᶠ T : H →L[ℂ] H in 𝓝 T₀, ∀ μ ∈ sphere lam r,
      ‖(μ - lam) • (Ring.inverse (algebraMap ℂ (H →L[ℂ] H) μ - T)) x - x‖ < ‖x‖ := by
    refine (isCompact_sphere lam r).eventually_forall_of_forall_eventually fun μ hμ => ?_
    obtain ⟨U, hU⟩ := hres μ hμ
    have h1 : ContinuousAt (fun p : (H →L[ℂ] H) × ℂ =>
        Ring.inverse (algebraMap ℂ (H →L[ℂ] H) p.2 - p.1)) (T₀, μ) := by
      refine ContinuousAt.comp (g := Ring.inverse) (x := (T₀, μ))
        (f := fun p : (H →L[ℂ] H) × ℂ => algebraMap ℂ (H →L[ℂ] H) p.2 - p.1) ?_ (by fun_prop)
      rw [← hU]; exact NormedRing.inverse_continuousAt U
    have h2 : ContinuousAt (fun p : (H →L[ℂ] H) × ℂ =>
        ‖(p.2 - lam) • (Ring.inverse (algebraMap ℂ (H →L[ℂ] H) p.2 - p.1)) x - x‖) (T₀, μ) := by
      refine (((continuousAt_snd.sub continuousAt_const).smul
        (h1.clm_apply continuousAt_const)).sub continuousAt_const).norm
    refine h2.eventually_lt_const ?_
    have h3 : (algebraMap ℂ (H →L[ℂ] H) μ - T₀) x = (μ - lam) • x := by
      rw [sub_apply, hTx, sub_smul, Algebra.algebraMap_eq_smul_one]; rfl
    have h4 : (Ring.inverse (algebraMap ℂ (H →L[ℂ] H) μ - T₀)) ((μ - lam) • x) = x := by
      rw [← h3, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (hres μ hμ)]; rfl
    rw [map_smul] at h4
    beta_reduce
    rw [h4, sub_self, norm_zero]
    exact hx0
  filter_upwards [hunif] with T hT hspec
  -- the maximum principle
  have hu : ∀ μ ∈ closedBall lam r, IsUnit (algebraMap ℂ (H →L[ℂ] H) μ - T) := fun μ hμ => by
    by_contra h
    have h1 : μ ∈ spectrum ℂ T := h
    rw [hspec] at h1
    have h2 := hbig μ hμ
    rw [mem_singleton_iff.1 h1, norm_zero] at h2
    linarith
  set g : ℂ → H := fun μ => (μ - lam) • (Ring.inverse (algebraMap ℂ (H →L[ℂ] H) μ - T)) x - x with hg
  have hgd : DifferentiableOn ℂ g (closedBall lam r) := by
    refine DifferentiableOn.sub_const (DifferentiableOn.fun_smul (by fun_prop) ?_) _
    refine DifferentiableOn.clm_apply (fun μ hμ => ?_) (differentiableOn_const _)
    refine DifferentiableWithinAt.inverse ?_ (hu μ hμ)
    refine DifferentiableWithinAt.sub_const ?_ T
    exact (Algebra.linearMap ℂ (H →L[ℂ] H)).toContinuousLinearMap.differentiableAt.differentiableWithinAt
  obtain ⟨μ₀, hμ₀, hmax⟩ := (isCompact_sphere lam r).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 hr0.le) (hgd.continuousOn.mono sphere_subset_closedBall).norm
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball lam r) isBounded_ball (f := g)
    (C := ‖g μ₀‖) (DifferentiableOn.diffContOnCl (hgd.mono closure_ball_subset_closedBall))
    (fun μ hμ => hmax (by rwa [frontier_ball _ hr0.ne'] at hμ)) (subset_closure (mem_ball_self hr0))
  have h2 : ‖g lam‖ = ‖x‖ := by simp [hg]
  rw [h2] at h1
  exact absurd (hT μ₀ hμ₀) (not_lt.2 h1)

/-- **(b) ⇒ (c) of Theorem 1**, on an arbitrary nontrivial complex Banach space. The function
`v` is the logarithm of the spectral radius. -/
theorem volterra_values_psh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace H]
    [Nontrivial H] {D : Set E} (hD : IsOpen D) {T : E → H →L[ℂ] H} (hT : IsHolCompact T D) :
    IsOpen (D \ {z | z ∈ D ∧ IsVolterra (T z)}) ∧
      ∃ v : E → EReal, PSH v D ∧ {z | z ∈ D ∧ IsVolterra (T z)} = {z | z ∈ D ∧ v z = ⊥} := by
  refine ⟨?_, fun z => ENNReal.log (spectralRadius ℂ (T z)), psh_log_spectralRadius hD hT.1, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hzP⟩
    have h1 : spectrum ℂ (T z) ≠ {0} := fun h => hzP ⟨hz, hT.2 z hz, h⟩
    have h2 := (hT.1.continuousOn.continuousAt (hD.mem_nhds hz)).eventually
      (eventually_not_quasinilpotent (hT.2 z hz) h1)
    filter_upwards [h2, hD.mem_nhds hz] with w hw hwD
    exact ⟨hwD, fun h => hw h.2.2⟩
  · ext z
    refine and_congr_right fun hz => ?_
    rw [log_spectralRadius_eq_bot_iff]
    exact ⟨fun h => h.2, fun h => ⟨hT.2 z hz, h⟩⟩

end Compact

end VolterraValues
