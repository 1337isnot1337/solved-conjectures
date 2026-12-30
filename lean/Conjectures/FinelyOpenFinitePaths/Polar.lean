import Conjectures.FinelyOpenFinitePaths.Mollify
import Conjectures.FinelyOpenFinitePaths.Tail

/-!
# Polar sets and curves of finite length

For a polar set `Z` there is a lower semicontinuous function `ρ` in `L²` whose integral with respect
to arc length is infinite over every curve that ends in `Z` and starts outside some set of measure
zero.  The function `ρ` is built from the gradients of the logarithms of mollified superharmonic
functions.
-/

open MeasureTheory Set Filter Metric Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian Gradient

namespace FinelyOpenFinitePaths

variable {n : ℕ} {p : Eu n → EReal}

lemma SuperharmonicOn.locallyIntegrable (hp : SuperharmonicOn p univ) :
    LocallyIntegrable fun y => (p y).toReal := fun z =>
  ⟨ball z 1, isOpen_ball.mem_nhds (mem_ball_self one_pos), hp.integrableOn isBounded_ball⟩

lemma average_mol_le (hp : SuperharmonicOn p univ) (k : ℕ) (z : Eu n) {r : ℝ} (hr : 0 < r) :
    ⨍ y in closedBall z r, mol k (fun y => (p y).toReal) y ≤ mol k (fun y => (p y).toReal) z := by
  set g : Eu n → ℝ := fun y => (p y).toReal with hg
  set B := closedBall z r with hB
  have hloc := hp.locallyIntegrable
  set O := ball z (r + 1) with hO
  set g' : Eu n → ℝ := O.indicator g with hg'
  have hg'i : Integrable g' := (integrable_indicator_iff measurableSet_ball).2
    (hp.integrableOn isBounded_ball)
  have hgg : ∀ y ∈ B, ∀ t, ker k t * g (y - t) = ker k t * g' (y - t) := by
    intro y hy t
    rcases le_or_gt (eps k) ‖t‖ with h | h
    · simp [ker_eq_zero h]
    · rw [hg', indicator_of_mem]
      rw [hO, mem_ball, dist_eq_norm]
      rw [hB, mem_closedBall, dist_eq_norm] at hy
      calc ‖y - t - z‖ = ‖(y - z) - t‖ := by congr 1; abel
        _ ≤ ‖y - z‖ + ‖t‖ := norm_sub_le _ _
        _ < r + 1 := by linarith [eps_le_one k]
  have hF : Integrable (fun q : Eu n × Eu n => ker k q.2 * g' (q.1 - q.2))
      ((volume.restrict B).prod volume) := by
    have h := (integrable_ker k).convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hg'i
      (μ := (volume : Measure (Eu n))) (ν := volume)
    refine h.mono_measure ?_
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hv : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ hr).ne' (isCompact_closedBall z r).measure_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hv]
  calc ∫ y in B, mol k g y = ∫ y in B, ∫ t, ker k t * g' (y - t) :=
        setIntegral_congr_fun measurableSet_closedBall fun y hy =>
          integral_congr_ae (Eventually.of_forall (hgg y hy))
    _ = ∫ t, ∫ y in B, ker k t * g' (y - t) := integral_integral_swap hF
    _ ≤ ∫ t, volume.real B * (ker k t * g (z - t)) := by
        refine integral_mono_ae hF.integral_prod_right ((integrable_ker_mul k hloc z).const_mul _) ?_
        have hfin : ∀ᵐ t, p (z - t) ≠ ⊤ :=
          (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae hp.ae_ne_top
        filter_upwards [hfin] with t ht
        have h1 : ∫ y in B, ker k t * g' (y - t) = ∫ y in B, ker k t * g (y - t) :=
          setIntegral_congr_fun measurableSet_closedBall fun y hy => (hgg y hy t).symm
        have h2 : ∫ y in B, g (y - t) = ∫ y in closedBall (z - t) r, g y := by
          have := (measurePreserving_sub_right (volume : Measure (Eu n)) t).setIntegral_preimage_emb
            (measurableEmbedding_subRight t) g (closedBall (z - t) r)
          rw [← this]
          congr 2
          ext y; simp [hB, dist_eq_norm]
        have h3 := (hp.mean_le (z - t) r hr (subset_univ _) ht).2.2
        have hv' : volume.real (closedBall (z - t) r) = volume.real B := by
          rw [Measure.real, Measure.real, Measure.addHaar_closedBall_center,
            hB, Measure.addHaar_closedBall_center volume z]
        rw [setAverage_eq, smul_eq_mul, hv', inv_mul_le_iff₀ hv] at h3
        rw [h1, integral_const_mul, h2]
        calc _ ≤ ker k t * (volume.real B * (p (z - t)).toReal) :=
              mul_le_mul_of_nonneg_left h3 (ker_nonneg k t)
          _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; rfl

lemma lap_mol_nonpos (hn : 1 ≤ n) (hp : SuperharmonicOn p univ) (k : ℕ) (z : Eu n) :
    Δ (mol k fun y => (p y).toReal) z ≤ 0 :=
  laplacian_nonpos hn (contDiff_mol k hp.locallyIntegrable (m := 2))
    fun _ hr => average_mol_le hp k z hr

lemma exists_lower_bound (hp : SuperharmonicOn p univ) {K : Set (Eu n)} (hK : IsCompact K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ y ∈ K, (-c : ℝ) ≤ p y := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨a, ha, hmin⟩ := (hp.lsc.mono (subset_univ K)).exists_isMinOn hne hK
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (c : EReal) ≤ p a := by
    obtain ⟨c, -, hc⟩ := EReal.lt_iff_exists_real_btwn.1
      (bot_lt_iff_ne_bot.2 (hp.ne_bot a (mem_univ _)))
    exact ⟨c, hc.le⟩
  refine ⟨max (-c) 0, le_max_right _ _, fun y hy => le_trans ?_ (hc.trans (hmin hy))⟩
  exact_mod_cast neg_le.1 (le_max_left _ _)

/-- The mollifications tend to `∞` where the function is `∞`. -/
lemma tendsto_mol_top (hp : SuperharmonicOn p univ) {z : Eu n} (hz : p z = ⊤) :
    Tendsto (fun k => mol k (fun y => (p y).toReal) z) atTop atTop := by
  refine tendsto_atTop.2 fun C => ?_
  have h1 : ∀ᶠ y in 𝓝 z, (C : EReal) < p y :=
    lowerSemicontinuousOn_univ_iff.1 hp.lsc z C
      (show (C : EReal) < p z by rw [hz]; exact EReal.coe_lt_top C)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [tendsto_eps.eventually_lt_const hδ] with k hk
  refine le_mol hp.locallyIntegrable ?_
  filter_upwards [hp.ae_ne_top] with y hy hy'
  have := hball y (ball_subset_ball hk.le hy')
  rw [← EReal.coe_toReal hy (hp.ne_bot y (mem_univ _))] at this
  exact (EReal.coe_lt_coe_iff.1 this).le

/-- The logarithmic gradient of a positive superharmonic function is in `L²`, with a bound that
depends only on the cutoff function `χ`. -/
lemma log_gradient_bound {Q χ : Eu n → ℝ} (hQ : ContDiff ℝ 2 Q) (hΔ : ∀ y, Δ Q y ≤ 0)
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (hpos : ∀ y ∈ tsupport χ, 0 < Q y) :
    ∑ i, ∫ y, (χ y * (Q y)⁻¹ * fderiv ℝ Q y (ev i)) ^ 2 ≤
      ∑ i, ∫ y, 4 * (fderiv ℝ χ y (ev i)) ^ 2 := by
  set ψ : Eu n → ℝ := fun y => χ y ^ 2 * (Q y)⁻¹ with hψ
  have hψs : tsupport ψ ⊆ tsupport χ := by
    refine closure_mono fun y hy => ?_
    rw [Function.mem_support] at hy ⊢
    contrapose! hy
    simp [hψ, hy]
  have hψC : ContDiff ℝ 2 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact (hχ.contDiffAt.pow 2).mul (hQ.contDiffAt.inv (hpos y hy).ne')
    · have : ψ =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hψs h)
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hψc : HasCompactSupport ψ := hc.mono' ((subset_tsupport ψ).trans hψs)
  have h0 : ∫ y, Q y * Δ ψ y ≤ 0 := by
    rw [integral_mul_lap_comm hQ hψC hψc]
    refine integral_nonpos fun y => ?_
    by_cases hy : y ∈ tsupport χ
    · exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (hpos y hy).le)) (hΔ y)
    · simp [hψ, image_eq_zero_of_notMem_tsupport hy]
  rw [integral_mul_lap (hQ.of_le (by norm_num)) hψC hψc, neg_nonpos] at h0
  have hcQ : ∀ i, Continuous fun y => fderiv ℝ Q y (ev i) := fun i =>
    (hQ.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hcχ : ∀ i, Continuous fun y => fderiv ℝ χ y (ev i) := fun i =>
    (hχ.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hχQ : Continuous fun y => χ y * (Q y)⁻¹ := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact hχ.continuous.continuousAt.mul (hQ.continuous.continuousAt.inv₀ (hpos y hy).ne')
    · have : (fun y => χ y * (Q y)⁻¹) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with w hw
        rw [hw]; simp
      exact continuousAt_const.congr this.symm
  have hI1 : ∀ i, Integrable fun y => (χ y * (Q y)⁻¹ * fderiv ℝ Q y (ev i)) ^ 2 := fun i => by
    refine ((hχQ.mul (hcQ i)).pow 2).integrable_of_hasCompactSupport ?_
    refine hc.mono fun y hy => ?_
    rw [Function.mem_support] at hy ⊢
    contrapose! hy
    simp [hy]
  have hI2 : ∀ i, Integrable fun y => 4 * (fderiv ℝ χ y (ev i)) ^ 2 := fun i => by
    refine (continuous_const.mul ((hcχ i).pow 2)).integrable_of_hasCompactSupport ?_
    refine (hc.fderiv_apply ℝ (ev i)).mono fun y hy => ?_
    rw [Function.mem_support] at hy ⊢
    contrapose! hy
    simp [hy]
  have hI3 : ∀ i, Integrable fun y => fderiv ℝ Q y (ev i) * fderiv ℝ ψ y (ev i) := fun i =>
    ((hcQ i).mul ((hψC.continuous_fderiv two_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hψc.fderiv_apply ℝ (ev i)).mul_left
  have key : ∀ i y, (χ y * (Q y)⁻¹ * fderiv ℝ Q y (ev i)) ^ 2 +
      2 * (fderiv ℝ Q y (ev i) * fderiv ℝ ψ y (ev i)) ≤ 4 * (fderiv ℝ χ y (ev i)) ^ 2 := by
    intro i y
    by_cases hy : y ∈ tsupport χ
    · have hq := (hpos y hy).ne'
      have hd : fderiv ℝ ψ y (ev i) = 2 * χ y * fderiv ℝ χ y (ev i) * (Q y)⁻¹ -
          χ y ^ 2 * ((Q y)⁻¹ ^ 2 * fderiv ℝ Q y (ev i)) := by
        have e1 := ((hχ.differentiable two_ne_zero) y).hasFDerivAt.pow 2
        have e2 := (hasDerivAt_inv hq).comp_hasFDerivAt y
          ((hQ.differentiable two_ne_zero) y).hasFDerivAt
        refine (congrArg (· (ev i)) (e1.mul e2).fderiv).trans ?_
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Function.comp, nsmul_eq_mul]
        simp
        ring
      rw [hd]
      nlinarith [sq_nonneg (χ y * (Q y)⁻¹ * fderiv ℝ Q y (ev i) - 2 * fderiv ℝ χ y (ev i))]
    · have h1 : fderiv ℝ ψ y = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hy (hψs (tsupport_fderiv_subset ℝ h))
      rw [h1, image_eq_zero_of_notMem_tsupport hy]
      simp
      positivity
  have hsum : (∑ i, ∫ y, (χ y * (Q y)⁻¹ * fderiv ℝ Q y (ev i)) ^ 2) +
      2 * ∑ i, ∫ y, fderiv ℝ Q y (ev i) * fderiv ℝ ψ y (ev i) ≤
      ∑ i, ∫ y, 4 * (fderiv ℝ χ y (ev i)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← integral_const_mul, ← integral_add (hI1 i) ((hI3 i).const_mul 2)]
    exact integral_mono ((hI1 i).add ((hI3 i).const_mul 2)) (hI2 i) (key i)
  linarith

/-- **Curves that end in a polar set.** For a polar set `Z` and a ball there are a lower
semicontinuous function `ρ` in `L²` and a set `N` of measure zero such that `ρ` has an infinite
integral over every Lipschitz curve in the ball that starts outside `N` and ends in `Z`. -/
theorem polar_upper_gradient (hn : 1 ≤ n) {Z : Set (Eu n)} (hZ : IsPolar Z) {M : ℝ} (hM : 0 < M) :
    ∃ (ρ : Eu n → ℝ≥0∞) (N : Set (Eu n)), LowerSemicontinuous ρ ∧ ∫⁻ y, ρ y ^ 2 ≠ ∞ ∧
      volume N = 0 ∧ ∀ (α : ℝ → Eu n) (L : ℝ≥0) (a b : ℝ), a ≤ b → LipschitzWith L α →
        (∀ s ∈ Icc a b, α s ∈ ball 0 M) → α a ∉ N → α b ∈ Z →
        (L : ℝ≥0∞) * ∫⁻ s in Icc a b, ρ (α s) = ∞ := by
  obtain ⟨p, hp, hpZ⟩ := hZ
  set g : Eu n → ℝ := fun y => (p y).toReal with hg
  have hloc := hp.locallyIntegrable
  obtain ⟨c, hc0, hc⟩ := exists_lower_bound hp (isCompact_closedBall (0 : Eu n) (M + 2))
  let χ : ContDiffBump (0 : Eu n) := ⟨M, M + 1, hM, by linarith⟩
  have hχ1 : ∀ y ∈ ball (0 : Eu n) M, χ y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  let Q : ℕ → Eu n → ℝ := fun k y => mol k g y + (c + 1)
  have hQC : ∀ k, ContDiff ℝ 2 (Q k) := fun k => (contDiff_mol k hloc (m := 2)).add contDiff_const
  have hQ1 : ∀ k, ∀ y ∈ tsupport χ, 1 ≤ Q k y := by
    intro k y hy
    rw [χ.tsupport_eq, mem_closedBall_zero_iff] at hy
    have : -c ≤ mol k g y := by
      refine le_mol hloc ?_
      filter_upwards [hp.ae_ne_top] with w hw hw'
      have h1 := hc w (by
        rw [mem_closedBall_zero_iff]
        rw [mem_ball, dist_eq_norm] at hw'
        have := norm_le_norm_add_norm_sub' w y
        have : ‖y‖ ≤ M + 1 := hy
        linarith [eps_le_one k])
      rw [← EReal.coe_toReal hw (hp.ne_bot w (mem_univ _))] at h1
      exact EReal.coe_le_coe_iff.1 h1
    change 1 ≤ mol k g y + (c + 1)
    linarith
  have hts : ∀ y ∈ ball (0 : Eu n) M, y ∈ tsupport χ := fun y hy => by
    rw [χ.tsupport_eq]
    exact ball_subset_closedBall (ball_subset_ball (by change M ≤ M + 1; linarith) hy)
  have hQΔ : ∀ k y, Δ (Q k) y ≤ 0 := by
    intro k y
    have h1 : Δ (Q k) y = Δ (mol k g) y + Δ (fun _ : Eu n => c + 1) y :=
      (contDiff_mol k hloc (m := 2)).contDiffAt.laplacian_add contDiffAt_const
    rw [h1, laplacian_const]
    simpa using lap_mol_nonpos hn hp k y
  let F : ℕ → Eu n → Eu n := fun k y => (χ y * (Q k y)⁻¹) • ∇ (Q k) y
  have hgradC : ∀ k, Continuous (∇ (Q k)) := fun k => by
    have := (hQC k).continuous_fderiv two_ne_zero
    unfold gradient
    exact (toDual ℝ (Eu n)).symm.continuous.comp this
  have hFc : ∀ k, Continuous (F k) := by
    intro k
    suffices h : Continuous fun y => χ y * (Q k y)⁻¹ from h.smul (hgradC k)
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact χ.continuous.continuousAt.mul
        ((hQC k).continuous.continuousAt.inv₀ (by linarith [hQ1 k y hy]))
    · have : (fun y => χ y * (Q k y)⁻¹) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with w hw
        rw [hw]; simp
      exact continuousAt_const.congr this.symm
  have hFs : ∀ k, HasCompactSupport (F k) := fun k => χ.hasCompactSupport.mono fun y hy => by
    rw [Function.mem_support] at hy ⊢
    contrapose! hy
    simp [F, hy]
  have hFL : ∀ k, MemLp (F k) 2 volume := fun k => (hFc k).memLp_of_hasCompactSupport (hFs k)
  set K₀ : ℝ := ∑ i, ∫ y, 4 * (fderiv ℝ χ y (ev i)) ^ 2 with hK₀
  let x : ℕ → Lp (Eu n) 2 (volume : Measure (Eu n)) := fun k => (hFL k).toLp (F k)
  have hx : ∀ k, ‖x k‖ ≤ √K₀ := by
    intro k
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have h1 : ∫ y, inner ℝ (x k y) (x k y) = ∫ y, ∑ i, (F k y i) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(hFL k).coeFn_toLp] with y hy
      rw [show x k y = F k y from hy, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∀ i, Continuous fun y => F k y i := fun i =>
      (EuclideanSpace.proj i : Eu n →L[ℝ] ℝ).continuous.comp (hFc k)
    rw [h1, integral_finsetSum]
    · refine le_trans (le_of_eq ?_) (log_gradient_bound (hQC k) (hQΔ k) (χ.contDiff (n := 2))
        χ.hasCompactSupport fun y hy => by linarith [hQ1 k y hy])
      refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [F, PiLp.smul_apply, smul_eq_mul, gradient_apply]
    · intro i _
      refine ((hcoord i).pow 2).integrable_of_hasCompactSupport ((hFs k).mono fun y hy => ?_)
      rw [Function.mem_support] at hy ⊢
      contrapose! hy
      simp [hy]
  let Lg : ℕ → Eu n → ℝ := fun k y => Real.log (Q k y)
  have hLg : ∀ k, ∀ y ∈ ball (0 : Eu n) M, HasGradientAt (Lg k) (F k y) y := by
    intro k y hy
    have hq : Q k y ≠ 0 := by linarith [hQ1 k y (hts y hy)]
    have h1 := (((hQC k).differentiable two_ne_zero) y).hasFDerivAt.log hq
    rw [hasGradientAt_iff_hasFDerivAt]
    convert h1 using 1
    simp only [F, hχ1 y hy, one_mul, map_smul]
    rw [gradient, LinearIsometryEquiv.apply_symm_apply]
  -- the convex sets of gradients of convex combinations
  let T : ℕ → Set (Lp (Eu n) 2 (volume : Measure (Eu n))) := fun j =>
    {f | ∃ (W : Eu n → ℝ) (G : Eu n → Eu n), Continuous G ∧ f =ᵐ[volume] G ∧
      ∀ y ∈ ball (0 : Eu n) M, HasGradientAt W (G y) y ∧
        (∀ a, (∀ k ≥ j, a ≤ Lg k y) → a ≤ W y) ∧ ∀ a, (∀ k ≥ j, Lg k y ≤ a) → W y ≤ a}
  have hTc : ∀ j, Convex ℝ (T j) := by
    rintro j f ⟨W, G, hG, hfG, h⟩ f' ⟨W', G', hG', hfG', h'⟩ s t hs ht hst
    refine ⟨fun y => s * W y + t * W' y, fun y => s • G y + t • G' y,
      (hG.const_smul s).add (hG'.const_smul t), ?_, fun y hy => ⟨?_, fun a ha => ?_, fun a ha => ?_⟩⟩
    · filter_upwards [Lp.coeFn_add (s • f) (t • f'), Lp.coeFn_smul s f, Lp.coeFn_smul t f', hfG,
        hfG'] with y h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5]
    · have h1 := ((h y hy).1.hasFDerivAt.const_mul s).add ((h' y hy).1.hasFDerivAt.const_mul t)
      rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
      exact h1
    · have h1 := mul_le_mul_of_nonneg_left ((h y hy).2.1 a ha) hs
      have h2 := mul_le_mul_of_nonneg_left ((h' y hy).2.1 a ha) ht
      calc a = s * a + t * a := by rw [← add_mul, hst, one_mul]
        _ ≤ _ := add_le_add h1 h2
    · have h1 := mul_le_mul_of_nonneg_left ((h y hy).2.2 a ha) hs
      have h2 := mul_le_mul_of_nonneg_left ((h' y hy).2.2 a ha) ht
      calc _ ≤ s * a + t * a := add_le_add h1 h2
        _ = a := by rw [← add_mul, hst, one_mul]
  have hTx : ∀ j, x '' Ici j ⊆ T j := by
    rintro j _ ⟨k, hk, rfl⟩
    exact ⟨Lg k, F k, hFc k, (hFL k).coeFn_toLp, fun y hy =>
      ⟨hLg k y hy, fun a ha => ha k hk, fun a ha => ha k hk⟩⟩
  obtain ⟨f, hfT, hf⟩ := exists_tail_convex x _ hx
  have hfT' : ∀ j, f j ∈ T j := fun j => convexHull_min (hTx j) (hTc j) (hfT j)
  choose W G hGc hfG hWG using hfT'
  -- the function `ρ`
  let D : ℕ → Eu n → Eu n := fun j => if j = 0 then G 0 else fun y => G j y - G (j - 1) y
  have hDc : ∀ j, Continuous (D j) := by
    intro j
    simp only [D]
    split_ifs
    · exact hGc 0
    · exact (hGc j).sub (hGc _)
  have hDsum : ∀ j y, ∑ i ∈ Finset.range (j + 1), D i y = G j y := by
    intro j y
    induction j with
    | zero => simp [D]
    | succ j ih => rw [Finset.sum_range_succ, ih]; simp [D]
  let ρ : Eu n → ℝ≥0∞ := fun y => ∑' j, ‖D j y‖ₑ
  have hGρ : ∀ j y, ‖G j y‖ₑ ≤ ρ y := fun j y => by
    rw [← hDsum]
    exact (enorm_sum_le _ _).trans (ENNReal.sum_le_tsum _)
  let P : Set (Eu n) := {y | ¬ Tendsto (fun k => mol k g y) atTop (𝓝 (g y))}
  refine ⟨ρ, P, ?_, ?_, ae_iff.1 (ae_tendsto_mol hloc), ?_⟩
  · exact lowerSemicontinuous_tsum fun j => (hDc j).enorm.lowerSemicontinuous
  · -- the `L²` bound
    have hDn : ∀ j, eLpNorm (D (j + 1)) 2 volume ≤ ENNReal.ofReal ((1 / 2) ^ j) := by
      intro j
      have h1 : eLpNorm (D (j + 1)) 2 volume = ‖f (j + 1) - f j‖ₑ := by
        rw [Lp.enorm_def]
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (f (j + 1)) (f j), hfG j, hfG (j + 1)] with y h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
        simp [D]
      rw [h1, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hf j)
    have hD0 : eLpNorm (D 0) 2 volume < ∞ := by
      have h1 : eLpNorm (D 0) 2 volume = ‖f 0‖ₑ := by
        rw [Lp.enorm_def]
        exact eLpNorm_congr_ae (by filter_upwards [hfG 0] with y h; rw [h]; simp [D])
      rw [h1]; exact enorm_lt_top
    set A : ℝ≥0∞ := ∑' j, eLpNorm (D j) 2 volume with hA
    have hAfin : A ≠ ∞ := by
      rw [hA, tsum_eq_zero_add' ENNReal.summable]
      refine ENNReal.add_ne_top.2 ⟨hD0.ne, ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hDn)⟩
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) summable_geometric_two]
      exact ENNReal.ofReal_ne_top
    have hpart : ∀ N : ℕ, ∫⁻ y, (∑ j ∈ Finset.range N, ‖D j y‖ₑ) ^ 2 ≤ A ^ 2 := by
      intro N
      have h1 : eLpNorm (fun y => ∑ j ∈ Finset.range N, ‖D j y‖) 2 volume ≤ A := by
        have h2 : (fun y => ∑ j ∈ Finset.range N, ‖D j y‖) =
            ∑ j ∈ Finset.range N, fun y => ‖D j y‖ := by ext y; simp
        rw [h2]
        refine (eLpNorm_sum_le (by norm_num)).trans ?_
        simp_rw [eLpNorm_norm _ (hDc _).aestronglyMeasurable]
        exact ENNReal.sum_le_tsum _
      have h3 := pow_le_pow_left₀ (zero_le) h1 2
      refine le_trans (le_of_eq ?_) h3
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul]
      simp only [ENNReal.toReal_ofNat, Nat.cast_ofNat, one_div, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, inv_mul_cancel₀, ENNReal.rpow_one, ENNReal.rpow_ofNat]
      refine lintegral_congr fun y => ?_
      congr 1
      rw [Real.enorm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
        ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
      simp
      exact (continuous_finsetSum _ fun j _ => (hDc j).norm).aestronglyMeasurable
    have hsup : ∀ y, ρ y ^ 2 = ⨆ N : ℕ, (∑ j ∈ Finset.range N, ‖D j y‖ₑ) ^ 2 := by
      intro y
      have hmono : Monotone fun N => (∑ j ∈ Finset.range N, ‖D j y‖ₑ) ^ 2 := fun a b hab =>
        pow_le_pow_left₀ (zero_le) (Finset.sum_le_sum_of_subset (Finset.range_mono hab)) 2
      refine tendsto_nhds_unique ?_ (tendsto_atTop_iSup hmono)
      exact (ENNReal.continuous_pow 2).tendsto _ |>.comp (ENNReal.tendsto_nat_tsum _)
    have : ∫⁻ y, ρ y ^ 2 ≤ A ^ 2 := by
      simp_rw [hsup]
      rw [lintegral_iSup]
      · exact iSup_le hpart
      · intro N
        exact (Finset.measurable_fun_sum _ fun j _ => (hDc j).enorm.measurable).pow_const 2
      · intro a b hab y
        exact pow_le_pow_left₀ (zero_le) (Finset.sum_le_sum_of_subset (Finset.range_mono hab)) 2
    exact ne_top_of_le_ne_top (ENNReal.pow_ne_top hAfin) this
  · intro α L a b hab hα hO haP hbZ
    have haI := hO a (left_mem_Icc.2 hab)
    have hbI := hO b (right_mem_Icc.2 hab)
    have hconv : Tendsto (fun k => mol k g (α a)) atTop (𝓝 (g (α a))) := not_not.1 haP
    obtain ⟨B, hB⟩ := hconv.bddAbove_range
    have hWa : ∀ j, W j (α a) ≤ Real.log (B + (c + 1)) := fun j =>
      (hWG j _ haI).2.2 _ fun k _ => Real.log_le_log
        (by linarith [hQ1 k _ (hts _ haI)]) (add_le_add_left (hB (mem_range_self k)) _)
    have htop : ∀ C : ℝ, ∃ j, C ≤ W j (α b) := by
      intro C
      have h1 : Tendsto (fun k => Lg k (α b)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _
          (tendsto_mol_top hp (hpZ _ hbZ)))
      obtain ⟨j, hj⟩ := eventually_atTop.1 (h1.eventually_ge_atTop C)
      exact ⟨j, (hWG j _ hbI).2.1 C hj⟩
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨j, hj⟩ := htop (r + Real.log (B + (c + 1)))
    have h1 := sub_le_integral_gradient (fun y hy => (hWG j y hy).1) (hGc j) hα hab hO
    have h2 : (r : ℝ) ≤ L * ∫ s in a..b, ‖G j (α s)‖ := by linarith [hWa j]
    have hcont : Continuous fun s => ‖G j (α s)‖ := ((hGc j).comp hα.continuous).norm
    calc (r : ℝ≥0∞) = ENNReal.ofReal r := by simp
      _ ≤ ENNReal.ofReal (L * ∫ s in a..b, ‖G j (α s)‖) := ENNReal.ofReal_le_ofReal h2
      _ = L * ∫⁻ s in Icc a b, ‖G j (α s)‖ₑ := by
          rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
            ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc)
              (Eventually.of_forall fun s => norm_nonneg _)]
          simp
      _ ≤ _ := by gcongr; exact hGρ j _

end FinelyOpenFinitePaths
