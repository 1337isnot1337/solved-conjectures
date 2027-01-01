import Conjectures.PartialCubeProfiles.Sob

/-! # Limits of functions of bounded energy -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal RealInnerProductSpace

namespace PartialCubeProfiles

variable {d : ℕ}

lemma ev_apply (i j : Fin d) : ev i j = if j = i then 1 else 0 := by
  simp [ev]

lemma inner_ev (v : Eu d) (i : Fin d) (a : ℝ) : ⟪v, a • ev i⟫ = v i * a := by
  rw [real_inner_smul_right, ev, EuclideanSpace.inner_single_right]; simp [mul_comm]

/-- The weak gradient of a limit. -/
lemma weak_grad {ι : Type*} (𝒰 : Ultrafilter ι) {u : ι → Eu d → ℝ} {G : ι → Eu d → Eu d} {h : Eu d → ℝ}
    (hG : ∀ n, MemLp (G n) 2 volume) (hw : ∀ n, WG (u n) (G n)) {D : ℝ}
    (hD : ∀ D' > D, ∀ᶠ n in 𝒰, ∫ x, ‖G n x‖ ^ 2 ≤ D')
    (hlim : ∀ (i : Fin d) (φ : Eu d → ℝ), Smooth φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ x, u n x * pd i φ x) 𝒰 (𝓝 (∫ x, h x * pd i φ x))) :
    ∃ G : Eu d → Eu d, MemLp G 2 volume ∧ WG h G ∧ ∫ x, ‖G x‖ ^ 2 ≤ D := by
  have hD0 : 0 ≤ D := le_of_forall_gt_imp_ge_of_dense fun D' h' => by
    obtain ⟨n, hn⟩ := (hD D' h').exists
    exact (integral_nonneg fun _ => by positivity).trans hn
  let g : ι → Lp (Eu d) 2 (volume : Measure (Eu d)) := fun n => (hG n).toLp
  have hg : ∀ n, ‖g n‖ = √(∫ x, ‖G n x‖ ^ 2) := fun n => by
    rw [Lp.norm_toLp, sqrt_eLp (hG n), ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  obtain ⟨L, hL, hlimL⟩ := weak_cpt 𝒰 g (c := √D) fun c' hc' => by
    have h0 : 0 ≤ c' := (Real.sqrt_nonneg _).trans (le_of_lt hc')
    have h1 : D < c' ^ 2 := (Real.sqrt_lt' (lt_of_le_of_lt (Real.sqrt_nonneg _) hc')).1 hc'
    filter_upwards [hD _ h1] with n hn
    rw [hg]; exact Real.sqrt_le_iff.2 ⟨h0, hn⟩
  refine ⟨L, Lp.memLp L, fun i φ hφ hc => ?_, ?_⟩
  · have hΦ : MemLp (fun x => φ x • ev i) 2 (volume : Measure (Eu d)) :=
      (hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport hc.smul_right
    have e1 : ∀ n, ⟪g n, hΦ.toLp⟫ = -∫ x, u n x * pd i φ x := fun n => by
      rw [hw n i φ hφ hc, neg_neg, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hG n).coeFn_toLp, hΦ.coeFn_toLp] with x h1 h2
      rw [h1, h2, inner_ev]
    have e2 : ⟪L, hΦ.toLp⟫ = ∫ x, L x i * φ x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hΦ.coeFn_toLp] with x h2
      rw [h2, inner_ev]
    have h1 := hlimL hΦ.toLp
    simp only [e1, e2] at h1
    have h2 := tendsto_nhds_unique h1 (hlim i φ hφ hc).neg
    rw [h2, neg_neg]
  · have e : ‖L‖ = √(∫ x, ‖L x‖ ^ 2) := by
      rw [Lp.norm_def, sqrt_eLp (Lp.memLp L), ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    rw [e] at hL
    exact (Real.sqrt_le_sqrt_iff hD0).1 hL

lemma Grow.mono {μ : Measure (Eu d)} {f : Eu d → ℝ} {A A' : ℝ} (h : Grow μ f A) (hA : A ≤ A') : Grow μ f A' :=
  ⟨h.nonneg, h.int, fun R hR => (h.le R hR).trans (by gcongr)⟩

lemma Grow.A_nonneg {μ : Measure (Eu d)} {f : Eu d → ℝ} {A : ℝ} (h : Grow μ f A) : 0 ≤ A := by
  have := (integral_nonneg fun x => h.nonneg x).trans (h.le 1 le_rfl)
  simpa using this

/-- Growth passes to almost everywhere limits. -/
lemma Grow.lim {u : ℕ → Eu d → ℝ} {h : Eu d → ℝ} {A : ℝ} (hg : ∀ n, Grow volume (fun x => u n x ^ 2) A)
    (hlim : ∀ᵐ x, Tendsto (fun n => u n x) atTop (𝓝 (h x))) : Grow volume (fun x => h x ^ 2) A := by
  have key : ∀ R, 1 ≤ R → IntegrableOn (fun x => h x ^ 2) (Metric.ball 0 R) ∧
      ∫ x in Metric.ball 0 R, h x ^ 2 ≤ A * R ^ 2 := fun R hR =>
    fatou_real (fun n x => by positivity) (fun n => (hg n).int R)
      (ae_restrict_of_ae (hlim.mono fun x hx => hx.pow 2)) tendsto_const_nhds
      (Eventually.of_forall fun n => (hg n).le R hR)
  refine ⟨fun x => by positivity, fun R => ?_, fun R hR => (key R hR).2⟩
  exact (key (max R 1) (le_max_right _ _)).1.mono_set (Metric.ball_subset_ball (le_max_left _ _))

lemma l1_ball {u : ℕ → Eu d → ℝ} {h : Eu d → ℝ} {A : ℝ} (hm : ∀ n, AEStronglyMeasurable (u n) volume)
    (hg : ∀ n, Grow volume (fun x => u n x ^ 2) A)
    (hlim : ∀ᵐ x, Tendsto (fun n => u n x) atTop (𝓝 (h x))) (R : ℝ) :
    Tendsto (fun n => ∫ x in Metric.ball 0 R, |u n x - h x|) atTop (𝓝 0) := by
  have hmh : AEStronglyMeasurable h volume := aestronglyMeasurable_of_tendsto_ae _ hm hlim
  have hgh := Grow.lim hg hlim
  have : IsFiniteMeasure ((volume : Measure (Eu d)).restrict (Metric.ball 0 R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hi : ∀ n, Integrable (fun x => (u n x - h x) ^ 2) (volume.restrict (Metric.ball 0 R)) := fun n =>
    (((hg n).int R).const_mul 2 |>.add ((hgh.int R).const_mul 2)).mono'
      (((hm n).sub hmh).pow 2).restrict (ae_of_all _ fun x => by
        simp only [Pi.add_apply, Real.norm_eq_abs]; rw [abs_of_nonneg (by positivity)]
        nlinarith [_root_.sq_nonneg (u n x + h x)])
  refine l1_of_ae (C := 4 * (A * max R 1 ^ 2)) (fun n => ((hm n).sub hmh).restrict) hi (fun n => ?_) ?_
  · have hle : ∀ f : Eu d → ℝ, Grow volume f A → ∫ x in Metric.ball 0 R, f x ≤ A * max R 1 ^ 2 := fun f hf =>
      (setIntegral_mono_set (hf.int (max R 1)) (ae_of_all _ hf.nonneg)
        (Metric.ball_subset_ball (le_max_left _ _)).eventuallyLE).trans (hf.le _ (le_max_right _ _))
    have h1 := hle _ (hg n)
    have h2 := hle _ hgh
    calc _ ≤ ∫ x in Metric.ball 0 R, (2 * u n x ^ 2 + 2 * h x ^ 2) :=
          integral_mono (hi n) (((hg n).int R).const_mul 2 |>.add ((hgh.int R).const_mul 2)) fun x => by
            beta_reduce; nlinarith [_root_.sq_nonneg (u n x + h x)]
      _ = 2 * (∫ x in Metric.ball 0 R, u n x ^ 2) + 2 * ∫ x in Metric.ball 0 R, h x ^ 2 := by
          rw [integral_add (((hg n).int R).const_mul 2) ((hgh.int R).const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ _ := by linarith
  · exact ae_restrict_of_ae (hlim.mono fun x hx => by simpa using hx.sub_const (h x))

lemma Grow.locInt {h : Eu d → ℝ} {A : ℝ} (hg : Grow volume (fun x => h x ^ 2) A) (hm : AEStronglyMeasurable h volume)
    (R : ℝ) : IntegrableOn h (Metric.ball 0 R) := by
  have : IsFiniteMeasure ((volume : Measure (Eu d)).restrict (Metric.ball 0 R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact ((memLp_two_iff_integrable_sq hm.restrict).2 (hg.int R)).integrable one_le_two

/-- Convergence in `L¹` on balls gives convergence of integrals against compactly supported functions. -/
lemma test_lim {ι : Type*} {l : Filter ι} {u : ι → Eu d → ℝ} {h : Eu d → ℝ}
    (hu : ∀ n R, IntegrableOn (u n) (Metric.ball 0 R)) (hh : ∀ R, IntegrableOn h (Metric.ball 0 R))
    (hlim : ∀ R, Tendsto (fun n => ∫ x in Metric.ball 0 R, |u n x - h x|) l (𝓝 0)) {φ : Eu d → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => ∫ x, u n x * φ x) l (𝓝 (∫ x, h x * φ x)) := by
  obtain ⟨M, hM0, hM⟩ := bdd_of_supp hφ hc
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball 0
  have e : ∀ f : Eu d → ℝ, ∫ x, f x * φ x = ∫ x in Metric.ball 0 R, f x * φ x := fun f =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hR h), mul_zero]).symm
  have hi : ∀ f : Eu d → ℝ, IntegrableOn f (Metric.ball 0 R) → IntegrableOn (fun x => f x * φ x) (Metric.ball 0 R) :=
    fun f hf => Integrable.mul_bdd (c := M) hf hφ.aestronglyMeasurable (ae_of_all _ hM)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using (hlim R).const_mul M)
  rw [e, e, ← integral_sub (hi _ (hu n R)) (hi _ (hh R)), ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ((hi _ (hu n R)).sub (hi _ (hh R))).norm
    (((hu n R).sub (hh R)).abs.const_mul M) fun x => ?_)
  beta_reduce
  rw [← sub_mul, norm_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)

/-- Limits of smooth functions of bounded energy. -/
theorem closure_smooth (hd : 3 ≤ d) {u : ℕ → Eu d → ℝ} (hu : ∀ n, Smooth (u n)) {A D : ℝ}
    (hg : ∀ n, Grow volume (fun x => u n x ^ 2) A) (hi : ∀ n, Integrable (gsq (u n)))
    {C : ℕ → ℝ} (hD : ∀ n, ∫ x, gsq (u n) x ≤ C n) (hC : Tendsto C atTop (𝓝 D)) {h : Eu d → ℝ}
    (hlim : ∀ᵐ x, Tendsto (fun n => u n x) atTop (𝓝 (h x))) :
    Hom h D ∧ eLpNorm h (ps d) volume ≤ sobC d * ENNReal.ofReal (√(2 * D)) ∧ Grow volume (fun x => h x ^ 2) A := by
  have hm : ∀ n, AEStronglyMeasurable (u n) volume := fun n => (hu n).continuous.aestronglyMeasurable
  have hmh : AEStronglyMeasurable h volume := aestronglyMeasurable_of_tendsto_ae _ hm hlim
  have hgh := Grow.lim hg hlim
  have hp : eLpNorm h (ps d) volume ≤ sobC d * ENNReal.ofReal (√(2 * D)) := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hm h hmh hlim).trans ?_
    have h2 : Tendsto (fun n : ℕ => (sobC d : ℝ≥0∞) * ENNReal.ofReal (√(2 * C n))) atTop
        (𝓝 (sobC d * ENNReal.ofReal (√(2 * D)))) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.coe_ne_top)
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp (hC.const_mul 2))
    rw [← h2.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => sob_smooth hd (hu n) (hg n) (hi n) (hD n))
  refine ⟨⟨hp.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top), ?_⟩, hp, hgh⟩
  refine weak_grad (hyperfilter ℕ) (u := u) (G := fun n => grad (u n)) (fun n => ?_) (fun n => wg_smooth (hu n))
    (fun D' hD' => ?_) fun i φ hφ hc => ?_
  · exact memLp_of_sq (grad_cont (hu n)).aestronglyMeasurable (by simpa only [norm_grad_sq] using hi n)
  · have h1 : ∀ᶠ n in atTop, C n ≤ D' := hC.eventually_le_const hD'
    filter_upwards [Nat.hyperfilter_le_atTop h1] with n hn
    simp only [norm_grad_sq]; exact (hD n).trans hn
  · exact (test_lim (fun n R => (hg n).locInt (hm n) R) (fun R => hgh.locInt hmh R) (l1_ball hm hg hlim)
      (pd_smooth hφ i).continuous (pd_supp hc i)).mono_left Nat.hyperfilter_le_atTop

end PartialCubeProfiles
