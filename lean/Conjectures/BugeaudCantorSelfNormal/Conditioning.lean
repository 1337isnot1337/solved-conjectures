import Conjectures.BugeaudCantorSelfNormal.BranchAverage
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Replacing the orbit by its conditional averages

For almost every coding, the averages of a test function along the orbit and the averages of its
conditional expectations at the orbit scale have the same limits, for all test functions at once.
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality
open scoped ENNReal BoundedContinuousFunction

namespace BugeaudCantorSelfNormal

variable {m : ℕ}

lemma measurable_orb {β ξ : ℝ → ℝ} (hβ : Measurable β) (hξ : Measurable ξ) (n : ℕ) :
    Measurable (orb β ξ n) := by
  induction n with
  | zero => exact hξ
  | succ n ih =>
    have : orb β ξ (n + 1) = fun y => Int.fract (β y * orb β ξ n y) := by
      funext y; rw [orb, Function.iterate_succ_apply']; rfl
    rw [this]
    exact measurable_fract.comp (hβ.mul ih)

/-- The test function along the orbit of the parameter with a given coding. -/
noncomputable def obs (r : ℝ) (u : Fin m → ℝ) (β ξ : ℝ → ℝ) (g : ℝ → ℝ) (n : ℕ) (ω : Code m) : ℝ :=
  g (orb β ξ n (code r u ω))

namespace Setup

variable {p u : Fin m → ℝ} {r : ℝ} {β ξ β' ξ' : ℝ → ℝ} {A B D κ c C α : ℝ} {L : ℕ} {γ : ℝ}
  (S : Setup p u r β ξ β' ξ' A B D κ c C α L γ)
include S

/-- Averages of bounded range martingale differences tend to zero. -/
lemma ae_avg_sub_cavg {G X : ℕ → Code m → ℝ} (hG : ∀ n, Measurable (G n)) {M : ℝ}
    (hGM : ∀ n ω, |G n ω| ≤ M) (hXM : ∀ n ω, |X n ω| ≤ M) (h : ℕ)
    (hX : ∀ n, Determined (stop r u β c (n + h)) (X n))
    (heq : ∀ n (H : Code m → ℝ), Determined (stop r u β c n) H → (∃ M', ∀ ω, |H ω| ≤ M') →
      ∫ ω, H ω * (G n ω - X n ω) ∂(codeLaw p) = 0) :
    ∀ᵐ ω ∂(codeLaw p), Tendsto (avg fun n => X n ω - cavg p (stop r u β c n) (G n) ω) atTop
      (𝓝 0) := by
  have hP := S.weights.isProbabilityMeasure_code
  set E : ℕ → Code m → ℝ := fun n ω => X n ω - cavg p (stop r u β c n) (G n) ω with hE
  have hEd : ∀ n, Determined (stop r u β c (n + h)) (E n) := fun n ω ω' hω => by
    simp only [hE]
    rw [hX n ω ω' hω, ((determined_cavg (S.stopping n) _).mono (S.stop_le n h)) ω ω' hω]
  have hEm := fun n => (hEd n).measurable (S.stopping _)
  have hXm := fun n => (hX n).measurable (S.stopping _)
  have hcm := fun n => (determined_cavg (p := p) (S.stopping n) (G n)).measurable (S.stopping n)
  have hcb := fun n => abs_cavg_le (τ := stop r u β c n) S.weights (hGM n)
  have hEb : ∀ n ω, |E n ω| ≤ M + M := fun n ω =>
    (abs_sub _ _).trans (add_le_add (hXM n ω) (hcb n ω))
  have horth : ∀ k n, k + h ≤ n → ∫ ω, E k ω * E n ω ∂(codeLaw p) = 0 := by
    intro k n hkn
    have hd := (hEd k).mono (S.stop_le' hkn)
    have h1 := heq n _ hd ⟨_, hEb k⟩
    have h2 := integral_mul_sub_cavg S.weights (S.stopping n) hd (hEb k) (hG n) (hGM n)
    have hi : ∀ {Y Z : Code m → ℝ}, Measurable Y → Measurable Z → (∀ ω, |Y ω| ≤ M) →
        (∀ ω, |Z ω| ≤ M) → Integrable (fun ω => E k ω * (Y ω - Z ω)) (codeLaw p) :=
      fun hY hZ h3 h4 => Integrable.of_bound ((hEm k).mul (hY.sub hZ)).aestronglyMeasurable
        ((M + M) * (M + M)) (ae_of_all _ fun ω => by
          rw [norm_mul]
          exact mul_le_mul (hEb k ω) ((abs_sub _ _).trans (add_le_add (h3 ω) (h4 ω)))
            (abs_nonneg _) ((abs_nonneg _).trans (hEb k ω)))
    have h5 : ∫ ω, E k ω * E n ω ∂(codeLaw p)
        = ∫ ω, (E k ω * (G n ω - cavg p (stop r u β c n) (G n) ω)
          - E k ω * (G n ω - X n ω)) ∂(codeLaw p) :=
      integral_congr_ae (ae_of_all _ fun ω => by simp only [hE]; ring)
    rw [h5, integral_sub (hi (hG n) (hcm n) (hGM n) (hcb n)) (hi (hG n) (hXm n) (hGM n) (hXM n)),
      h1, h2, sub_zero]
  have key := ae_tendsto_avg_zero (P := codeLaw p) (D := fun n ω => (E n ω : ℂ))
    (fun n => by have := hEm n; fun_prop) (C := M + M) (fun n ω => by simpa using hEb n ω) h
    (fun k n hkn => by
      have := horth k n hkn
      simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [integral_complex_ofReal, this, Complex.ofReal_zero])
  filter_upwards [key] with ω hω
  have h1 := (Complex.continuous_re.tendsto 0).comp hω
  rw [Complex.zero_re] at h1
  refine h1.congr fun N => ?_
  simp only [Function.comp, avg, Complex.smul_re, Complex.re_sum, Complex.ofReal_re, hE]

omit S in
lemma measurable_obs (hβ : Measurable β) (hξ : Measurable ξ) {g : ℝ → ℝ} (hg : Measurable g)
    (n : ℕ) : Measurable (obs r u β ξ g n) :=
  hg.comp ((measurable_orb hβ hξ n).comp (measurable_code r u))

/-- The event that several words of order `n` occur on the interval of order `n + h`. -/
noncomputable def _root_.BugeaudCantorSelfNormal.split (r : ℝ) (u : Fin m → ℝ) (β ξ : ℝ → ℝ)
    (c : ℝ) (h n : ℕ) (ω : Code m) : ℝ :=
  if brn β ξ n (sIvl r u β c (n + h) ω) ≤ 1 then 0 else 1

omit S in
lemma abs_split_le (h n : ℕ) (ω : Code m) : |split r u β ξ c h n ω| ≤ 1 := by
  unfold split; split_ifs <;> simp

omit S in
lemma split_nonneg (h n : ℕ) (ω : Code m) : 0 ≤ split r u β ξ c h n ω := by
  unfold split; split_ifs <;> simp

lemma det_split (h n : ℕ) : Determined (stop r u β c (n + h)) (split r u β ξ c h n) := by
  intro ω ω' hω
  unfold split; rw [S.det_sIvl (n + h) ω ω' hω]

/-- The conditional probability of a split is small compared with the number of branches. -/
lemma cavg_split_le : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (h : ℕ) (ω : Code m),
    cavg p (stop r u β c n) (split r u β ξ c h n) ω
      ≤ C * (4 / r * (A⁻¹) ^ h) ^ α * cnt r u β ξ c n ω := by
  have hP := S.weights.isProbabilityMeasure_code
  obtain ⟨n₀, hn₀⟩ := S.integral_surv
  refine ⟨n₀, fun n hn h ω => ?_⟩
  obtain ⟨hZm, hZ⟩ := hn₀ n hn h ω
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun ω' => split_nonneg _ _ _)
    (Integrable.of_bound hZm.aestronglyMeasurable (cnt r u β ξ c n ω) (ae_of_all _ fun ω' => ?_))
    (ae_of_all _ fun ω' => ?_)) hZ
  · unfold surv; rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact S.surv_le n h ω _
  · set z := splice ω (stop r u β c n ω) ω' with hz
    have h1 := S.cnt_later_le (ξ := ξ) n h z
    have h2 : sIvl r u β c n z = sIvl r u β c n ω := (S.det_sIvl n).splice ω ω'
    simp only [surv, h2] at h1
    simp only [split, surv, ← hz]
    split_ifs with h3
    · positivity
    · have h4 : (2 : ℝ) ≤ brn β ξ n (sIvl r u β c (n + h) z) := by exact_mod_cast not_le.1 h3
      linarith

/-- Without a split the test function is close to its later conditional average. -/
lemma obs_sub_cavg_le {g : ℝ →ᵇ ℝ} {ε δ : ℝ} (hδ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    |x - y| ≤ δ → |g x - g y| ≤ ε) {h : ℕ} (hh : D * (1 + (A - 1)⁻¹) * c * (A⁻¹) ^ h ≤ δ) (n : ℕ)
    (ω : Code m) : |obs r u β ξ g n ω - cavg p (stop r u β c (n + h)) (obs r u β ξ g n) ω|
      ≤ ε + 2 * ‖g‖ * split r u β ξ c h n ω := by
  have hP := S.weights.isProbabilityMeasure_code
  have hA := S.family.one_lt
  have hδ0 : 0 ≤ δ := le_trans (mul_nonneg (mul_nonneg (mul_nonneg S.family.D_nonneg (by
    have : 0 ≤ (A - 1)⁻¹ := inv_nonneg.2 (by linarith)
    linarith)) S.c_pos.le) (by positivity)) hh
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hδ 0 (by simp) 0 (by simp) (by simpa using hδ0))
  have hgb : ∀ x, |g x| ≤ ‖g‖ := g.norm_coe_le_norm
  have hs := split_nonneg (r := r) (u := u) (β := β) (ξ := ξ) (c := c) h n ω
  have key : ∀ ω', |obs r u β ξ g n ω - obs r u β ξ g n (splice ω (stop r u β c (n + h) ω) ω')|
      ≤ ε + 2 * ‖g‖ * split r u β ξ c h n ω := by
    intro ω'
    set z := splice ω (stop r u β c (n + h) ω) ω' with hz
    by_cases h1 : brn β ξ n (sIvl r u β c (n + h) ω) ≤ 1
    · have h2 : split r u β ξ c h n ω = 0 := ite_eq_left h1
      rw [h2, mul_zero, add_zero]
      have h3 : sIvl r u β c (n + h) z = sIvl r u β c (n + h) ω := (S.det_sIvl _).splice ω ω'
      have h4 : code r u ω ∈ sIvl r u β c (n + h) ω := code_mem_ivl S.r_pos S.r_lt S.maps _ ω
      have h5 : code r u z ∈ sIvl r u β c (n + h) ω := by
        rw [← h3]; exact code_mem_ivl S.r_pos S.r_lt S.maps _ z
      have hsub := S.sIvl_sub (n + h) ω
      exact hδ _ (S.family.orb_mem (hsub h4) n) _ (S.family.orb_mem (hsub h5) n)
        ((S.osc_le n h ω h4 h5 (S.family.word_eq_of_brn_le_one hsub h1 h4 h5)).trans hh)
    · have h2 : split r u β ξ c h n ω = 1 := ite_eq_right h1
      rw [h2]
      refine (abs_sub _ _).trans ?_
      linarith [hgb (orb β ξ n (code r u ω)), hgb (orb β ξ n (code r u z)),
        show |obs r u β ξ g n ω| = |g (orb β ξ n (code r u ω))| from rfl,
        show |obs r u β ξ g n z| = |g (orb β ξ n (code r u z))| from rfl]
  have hm : Measurable fun ω' => obs r u β ξ g n (splice ω (stop r u β c (n + h) ω) ω') :=
    (measurable_obs S.meas_base S.meas_start g.continuous.measurable n).comp
      (measurable_tail (S.stopping _) ω)
  have h1 : obs r u β ξ g n ω - cavg p (stop r u β c (n + h)) (obs r u β ξ g n) ω
      = ∫ ω', (obs r u β ξ g n ω - obs r u β ξ g n (splice ω (stop r u β c (n + h) ω) ω'))
        ∂(codeLaw p) := by
    rw [integral_sub (integrable_const _) (Integrable.of_bound hm.aestronglyMeasurable ‖g‖
      (ae_of_all _ fun ω' => hgb _))]
    simp [cavg]
  rw [h1]
  have h2 := norm_integral_le_of_norm_le_const (μ := codeLaw p) (f := fun ω' =>
    obs r u β ξ g n ω - obs r u β ξ g n (splice ω (stop r u β c (n + h) ω) ω')) (ae_of_all _ key)
  simpa using h2

/-- One test function: the orbit averages follow the conditional averages. -/
lemma ae_tendsto_obs (g : ℝ →ᵇ ℝ) : ∀ᵐ ω ∂(codeLaw p),
    Tendsto (avg fun n => obs r u β ξ g n ω - cavg p (stop r u β c n) (obs r u β ξ g n) ω) atTop
      (𝓝 0) := by
  have hP := S.weights.isProbabilityMeasure_code
  have hA := S.family.one_lt
  have hgb : ∀ x, |g x| ≤ ‖g‖ := g.norm_coe_le_norm
  have hGm := fun n => measurable_obs (r := r) (u := u) S.meas_base S.meas_start
    g.continuous.measurable n
  have hGb : ∀ n (ω : Code m), |obs r u β ξ g n ω| ≤ ‖g‖ := fun n ω => hgb _
  have h1 : ∀ᵐ ω ∂(codeLaw p), ∀ h : ℕ, Tendsto (avg fun n =>
      cavg p (stop r u β c (n + h)) (obs r u β ξ g n) ω
        - cavg p (stop r u β c n) (obs r u β ξ g n) ω) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun h => S.ae_avg_sub_cavg hGm hGb
      (fun n => abs_cavg_le S.weights (hGb n)) h
      (fun n => determined_cavg (S.stopping _) _) fun n H hH ⟨M', hM'⟩ => ?_
    exact integral_mul_sub_cavg S.weights (S.stopping (n + h)) (hH.mono (S.stop_le n h)) hM'
      (hGm n) (hGb n)
  have h2 : ∀ᵐ ω ∂(codeLaw p), ∀ h : ℕ, Tendsto (avg fun n => split r u β ξ c h n ω
      - cavg p (stop r u β c n) (split r u β ξ c h n) ω) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun h => S.ae_avg_sub_cavg
      (fun n => (S.det_split h n).measurable (S.stopping _)) (fun n => abs_split_le h n)
      (fun n => abs_split_le h n) h (fun n => S.det_split h n) fun n H _ _ => ?_
    simp
  obtain ⟨n₀, hn₀⟩ := S.cavg_split_le
  filter_upwards [h1, h2, S.ae_bounded_cnt] with ω hω1 hω2 ⟨M, hM⟩
  have hM0 : 0 ≤ M := by simpa [avg] using hM 0
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- the scale of uniform continuity
  obtain ⟨δ, hδ, hgu⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous g.continuous.continuousOn
      (s := Icc (0 : ℝ) 1)) (ε / 8) (by positivity)
  -- the delay
  have hAinv : Tendsto (fun h : ℕ => (A⁻¹) ^ h) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hA)
  have hl1 : Tendsto (fun h : ℕ => D * (1 + (A - 1)⁻¹) * c * (A⁻¹) ^ h) atTop (𝓝 0) := by
    simpa using hAinv.const_mul (D * (1 + (A - 1)⁻¹) * c)
  have hl2 : Tendsto (fun h : ℕ => 2 * ‖g‖ * (C * (4 / r * (A⁻¹) ^ h) ^ α * M)) atTop (𝓝 0) := by
    have h3 := ((hAinv.const_mul (4 / r)).rpow_const (p := α) (Or.inr S.α_pos.le))
    rw [mul_zero, Real.zero_rpow S.α_pos.ne'] at h3
    simpa using ((h3.const_mul C).mul_const M).const_mul (2 * ‖g‖)
  obtain ⟨h, hh1, hh2⟩ := ((hl1.eventually (gt_mem_nhds hδ)).and
    (hl2.eventually (gt_mem_nhds (by positivity : 0 < ε / 8)))).exists
  set P := C * (4 / r * (A⁻¹) ^ h) ^ α with hPdef
  have hr := S.r_pos
  have hP0 : 0 ≤ P := mul_nonneg S.C_nonneg (by positivity)
  -- the first finitely many terms
  set f : ℕ → ℝ := fun n => if n < n₀ then 1 else 0 with hf
  have hf0 : Tendsto (avg f) atTop (𝓝 0) := tendsto_avg (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp only [hf]; rw [ite_eq_right (not_lt.2 hn)]))
  have hlim : Tendsto (fun N => |avg (fun n => cavg p (stop r u β c (n + h)) (obs r u β ξ g n) ω
        - cavg p (stop r u β c n) (obs r u β ξ g n) ω) N|
      + 2 * ‖g‖ * (avg (fun n => split r u β ξ c h n ω
        - cavg p (stop r u β c n) (split r u β ξ c h n) ω) N + avg f N)) atTop (𝓝 0) := by
    simpa using (hω1 h).abs.add (((hω2 h).add hf0).const_mul (2 * ‖g‖))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds
    (by positivity : 0 < ε / 2)))
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs]
  have h3 := hN₀ N hN
  set X : ℕ → ℝ := fun n => obs r u β ξ g n ω
  set Y : ℕ → ℝ := fun n => cavg p (stop r u β c (n + h)) (obs r u β ξ g n) ω
  set Z : ℕ → ℝ := fun n => cavg p (stop r u β c n) (obs r u β ξ g n) ω
  set s : ℕ → ℝ := fun n => split r u β ξ c h n ω
  set t : ℕ → ℝ := fun n => cavg p (stop r u β c n) (split r u β ξ c h n) ω
  have h4 : avg (fun n => X n - Z n) N = avg (fun n => X n - Y n) N
      + avg (fun n => Y n - Z n) N := by
    rw [← avg_add]; congr 1; funext n; ring
  have hmul : ∀ (a : ℝ) (b : ℕ → ℝ), avg (fun n => a * b n) N = a * avg b N := fun a b => by
    simp only [avg, smul_eq_mul, ← Finset.mul_sum]; ring
  have h5 : |avg (fun n => X n - Y n) N| ≤ ε / 8 + 2 * ‖g‖ * avg s N := by
    refine (norm_avg_le (fun n => X n - Y n) N).trans ?_
    have h6 : avg (fun n => ‖X n - Y n‖) N ≤ avg (fun n => ε / 8 + 2 * ‖g‖ * s n) N :=
      avg_mono fun n _ => S.obs_sub_cavg_le (δ := δ) (fun x hx y hy hxy => hgu x hx y hy hxy)
        hh1.le n ω
    rw [avg_add, hmul] at h6
    linarith [avg_const_le (by positivity : 0 ≤ ε / 8) N]
  have h7 : avg s N = avg (fun n => s n - t n) N + avg t N := by
    rw [← avg_add]; congr 1; funext n; ring
  have h8 : avg t N ≤ P * M + avg f N := by
    have h9 : avg t N ≤ avg (fun n => P * cnt r u β ξ c n ω + f n) N := by
      refine avg_mono fun n _ => ?_
      by_cases hn : n < n₀
      · have h10 : t n ≤ 1 := (le_abs_self _).trans (abs_cavg_le S.weights (abs_split_le h n) ω)
        have h11 : 0 ≤ P * cnt r u β ξ c n ω := mul_nonneg hP0 (cnt_nonneg n ω)
        simp only [hf, ite_eq_left hn]; linarith
      · simp only [hf, ite_eq_right hn, add_zero]; exact hn₀ n (not_lt.1 hn) h ω
    rw [avg_add, hmul] at h9
    have := mul_le_mul_of_nonneg_left (hM N) hP0
    linarith
  rw [h4]
  have hg0 : 0 ≤ 2 * ‖g‖ := by positivity
  have h12 : 2 * ‖g‖ * avg s N ≤ 2 * ‖g‖ * (avg (fun n => s n - t n) N + avg f N)
      + 2 * ‖g‖ * (P * M) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hg0
  refine (abs_add_le _ _).trans_lt ?_
  linarith

/-- **Common event for all test functions.** -/
theorem ae_forall_tendsto_obs : ∀ᵐ ω ∂(codeLaw p), ∀ g : ℝ →ᵇ ℝ,
    Tendsto (avg fun n => obs r u β ξ g n ω - cavg p (stop r u β c n) (obs r u β ξ g n) ω) atTop
      (𝓝 0) := by
  have hP := S.weights.isProbabilityMeasure_code
  let ext : C(Icc (0 : ℝ) 1, ℝ) → ℝ →ᵇ ℝ := fun f =>
    (BoundedContinuousFunction.mkOfCompact f).compContinuous
      ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩
  have hc := ae_all_iff.2 fun k : ℕ => S.ae_tendsto_obs
    (ext (TopologicalSpace.denseSeq C(Icc (0 : ℝ) 1, ℝ) k))
  filter_upwards [hc] with ω hω g
  rw [Metric.tendsto_atTop]
  intro ε hε
  let f : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x => g x, by fun_prop⟩
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq C(Icc (0 : ℝ) 1, ℝ)).exists_dist_lt f
    (by positivity : 0 < ε / 4)
  set g' := ext (TopologicalSpace.denseSeq C(Icc (0 : ℝ) 1, ℝ) k) with hg'
  have hclose : ∀ x ∈ Icc (0 : ℝ) 1, |g x - g' x| ≤ ε / 4 := by
    intro x hx
    have h1 := (ContinuousMap.dist_apply_le_dist (f := f)
      (g := TopologicalSpace.denseSeq C(Icc (0 : ℝ) 1, ℝ) k) ⟨x, hx⟩).trans hk.le
    have h2 : g' x = TopologicalSpace.denseSeq C(Icc (0 : ℝ) 1, ℝ) k ⟨x, hx⟩ := by
      change TopologicalSpace.denseSeq C(Icc (0 : ℝ) 1, ℝ) k (projIcc 0 1 zero_le_one x) = _
      rw [projIcc_of_mem zero_le_one hx]
    rw [h2]; exact h1
  have hob : ∀ n (ω' : Code m), |obs r u β ξ g n ω' - obs r u β ξ g' n ω'| ≤ ε / 4 := fun n ω' =>
    hclose _ (S.family.orb_mem (code_mem S.r_pos S.r_lt u S.maps ω') n)
  have hi : ∀ (g : ℝ →ᵇ ℝ) n, Integrable (fun ω' => obs r u β ξ g n
      (splice ω (stop r u β c n ω) ω')) (codeLaw p) := fun g n =>
    Integrable.of_bound ((measurable_obs S.meas_base S.meas_start g.continuous.measurable n).comp
      (measurable_tail (S.stopping _) ω)).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun ω' => g.norm_coe_le_norm _)
  have hcv : ∀ n, |cavg p (stop r u β c n) (obs r u β ξ g n) ω
      - cavg p (stop r u β c n) (obs r u β ξ g' n) ω| ≤ ε / 4 := by
    intro n
    unfold cavg
    rw [← integral_sub (hi g n) (hi g' n)]
    have h2 := norm_integral_le_of_norm_le_const (μ := codeLaw p) (f := fun ω' =>
      obs r u β ξ g n (splice ω (stop r u β c n ω) ω')
        - obs r u β ξ g' n (splice ω (stop r u β c n ω) ω')) (ae_of_all _ fun ω' => hob n _)
    simpa using h2
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (hω k) (ε / 4) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ N hN
  rw [dist_zero_right] at h1 ⊢
  set X : ℕ → ℝ := fun n => obs r u β ξ g n ω - cavg p (stop r u β c n) (obs r u β ξ g n) ω
  set Y : ℕ → ℝ := fun n => obs r u β ξ g' n ω - cavg p (stop r u β c n) (obs r u β ξ g' n) ω
  have h2 : avg X N = avg (fun n => X n - Y n) N + avg Y N := by
    rw [← avg_add]; congr 1; funext n; ring
  have h3 : ‖avg (fun n => X n - Y n) N‖ ≤ ε / 2 := by
    refine norm_avg_le_const (by positivity) (fun n _ => ?_) N
    have h4 := abs_le.1 (hob n ω)
    have h5 := abs_le.1 (hcv n)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> simp only [X, Y] <;> linarith
  rw [h2]
  refine (norm_add_le _ _).trans_lt ?_
  linarith

end Setup

end BugeaudCantorSelfNormal
