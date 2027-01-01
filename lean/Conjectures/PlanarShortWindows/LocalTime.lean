import Conjectures.PlanarShortWindows.Couple
import Conjectures.PlanarShortWindows.Law
import Conjectures.PlanarShortWindows.Sites

/-! # The local time at the endpoint

The normalised local time `E_n = π ℓ_n / log n` is asymptotically exponential and agrees with the
normalised number of crossings. -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Real

namespace PlanarShortWindows

/-- The normalised number of visits to the origin by time `n`. -/
noncomputable def En (n : ℕ) (ω : Steps) : ℝ := π * ell n ω / Real.log n

lemma measurable_En (n : ℕ) : Measurable (En n) :=
  ((dep_ell n).comp fun k => π * (k : ℝ) / Real.log n).measurable

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {r : ι → ℝ}

lemma tim_of_prob {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [SeminormedAddCommGroup E] {X : ι → Ω → E}
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ.real {ω | ε ≤ ‖X i ω‖}) l (𝓝 0)) :
    TendstoInMeasure μ X l 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  simpa using h

/-- Two sequences that agree with probability tending to one have the same limit law. -/
lemma law_same {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [l.IsCountablyGenerated] {X Y : ι → Ω → E} {Z : Ω' → E}
    (hX : TendstoInDistribution X l Z (fun _ => μ) μ') (hY : ∀ i, Measurable (Y i))
    (h : Tendsto (fun i => μ.real {ω | X i ω ≠ Y i ω}) l (𝓝 0)) :
    TendstoInDistribution Y l Z (fun _ => μ) μ' :=
  tendstoInDistribution_of_tendstoInMeasure_sub Y Z hX (tim_of_prob fun ε hε =>
    squeeze_zero (fun _ => measureReal_nonneg) (fun i => measureReal_mono (s₂ := {ω | X i ω ≠ Y i ω}) fun ω hω => fun he => by
      have : ε ≤ ‖Y i ω - X i ω‖ := hω
      rw [he, sub_self, norm_zero] at this; linarith) h) fun i => (hY i).aemeasurable

lemma two_log_half (k : ℕ) (hk : 0 < k) : 2 * Real.log ((k : ℝ) ^ ((1 : ℝ) / 2)) = Real.log k := by
  rw [Real.log_rpow (by exact_mod_cast hk)]; ring

namespace Far

lemma n_pos (h : Far l n r) : ∀ᶠ i in l, 0 < n i := h.n_top.eventually_gt_atTop 0

/-- The transform in the normalisation of the time `n`. -/
lemma char (h : Far l n r) {θ ψ : ι → ℝ} {u w : ℝ} (hw : 0 ≤ w)
    (h1 : Tendsto (fun i => Real.log (n i) * (θ i * dd + ψ i)) l (𝓝 (cc * u)))
    (h2 : Tendsto (fun i => Real.log (n i) * θ i * ψ i * al (r i)) l (𝓝 (-(cc * w))))
    (h3 : Tendsto (fun i => Real.log (n i) * θ i ^ 2) l (𝓝 0))
    (h4 : Tendsto (fun i => Real.log (n i) * ψ i ^ 2) l (𝓝 0))
    (h5 : Tendsto (fun i => θ i * al (r i)) l (𝓝 0)) (h6 : Tendsto (fun i => ψ i * al (r i)) l (𝓝 0))
    (h7 : Tendsto (fun i => Real.log (n i) * θ i * eps (r i)) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, Complex.exp (Complex.I * ((θ i * ell (tau ((n i : ℝ) ^ ((1 : ℝ) / 2)) ω) ω +
      ψ i * Cnt (r i) ((n i : ℝ) ^ ((1 : ℝ) / 2)) ω : ℝ) : ℂ)) ∂W) l (𝓝 (1 / (1 + w - Complex.I * u))) := by
  have e : ∀ᶠ i in l, Real.log (n i) = 2 * Real.log ((n i : ℝ) ^ ((1 : ℝ) / 2)) := by
    filter_upwards [h.n_pos] with i hi using (two_log_half _ hi).symm
  refine char_lim (h.wide one_pos) hw (h1.congr' ?_) (h2.congr' ?_) (h3.congr' ?_) (h4.congr' ?_) h5 h6
    (h7.congr' ?_) <;> filter_upwards [e] with i hi <;> rw [hi]

lemma al_small (h : Far l n r) : Tendsto (fun i => al (r i) / Real.log (n i)) l (𝓝 0) := by
  refine (Wide.al_ratio (h.wide one_pos)).congr' ?_
  filter_upwards [h.n_pos] with i hi
  rw [two_log_half _ hi]

/-- **The limit law of the local time.** -/
lemma en_law [l.IsCountablyGenerated] (h : Far l n r) :
    TendstoInDistribution (fun i => En (n i)) l id (fun _ => W) (expMeasure 1) := by
  have hHi := h.H_top.inv_tendsto_atTop
  have h0 : TendstoInDistribution (fun i ω => π * ell (tau ((n i : ℝ) ^ ((1 : ℝ) / 2)) ω) ω / Real.log (n i)) l id
      (fun _ => W) (expMeasure 1) := by
    refine levy_real (fun i => ?_) measurable_id fun u => ?_
    · exact ((Measurable.of_discrete (f := fun k : ℕ => (k : ℝ))).comp (measurable_ell_tau _)).const_mul _ |>.div_const _
    · have e := exp_transform (w := 0) (u := u) le_rfl
      simp only [zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one] at e
      have hc := h.char (θ := fun i => u * π / Real.log (n i)) (ψ := fun _ => 0) (u := u) (w := 0) le_rfl ?_
        (by simpa using tendsto_const_nhds) ?_ (by simpa using tendsto_const_nhds) ?_
        (by simpa using tendsto_const_nhds) ?_
      · simp only [id]; rw [e]
        refine hc.congr fun i => integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only; congr 3; ring
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [h.H_top.eventually_gt_atTop 0] with i hi
        rw [cc_eq, add_zero]; field_simp
      · have := hHi.const_mul ((u * π) ^ 2)
        rw [mul_zero] at this
        refine this.congr' ?_
        filter_upwards [h.H_top.eventually_gt_atTop 0] with i hi
        simp only [Pi.inv_apply]; field_simp
      · have := h.al_small.const_mul (u * π)
        rw [mul_zero] at this
        exact this.congr fun i => by ring
      · have := (eps_tendsto h.r_top).const_mul (u * π)
        rw [mul_zero] at this
        refine this.congr' ?_
        filter_upwards [h.H_top.eventually_gt_atTop 0] with i hi
        field_simp
  refine law_same h0 (fun i => measurable_En _) (squeeze_zero (fun _ => Pr_nonneg _) (fun i => ?_) h.same_lim)
  refine Pr_mono fun ω hω hs => hω ?_
  simp only [En, hs.1]

/-- **The normalised crossings agree with the normalised local time.** -/
lemma cnt_en [l.IsCountablyGenerated] (h : Far l n r) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => Pr {ω | ε ≤ |cc * Cnt (r i) ((n i : ℝ) ^ ((1 : ℝ) / 2)) ω / Real.log (n i) - En (n i) ω|}) l (𝓝 0) := by
  have hHi := h.H_top.inv_tendsto_atTop
  have h0 := prob_of_char (μ := W) (l := l) (X := fun i ω => cc * Cnt (r i) ((n i : ℝ) ^ ((1 : ℝ) / 2)) ω / Real.log (n i) -
      π * ell (tau ((n i : ℝ) ^ ((1 : ℝ) / 2)) ω) ω / Real.log (n i)) (fun i => by
    refine Measurable.sub ?_ ?_
    · exact ((Measurable.of_discrete (f := fun k : ℕ => (k : ℝ))).comp (measurable_Cnt _ _)).const_mul _ |>.div_const _
    · exact ((Measurable.of_discrete (f := fun k : ℕ => (k : ℝ))).comp (measurable_ell_tau _)).const_mul _ |>.div_const _)
    (fun u => by
      have hsq : ∀ c : ℝ, Tendsto (fun i => Real.log (n i) * (c / Real.log (n i)) ^ 2) l (𝓝 0) := fun c => by
        have := hHi.const_mul (c ^ 2)
        rw [mul_zero] at this
        refine this.congr' ?_
        filter_upwards [h.H_top.eventually_gt_atTop 0] with i hi
        simp only [Pi.inv_apply]; field_simp
      have ha : ∀ c : ℝ, Tendsto (fun i => c / Real.log (n i) * al (r i)) l (𝓝 0) := fun c => by
        have := h.al_small.const_mul c
        rw [mul_zero] at this
        exact this.congr fun i => by ring
      have hc := h.char (θ := fun i => -(u * π) / Real.log (n i)) (ψ := fun i => u * cc / Real.log (n i))
        (u := 0) (w := 0) le_rfl ?_ ?_ (hsq _) (hsq _) (ha _) (ha _) ?_
      · simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero, div_one] at hc
        refine hc.congr fun i => integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only; congr 3; ring
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [h.H_top.eventually_gt_atTop 0] with i hi
        rw [cc_eq]; field_simp; ring
      · have := h.al_small.const_mul (-(u * π) * (u * cc))
        simp only [mul_zero] at this
        simp only [mul_zero, neg_zero]
        refine this.congr' ?_
        filter_upwards [h.H_top.eventually_gt_atTop 0] with i hi
        field_simp
      · have := (eps_tendsto h.r_top).const_mul (-(u * π))
        rw [mul_zero] at this
        refine this.congr' ?_
        filter_upwards [h.H_top.eventually_gt_atTop 0] with i hi
        field_simp) hε
  have h1 := h0.add h.same_lim
  rw [add_zero] at h1
  refine squeeze_zero (fun _ => Pr_nonneg _) (fun i => (Pr_mono ?_).trans (Pr_union _ _)) h1
  intro ω hω
  by_cases hs : Same (r i) ((n i : ℝ) ^ ((1 : ℝ) / 2)) (n i) ω
  · left
    simp only [mem_ofPred_eq, En, hs.1] at hω; exact hω
  · exact Or.inr hs

end Far

lemma far_log (h : Tendsto n l atTop) : Far l n fun i => Real.log (n i) where
  n_top := h
  r_top := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)
  small := loglogR.comp (tendsto_natCast_atTop_atTop.comp h)

end PlanarShortWindows
