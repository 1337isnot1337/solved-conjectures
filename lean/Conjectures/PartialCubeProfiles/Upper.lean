import Conjectures.PartialCubeProfiles.Family

/-! # The statistics of all intervals and their limits -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

/-- Continuous functions of compact support. -/
abbrev Tst (d : ℕ) := {φ : Eu d → ℝ // Continuous φ ∧ HasCompactSupport φ}

/-- The values of the occupation measure and of all pattern measures on all tests, with the product topology.
The index `none` stands for the occupation measure. -/
abbrev Stat (d : ℕ) := Option (Pat d) × Tst d → ℝ

/-- The statistics of the positions at the times `i+1, …, i+N`, seen from `z` at scale `r`. -/
noncomputable def gam (r : ℝ) (z : Site d) (ω : Steps d) (i N : ℕ) : Stat d
  | (none, φ) => (∑ j ∈ Finset.Ioc i (i + N), φ.1 (r⁻¹ • emb (pos ω j - z))) / r ^ d
  | (some V, φ) => (∑' y : Site d, φ.1 (r⁻¹ • emb y) * (1 - ∏ j ∈ Finset.Ioc i (i + N), wt V (pos ω j - z - y))) / r ^ d

/-- The constant `c(V)`. -/
noncomputable def cap [NeZero d] (V : Pat d) : ℝ := capW (wt V) V.support

/-- The statistics of a profile. -/
noncomputable def prof [NeZero d] (h : Eu d → ℝ) : Stat d
  | (none, φ) => ∫ y, φ.1 y * h y ^ 2
  | (some V, φ) => ∫ y, φ.1 y * (1 - Real.exp (-(cap V * h y ^ 2)))

lemma Ioc_range {M : Type*} [CommMonoid M] (f : ℕ → M) (i N : ℕ) :
    ∏ j ∈ Finset.Ioc i (i + N), f j = ∏ t ∈ Finset.range N, f (i + 1 + t) := by
  rw [show Finset.Ioc i (i + N) = Finset.Ico (i + 1) (i + 1 + N) by ext; simp; omega, Finset.prod_Ico_eq_prod_range]
  simp

lemma pos_shift (ω : Steps d) (z : Site d) (i t : ℕ) : pos ω i - z + pos (shift i ω) t = pos ω (i + t) - z := by
  rw [pos_add]; abel

lemma gam_none (r : ℝ) (z : Site d) (ω : Steps d) (i N : ℕ) (φ : Tst d) :
    gam r z ω i N (none, φ) = occT r (pos ω (i + 1) - z) (shift (i + 1) ω) N φ.1 := by
  have := Ioc_range (M := Multiplicative ℝ) (fun j => .ofAdd (φ.1 (r⁻¹ • emb (pos ω j - z)))) i N
  have h : ∑ j ∈ Finset.Ioc i (i + N), φ.1 (r⁻¹ • emb (pos ω j - z)) =
      ∑ t ∈ Finset.range N, φ.1 (r⁻¹ • emb (pos ω (i + 1 + t) - z)) := this
  simp only [gam, occT, h, pos_shift]

lemma gam_some (r : ℝ) (z : Site d) (ω : Steps d) (i N : ℕ) (V : Pat d) (φ : Tst d) :
    gam r z ω i N (some V, φ) = trT (wt V) r (pos ω (i + 1) - z) (shift (i + 1) ω) N φ.1 := by
  simp only [gam, trT, prodW, Ioc_range, pos_shift]

/-- The statistics of the first `N` positions of a walk from `x`, the start included. -/
noncomputable def gam0 (r : ℝ) (x : Site d) (ω : Steps d) (N : ℕ) : Stat d
  | (none, φ) => occT r x ω N φ.1
  | (some V, φ) => trT (wt V) r x ω N φ.1

lemma gam_eq (r : ℝ) (z : Site d) (ω : Steps d) (i N : ℕ) :
    gam r z ω i N = gam0 r (pos ω (i + 1) - z) (shift (i + 1) ω) N := by
  funext ⟨o, φ⟩
  cases o with
  | none => exact gam_none r z ω i N φ
  | some V => exact gam_some r z ω i N V φ

/-- Limits do not change under a small change of scale. -/
lemma scale_lim {ι : Type*} {L : Filter ι} (T : ι → ℝ → (Eu d → ℝ) → ℝ) {r ρ : ι → ℝ}
    (hρ : ∀ᶠ i in L, 0 < ρ i) (hr : Tendsto (fun i => r i / ρ i) L (𝓝 1))
    (hs : ∀ i, 0 < r i → 0 < ρ i → ∀ g : Eu d → ℝ, T i (r i) g = (ρ i / r i) ^ d * T i (ρ i) fun y => g ((ρ i / r i) • y))
    (hT : ∀ i, 0 < ρ i → ∀ g g' χ : Eu d → ℝ, HasCompactSupport g → HasCompactSupport g' → HasCompactSupport χ → ∀ ε : ℝ,
      (∀ y, |g y - g' y| ≤ ε * χ y) → |T i (ρ i) g - T i (ρ i) g'| ≤ ε * T i (ρ i) χ)
    {I : (Eu d → ℝ) → ℝ} (hI : ∀ g, Continuous g → HasCompactSupport g → Tendsto (fun i => T i (ρ i) g) L (𝓝 (I g)))
    {g : Eu d → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) : Tendsto (fun i => T i (r i) g) L (𝓝 (I g)) := by
  have hlam : Tendsto (fun i => ρ i / r i) L (𝓝 1) := by
    have := hr.inv₀ one_ne_zero; simpa using this
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_ball 0
  set R := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hg0 : ∀ y, R ≤ ‖y‖ → g y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => by
    have := hR₀ h; rw [mem_ball_zero_iff] at this; linarith [le_max_left R₀ 1]
  obtain ⟨χ, h1, -, h3, h4⟩ := exists_continuous_one_zero_of_isCompact (isCompact_closedBall (0 : Eu d) (2 * R))
    isClosed_empty (disjoint_empty _)
  have key : Tendsto (fun i => T i (ρ i) fun y => g ((ρ i / r i) • y)) L (𝓝 (I g)) := by
    have h5 : Tendsto (fun i => T i (ρ i) (fun y => g ((ρ i / r i) • y)) - T i (ρ i) g) L (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      set M := |I χ| + 1 with hM
      have hM0 : 0 < M := by positivity
      obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hg) (ε / (2 * M)) (by positivity)
      filter_upwards [hρ, hr.eventually_const_lt one_half_lt_one, hlam.eventually_const_lt one_half_lt_one,
        (Metric.tendsto_nhds.1 hlam) (δ / (2 * R)) (by positivity),
        (hI χ χ.continuous h3).eventually_lt_const (show I χ < M by rw [hM]; linarith [le_abs_self (I χ)])] with i a1 a2 a3 a4 a5
      set l := ρ i / r i
      rw [Real.dist_eq] at a4
      have hl0 : l ≠ 0 := by intro h; rw [h] at a3; linarith
      rw [Real.dist_eq, sub_zero]
      refine lt_of_le_of_lt (hT i a1 (fun y => g (l • y)) g χ (hc.comp_smul hl0) hc h3 (ε / (2 * M)) fun y => ?_) ?_
      · by_cases hy : ‖y‖ ≤ 2 * R
        · rw [h1 (by simpa using hy), Pi.one_apply, mul_one]
          have := hu (a := l • y) (b := y) (by
            rw [dist_eq_norm, show l • y - y = (l - 1) • y by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
            calc _ ≤ |l - 1| * (2 * R) := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
              _ < δ / (2 * R) * (2 * R) := mul_lt_mul_of_pos_right a4 (by positivity)
              _ = δ := div_mul_cancel₀ _ (by positivity))
          rw [Real.dist_eq] at this; exact this.le
        · push Not at hy
          rw [hg0 y (by linarith), hg0 (l • y), sub_zero, abs_zero]
          · exact mul_nonneg (by positivity) (h4 y).1
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]; nlinarith
      · calc _ ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_left a5.le (by positivity)
          _ < ε := by field_simp; linarith
    simpa using h5.add (hI g hg hc)
  have h6 : Tendsto (fun i => (ρ i / r i) ^ d * T i (ρ i) fun y => g ((ρ i / r i) • y)) L (𝓝 (I g)) := by
    simpa using (hlam.pow d).mul key
  refine h6.congr' ?_
  filter_upwards [hρ, hr.eventually_const_lt one_half_lt_one] with i a1 a2
  have : 0 < r i := by
    have := mul_pos (show 0 < r i / ρ i by linarith) a1; rwa [div_mul_cancel₀ _ a1.ne'] at this
  exact (hs i this a1 g).symm

lemma occT_scale {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (x : Site d) (ω : Steps d) (N : ℕ) (g : Eu d → ℝ) :
    occT r x ω N g = (ρ / r) ^ d * occT ρ x ω N fun y => g ((ρ / r) • y) := by
  have e : ρ / r * ρ⁻¹ = r⁻¹ := by field_simp
  simp only [occT, smul_smul, e, div_pow]; field_simp

lemma trT_scale {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (w : Site d → ℝ) (x : Site d) (ω : Steps d) (N : ℕ) (g : Eu d → ℝ) :
    trT w r x ω N g = (ρ / r) ^ d * trT w ρ x ω N fun y => g ((ρ / r) • y) := by
  have e : ρ / r * ρ⁻¹ = r⁻¹ := by field_simp
  simp only [trT, smul_smul, e, div_pow]; field_simp

lemma occT_close {ρ : ℝ} (hρ : 0 < ρ) (x : Site d) (ω : Steps d) (N : ℕ) {g g' χ : Eu d → ℝ} {ε : ℝ}
    (h : ∀ y, |g y - g' y| ≤ ε * χ y) : |occT ρ x ω N g - occT ρ x ω N g'| ≤ ε * occT ρ x ω N χ := by
  rw [← occT_mul, occT, occT, ← sub_div, abs_div, abs_of_pos (pow_pos hρ d), ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => h _)) (by positivity)

lemma summ_sites {ρ : ℝ} (hρ : 0 < ρ) {g : Eu d → ℝ} (hc : HasCompactSupport g) (a : Site d → ℝ) :
    Summable fun z : Site d => g (ρ⁻¹ • emb z) * a z := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball 0
  refine summable_of_hasFiniteSupport ((gridB d 1 (R * ρ)).finite_toSet.subset fun z hz => ?_)
  have h1 := hR (subset_tsupport _ (left_ne_zero_of_mul hz))
  rw [mem_ball_zero_iff, norm_scale hρ, div_lt_iff₀ hρ] at h1
  exact mem_gridB_one h1.le

lemma trT_close {w : Site d → ℝ} {K : Finset (Site d)} (hw : IsPat w K) {ρ : ℝ} (hρ : 0 < ρ) (x : Site d) (ω : Steps d) (N : ℕ)
    {g g' χ : Eu d → ℝ} (h1 : HasCompactSupport g) (h2 : HasCompactSupport g') (h3 : HasCompactSupport χ) {ε : ℝ}
    (h : ∀ y, |g y - g' y| ≤ ε * χ y) : |trT w ρ x ω N g - trT w ρ x ω N g'| ≤ ε * trT w ρ x ω N χ := by
  have a : ∀ z, 0 ≤ 1 - prodW w x ω N z := fun z => by linarith [hw.prodW_le_one x ω N z]
  have s3 := (summ_sites hρ h3 fun z => 1 - prodW w x ω N z).mul_left ε
  rw [trT, trT, trT, ← sub_div, abs_div, abs_of_pos (pow_pos hρ d), ← mul_div_assoc,
    ← (summ_sites hρ h1 _).tsum_sub (summ_sites hρ h2 _), ← tsum_mul_left]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded s3.hasSum fun z => ?_
  rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (a z), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _) (a z)

lemma gam0_tendsto [NeZero d] {ι : Type*} {L : Filter ι} {r : ι → ℝ} {x : ι → Site d} {ω : ι → Steps d} {N : ι → ℕ} {h : Eu d → ℝ}
    (h1 : ∀ g : Eu d → ℝ, Continuous g → HasCompactSupport g → Tendsto (fun i => occT (r i) (x i) (ω i) (N i) g) L (𝓝 (∫ y, g y * h y ^ 2)))
    (h2 : ∀ (V : Pat d) (φ : Eu d → ℝ), Continuous φ → HasCompactSupport φ → Tendsto (fun i => trT (wt V) (r i) (x i) (ω i) (N i) φ) L
      (𝓝 (∫ y, φ y * (1 - Real.exp (-(capW (wt V) V.support * h y ^ 2)))))) :
    Tendsto (fun i => gam0 (r i) (x i) (ω i) (N i)) L (𝓝 (prof h)) := by
  refine tendsto_pi_nhds.2 ?_
  rintro ⟨_ | V, φ⟩
  · exact h1 φ.1 φ.2.1 φ.2.2
  · exact h2 V φ.1 φ.2.1 φ.2.2

/-- The limit of the statistics does not change under a small change of scale. -/
lemma gam0_scale [NeZero d] {ι : Type*} {L : Filter ι} {r ρ : ι → ℝ} {x : ι → Site d} {ω : ι → Steps d} {N : ι → ℕ} {h : Eu d → ℝ}
    (hρ0 : ∀ᶠ a in L, 0 < ρ a) (hr : Tendsto (fun a => r a / ρ a) L (𝓝 1))
    (H : Tendsto (fun a => gam0 (ρ a) (x a) (ω a) (N a)) L (𝓝 (prof h))) :
    Tendsto (fun a => gam0 (r a) (x a) (ω a) (N a)) L (𝓝 (prof h)) := by
  have H' := tendsto_pi_nhds.1 H
  refine gam0_tendsto (fun g h1 h2 => ?_) fun V g h1 h2 => ?_
  · exact scale_lim (I := fun g => ∫ y, g y * h y ^ 2) (fun a r g => occT r (x a) (ω a) (N a) g) hρ0 hr
      (fun a h1 h2 g => occT_scale h1 h2 _ _ _ g) (fun a h1 g g' χ _ _ _ ε h => occT_close h1 _ _ _ h)
      (fun g c1 c2 => H' (none, ⟨g, c1, c2⟩)) h1 h2
  · exact scale_lim (I := fun g => ∫ y, g y * (1 - Real.exp (-(capW (wt V) V.support * h y ^ 2)))) (fun a r g => trT (wt V) r (x a) (ω a) (N a) g) hρ0 hr
      (fun a h1 h2 g => trT_scale h1 h2 _ _ _ _ g) (fun a h1 g g' χ h2 h3 h4 ε h => trT_close (wt_pat V) h1 _ _ _ h2 h3 h4 h)
      (fun g c1 c2 => H' (some V, ⟨g, c1, c2⟩)) h1 h2

/-- **All limits are profiles.** Here the centres are such that the nearby positions lie in the sets `A k`. -/
theorem upper [NeZero d] (hd : 3 ≤ d) {τ C₀ : ℝ} (hτ : 0 ≤ τ) (m : ℕ → ℕ) (A : ℕ → Set (Site d))
    (hA : ∀ᶠ k in atTop, ∑ i ∈ Finset.range (m k), Pr {ω | pos ω i ∈ A k} ≤ C₀ * Real.exp (τ * (k * Real.log 2))) :
    ∀ᵐ ω ∂(W d), ∀ (ι : Type) (L : Ultrafilter ι) (k : ι → ℕ) (r : ι → ℝ) (z : ι → Site d) (i N : ι → ℕ) (b : ℝ≥0∞),
      Tendsto k L atTop → Tendsto (fun a => r a / dy d (k a)) L (𝓝 1) → (∀ᶠ a in L, i a + 1 + N a ≤ m (k a)) →
      (∀ H : ℝ, ∀ᶠ a in L, ∀ j < m (k a), ‖emb (pos ω j - z a)‖ ≤ H * r a → pos ω j ∈ A (k a)) →
      (∀ᶠ a in L, ENNReal.ofReal (N a / r a ^ d) ≤ b) →
      ∃ h, Prof h (2 * d * τ) b ∧ Tendsto (fun a => gam (r a) (z a) ω (i a) (N a)) L (𝓝 (prof h)) := by
  obtain ⟨F, hFc, hF, hlim⟩ := family hd hτ
  have h1 : ∀ᵐ ω ∂(W d), ∀ P ∈ F, ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ k in atTop, ∀ z : Site d,
      (∀ j < m k, ‖emb (pos ω j - z)‖ ≤ H * dy d k → pos ω j ∈ A k) →
      ∀ N i, i + N ≤ m k → P (dy d k) (pos ω i - z) (shift i ω) N := by
    refine (ae_ball_iff hFc).2 fun P hP => ?_
    obtain ⟨q', hq', hG⟩ := hF P hP
    obtain ⟨H, hH, h⟩ := hG.scan hd hq' m A hA
    filter_upwards [h] with ω hω using ⟨H, hH, hω⟩
  filter_upwards [h1] with ω hω ι L k r z i N b hk hr hm hz hb
  have hρ : Tendsto (fun a => dy d (k a)) L atTop := (dy_tendsto hd).comp hk
  have hρ0 := hρ.eventually_gt_atTop 0
  have hr' := hr.eventually_const_lt one_half_lt_one
  obtain ⟨h, hp, hocc, htr⟩ := hlim ι L (fun a => dy d (k a)) (fun a => pos ω (i a + 1) - z a) (fun a => shift (i a + 1) ω) N b hρ
    (fun P hP => by
      obtain ⟨H, hH, h⟩ := hω P hP
      filter_upwards [hk.eventually h, hm, hz (2 * H), hρ0, hr'] with a a1 a2 a3 a4 a5
      refine a1 (z a) (fun j hj hjz => a3 j hj (hjz.trans ?_)) _ _ a2
      rw [lt_div_iff₀ a4] at a5; nlinarith)
    (fun c hc => by
      rcases eq_or_ne b ∞ with hbt | hbt
      · rw [hbt] at hc; exact absurd hc not_top_lt
      have h2 : Tendsto (fun a => ENNReal.ofReal ((r a / dy d (k a)) ^ d) * b) L (𝓝 b) := by
        have h3 : Tendsto (fun a => ENNReal.ofReal ((r a / dy d (k a)) ^ d)) L (𝓝 1) := by
          have := (ENNReal.continuous_ofReal.tendsto _).comp (hr.pow d)
          rw [one_pow, ENNReal.ofReal_one] at this; exact this
        have := ENNReal.Tendsto.mul_const h3 (Or.inr hbt); simpa using this
      filter_upwards [h2.eventually_lt_const hc, hb, hρ0, hr'] with a a1 a2 a3 a4
      refine le_trans ?_ a1.le
      have hra : 0 < r a := by rw [lt_div_iff₀ a3] at a4; linarith
      refine le_trans (le_of_eq ?_) (mul_le_mul_right a2 _)
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [div_pow]; field_simp)
  refine ⟨h, hp, ?_⟩
  simp only [gam_eq]
  exact gam0_scale hρ0 hr (gam0_tendsto hocc htr)

end PartialCubeProfiles
