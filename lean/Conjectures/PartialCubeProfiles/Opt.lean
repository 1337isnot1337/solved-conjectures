import Conjectures.PartialCubeProfiles.Var
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The cost of covering a fraction of a cube -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

lemma exp_mix {κ u v s : ℝ} (_hκ : 0 < κ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Real.exp (-(κ * ((1 - s) * u + s * v))) ≤ (1 - s) * Real.exp (-(κ * u)) + s * Real.exp (-(κ * v)) := by
  have := convexOn_exp.2 (mem_univ (-(κ * u))) (mem_univ (-(κ * v))) (show 0 ≤ 1 - s by linarith) h0 (by ring)
  simp only [smul_eq_mul] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; ring

lemma exp_mid_lt {κ u v : ℝ} (hκ : 0 < κ) (h : u ≠ v) :
    Real.exp (-(κ * (1 / 2 * u + 1 / 2 * v))) < 1 / 2 * Real.exp (-(κ * u)) + 1 / 2 * Real.exp (-(κ * v)) := by
  have := strictConvexOn_exp.2 (mem_univ (-(κ * u))) (mem_univ (-(κ * v)))
    (fun h' => h (by have := mul_left_cancel₀ hκ.ne' (neg_injective h'); exact this)) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at this
  refine lt_of_eq_of_lt ?_ this
  congr 1; ring

/-- The covered volume is concave in the density. -/
lemma cov_mix (hd : 3 ≤ d) {h h₀ h₁ : Eu d → ℝ} (m : AEStronglyMeasurable h volume) (m₀ : AEStronglyMeasurable h₀ volume) (m₁ : AEStronglyMeasurable h₁ volume)
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (he : ∀ᵐ x, h x ^ 2 = (1 - s) * h₀ x ^ 2 + s * h₁ x ^ 2) (a : ℝ) :
    (1 - s) * cov a h₀ + s * cov a h₁ ≤ cov a h := by
  rw [cov, cov, cov, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (Integrable.const_mul (dens_int m₀ a) _) (Integrable.const_mul (dens_int m₁ a) _)]
  refine integral_mono_ae ((Integrable.const_mul (dens_int m₀ a) _).add (Integrable.const_mul (dens_int m₁ a) _)) (dens_int m a) (ae_restrict_of_ae ?_)
  filter_upwards [he] with x hx
  have := exp_mix (u := h₀ x ^ 2) (v := h₁ x ^ 2) (ks_pos hd) h0 h1
  simp only [dens, hx]; linarith

lemma cov_mid_lt (hd : 3 ≤ d) {h h₀ h₁ : Eu d → ℝ} (m : AEStronglyMeasurable h volume) (m₀ : AEStronglyMeasurable h₀ volume) (m₁ : AEStronglyMeasurable h₁ volume)
    (he : ∀ᵐ x, h x ^ 2 = (1 - 1 / 2) * h₀ x ^ 2 + 1 / 2 * h₁ x ^ 2) {a : ℝ} (hne : ¬ ∀ᵐ x, x ∈ Qb d a → h₀ x ^ 2 = h₁ x ^ 2) :
    1 / 2 * cov a h₀ + 1 / 2 * cov a h₁ < cov a h := by
  have i0 := Integrable.const_mul (dens_int m₀ a) (1 / 2)
  have i1 := Integrable.const_mul (dens_int m₁ a) (1 / 2)
  have i01 : Integrable (fun x => 1 / 2 * dens h₀ x + 1 / 2 * dens h₁ x) (volume.restrict (Qb d a)) := i0.add i1
  have e : 1 / 2 * cov a h₀ + 1 / 2 * cov a h₁ = ∫ x in Qb d a, (1 / 2 * dens h₀ x + 1 / 2 * dens h₁ x) := by
    rw [cov, cov, ← integral_const_mul, ← integral_const_mul, ← integral_add i0 i1]
  have hle : ∀ᵐ x ∂(volume.restrict (Qb d a)), 0 ≤ dens h x - (1 / 2 * dens h₀ x + 1 / 2 * dens h₁ x) := ae_restrict_of_ae (by
    filter_upwards [he] with x hx
    have := exp_mix (u := h₀ x ^ 2) (v := h₁ x ^ 2) (s := 1 / 2) (ks_pos hd) (by norm_num) (by norm_num)
    simp only [dens, hx]; linarith)
  have hi := (dens_int m a).sub i01
  rw [e, ← sub_pos, cov, ← integral_sub (dens_int m a) i01]
  refine lt_of_le_of_ne (integral_nonneg_of_ae hle) fun h0 => hne ?_
  have := (integral_eq_zero_iff_of_nonneg_ae hle hi).1 h0.symm
  rw [EventuallyEq, ae_restrict_iff' (Qb_closed a).measurableSet] at this
  filter_upwards [this, he] with x hx hx2 hxQ
  by_contra hne
  have h3 := exp_mid_lt (ks_pos hd) hne
  have h4 : dens h x - (1 / 2 * dens h₀ x + 1 / 2 * dens h₁ x) = 0 := hx hxQ
  rw [show 1 - 1 / 2 = (1 / 2 : ℝ) by norm_num] at hx2
  simp only [dens, hx2] at h4; linarith

lemma cov_amp (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} {b : ℝ≥0∞} (hp : Prof h D b) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun c : ℝ => cov a fun x => c * h x) (𝓝 1) (𝓝 (cov a h)) :=
  cov_lim (Eventually.of_forall fun c => hp.hom.meas.const_mul c) hp.hom.meas (prof_amp hd hp) ha

/-- Approximation by smooth functions in all statistics. -/
lemma approx_seq (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} {b : ℝ≥0∞} (hp : Prof h D b) (hb : 0 < b) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ g : ℕ → Eu d → ℝ, (∀ n, Smooth (g n) ∧ HasCompactSupport (g n) ∧ (∀ x, 0 ≤ g n x) ∧ ∫ x, gsq (g n) x ≤ D + ξ ∧ ENNReal.ofReal (∫ x, g n x ^ 2) < b) ∧
      Tendsto (fun n => prof (g n)) atTop (𝓝 (prof h)) := by
  classical
  choose g g1 g2 g3 g4 g5 g6 using fun n : ℕ => approx_cpt hd hp hb ((Finset.range (n + 1)).image (te d)) (fun φ hφ => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hφ; exact te_spec j) (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity) hξ
  refine ⟨g, fun n => ⟨g1 n, g2 n, g3 n, g5 n, g6 n⟩, prof_tendsto hd (D := D + ξ) (Eventually.of_forall fun n => (prof_smooth (g1 n) (g2 n) (g3 n)).mono (g5 n) le_top) hp.hom fun j => ?_⟩
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat)
  filter_upwards [eventually_ge_atTop j] with n hn
  exact g4 n _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩)

/-- `h` has cost at most `a`, mass at most `t` and covers at least the fraction `p` of the cube `[-1,1]^d`. -/
structure Cvr (p : ℝ) (t : ℝ≥0∞) (a : ℝ) (h : Eu d → ℝ) : Prop where
  pr : Prof h (2 * d * a) t
  cv : p * 2 ^ d ≤ cov 1 h

/-- The least mass `-2^d g log(1-p)` for which the constraints could be met. -/
noncomputable def tz (d : ℕ) [NeZero d] (p : ℝ) : ℝ := -(2 ^ d * Real.log (1 - p)) / ks d

lemma tz_pos (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : 0 < tz d p := by
  have : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
  refine div_pos ?_ (ks_pos hd)
  have : (0 : ℝ) < 2 ^ d := by positivity
  nlinarith

/-- Strictly feasible functions above the least mass. -/
lemma feasible (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {t : ℝ≥0∞} (ht : ENNReal.ofReal (tz d p) < t) :
    ∃ (D : ℝ) (h : Eu d → ℝ) (t' : ℝ≥0∞), t' < t ∧ Prof h D t' ∧ p * 2 ^ d < cov 1 h := by
  have hκ := ks_pos (d := d) hd
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  set c₀ := tz d p / 2 ^ d with hc₀
  have hc0 : 0 < c₀ := div_pos (tz_pos hd hp hp1) h2d
  have hc₀' : Real.exp (-(ks d * c₀)) = 1 - p := by
    rw [hc₀, tz, show -(ks d * (-(2 ^ d * Real.log (1 - p)) / ks d / 2 ^ d)) = Real.log (1 - p) by field_simp, Real.exp_log (by linarith)]
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal ((c₀ + δ) * (2 * (1 + δ)) ^ d)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (tz d p))) := by
    have h1 : Continuous fun δ : ℝ => ENNReal.ofReal ((c₀ + δ) * (2 * (1 + δ)) ^ d) := ENNReal.continuous_ofReal.comp (by fun_prop)
    have h3 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have e : (c₀ + 0) * (2 * (1 + 0)) ^ d = tz d p := by rw [hc₀]; simp
    rwa [e] at h3
  obtain ⟨δ, h3, h4⟩ := ((hlim.eventually_lt_const ht).and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := h4
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := plateau (d := d) hδ
  set c := √(c₀ + δ)
  have hc2 : c ^ 2 = c₀ + δ := Real.sq_sqrt (by positivity)
  have g1 : Smooth fun x => c * f x := contDiff_const.mul f1
  have g2 : HasCompactSupport fun x => c * f x := f2.mul_left
  refine ⟨_, fun x => c * f x, _, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) h3, prof_smooth g1 g2 fun x => mul_nonneg (Real.sqrt_nonneg _) (f3 x).1, ?_⟩
  · have e : ∫ x in Qb d (1 + δ), (c₀ + δ) = (c₀ + δ) * (2 * (1 + δ)) ^ d := by
      rw [setIntegral_const, Qb_real (by positivity), smul_eq_mul, mul_comm]
    rw [← e, ← integral_indicator (Qb_closed _).measurableSet]
    refine integral_mono ((g1.continuous.pow 2).integrable_of_hasCompactSupport (sq_supp g2))
      ((integrable_indicator_iff (Qb_closed _).measurableSet).2 (integrableOn_const (Qb_fin _).ne)) fun x => ?_
    beta_reduce
    by_cases hx : x ∈ Qb d (1 + δ)
    · rw [indicator_of_mem hx, mul_pow, hc2]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (f3 x).1 (f3 x).2)
    · rw [indicator_of_notMem hx, f5 x hx]; simp
  · have e : cov 1 (fun x => c * f x) = ∫ _x in Qb d 1, (1 - Real.exp (-(ks d * (c₀ + δ)))) := by
      refine setIntegral_congr_fun (Qb_closed 1).measurableSet fun x hx => ?_
      simp only [dens, f4 x hx, mul_one, hc2]
    rw [e, setIntegral_const, Qb_real zero_le_one, smul_eq_mul, mul_one, mul_comm]
    refine mul_lt_mul_of_pos_left ?_ h2d
    have : Real.exp (-(ks d * (c₀ + δ))) < Real.exp (-(ks d * c₀)) := Real.exp_lt_exp.2 (by nlinarith)
    linarith

/-- **Strict slack.** At a small additional cost both constraints hold strictly. -/
lemma slack (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {t : ℝ≥0∞} (ht : ENNReal.ofReal (tz d p) < t) {a : ℝ} {h : Eu d → ℝ}
    (H : Cvr p t a h) {ε : ℝ} (hε : 0 < ε) : ∃ (h' : Eu d → ℝ) (t' : ℝ≥0∞), t' < t ∧ Prof h' (2 * d * (a + ε)) t' ∧ p * 2 ^ d < cov 1 h' := by
  have hd0 := d_pos (d := d)
  obtain ⟨D₁, h₁, t₁, c1, c2, c3⟩ := feasible hd hp hp1 ht
  have hD₁ := c2.hom.nonneg
  have hD := H.pr.hom.nonneg
  set s := min 1 (d * ε / (D₁ + 1)) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsD : s * D₁ ≤ d * ε := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (d * ε / (D₁ + 1))) hD₁
    refine this.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [mul_pos hd0 hε]
  obtain ⟨u, u1, u2⟩ := mix hd H.pr c2 hs0.le hs1
  have hcov := cov_mix hd u1.hom.meas H.pr.hom.meas c2.hom.meas hs0.le hs1 u2 1
  have hcov' : p * 2 ^ d < cov 1 u := by nlinarith [H.cv]
  have hmass : ENNReal.ofReal (1 - s) * t + ENNReal.ofReal s * t₁ ≤ t := by
    calc _ ≤ ENNReal.ofReal (1 - s) * t + ENNReal.ofReal s * t := add_le_add_right (mul_le_mul_right c1.le _) _
      _ = t := by rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hs0.le, sub_add_cancel, ENNReal.ofReal_one, one_mul]
  have hu : Prof u (2 * d * a + d * ε) t := u1.mono (by nlinarith) hmass
  obtain ⟨g, g1, g2⟩ := approx_seq hd hu (bot_le.trans_lt ht) (show 0 < d * ε by positivity)
  have hg : ∀ n, Prof (g n) (2 * d * a + d * ε + d * ε) (ENNReal.ofReal (∫ x, g n x ^ 2)) := fun n =>
    (prof_smooth (g1 n).1 (g1 n).2.1 (g1 n).2.2.1).mono (g1 n).2.2.2.1 le_rfl
  obtain ⟨n, hn⟩ := ((cov_lim (Eventually.of_forall fun n => (hg n).hom.meas) hu.hom.meas g2 one_pos).eventually_const_lt hcov').exists
  exact ⟨g n, _, (g1 n).2.2.2.2, (hg n).mono (le_of_eq (by ring)) le_rfl, hn⟩

end PartialCubeProfiles
