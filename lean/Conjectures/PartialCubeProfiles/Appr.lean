import Conjectures.PartialCubeProfiles.Near

/-! # Every profile is approximated by tilts with strict slack -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal RealInnerProductSpace

namespace PartialCubeProfiles

variable {d : ℕ}

/-- Smoothing converges in the local mean square. -/
lemma mol_loc {h : Eu d → ℝ} (hm : AEStronglyMeasurable h volume) (hh : ∀ R, IntegrableOn (fun x => h x ^ 2) (Metric.ball 0 R))
    {φ : Eu d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => ∫ x, φ x * mol n volume h x ^ 2) atTop (𝓝 (∫ x, φ x * h x ^ 2)) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball 0
  obtain ⟨M, -, hM⟩ := bdd_of_supp hφ hc
  let k := indicator (Metric.ball (0 : Eu d) (R + 1)) h
  have hk : MemLp k 2 volume := by
    refine (memLp_two_iff_integrable_sq (hm.indicator Metric.isOpen_ball.measurableSet)).2 ?_
    have : (fun x => k x ^ 2) = indicator (Metric.ball (0 : Eu d) (R + 1)) fun x => h x ^ 2 := by
      funext x; simp only [k, indicator]; split_ifs <;> simp
    rw [this]; exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 (hh _)
  obtain ⟨h1, h2⟩ := mol_L2 hk
  have h3 := prod_lim h1 h1 hk hk h2 h2 hφ hM
  have h0 : ∀ x ∉ Metric.ball (0 : Eu d) R, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hR h)
  have e1 : ∀ x ∈ Metric.ball (0 : Eu d) R, k x = h x := fun x hx =>
    indicator_of_mem (Metric.ball_subset_ball (by linarith) hx) _
  have e2 : ∀ n, ∀ x ∈ Metric.ball (0 : Eu d) R, mol n volume k x = mol n volume h x := fun n x hx => by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    by_cases hy : y ∈ Metric.ball (0 : Eu d) (R + 1)
    · simp only [k, indicator_of_mem hy]
    · rw [ker_zero_one n, mul_zero, mul_zero]
      rw [mem_ball_zero_iff] at hx hy
      have := norm_sub_norm_le y x
      rw [norm_sub_rev] at this; linarith
  have e3 : ∀ u v : Eu d → ℝ, (∀ x ∈ Metric.ball (0 : Eu d) R, u x = v x) → ∫ x, φ x * (u x * u x) = ∫ x, φ x * v x ^ 2 := fun u v huv =>
    integral_congr_ae (ae_of_all _ fun x => by
      beta_reduce
      by_cases hx : x ∈ Metric.ball (0 : Eu d) R
      · rw [huv x hx]; ring
      · rw [h0 x hx]; ring)
  rw [e3 k h e1] at h3
  exact h3.congr fun n => e3 _ _ (e2 n)

lemma gsq_mul_le {φ ψ : Eu d → ℝ} (h : Smooth φ) (h' : Smooth ψ) {η : ℝ} (hη : 0 < η) (x : Eu d) :
    gsq (fun y => φ y * ψ y) x ≤ (1 + η) * (φ x ^ 2 * gsq ψ x) + (1 + 1 / η) * (gsq φ x * ψ x ^ 2) := by
  simp only [gsq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pd_mul (h.diff x) (h'.diff x)]
  set a := φ x * pd i ψ x
  set b := ψ x * pd i φ x
  have h1 : 0 ≤ (η * a - b) ^ 2 / η := by positivity
  have h2 : (η * a - b) ^ 2 / η = η * a ^ 2 - 2 * a * b + 1 / η * b ^ 2 := by field_simp; ring
  calc _ ≤ (1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2 := by nlinarith
    _ = _ := by simp only [a, b]; ring

lemma gsq_const_mul {ψ : Eu d → ℝ} (h : Smooth ψ) (c : ℝ) (x : Eu d) : gsq (fun y => c * ψ y) x = c ^ 2 * gsq ψ x := by
  simp only [gsq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := pd_mul (i := i) (differentiableAt_const (𝕜 := ℝ) (x := x) c) (h.diff x)
  rw [this]
  have h0 : pd i (fun _ : Eu d => c) x = 0 := by simp [pd]
  rw [h0]; ring

/-- Approximation by smooth functions of compact support. -/
lemma approx_cpt (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} {b : ℝ≥0∞} (hp : Prof h D b) (hb : 0 < b) (Φ : Finset (Eu d → ℝ))
    (hΦ : ∀ φ ∈ Φ, Continuous φ ∧ HasCompactSupport φ) {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∃ g : Eu d → ℝ, Smooth g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ φ ∈ Φ, |(∫ x, φ x * g x ^ 2) - ∫ x, φ x * h x ^ 2| ≤ δ) ∧ ∫ x, gsq g x ≤ D + ξ ∧ ENNReal.ofReal (∫ x, g x ^ 2) < b := by
  have hD := hp.hom.nonneg
  have hgr := hp.hom.grow hd
  obtain ⟨m1, m2, m3, ⟨A, m4⟩, -⟩ := hp.hom.mol hd
  have hA := (m4 0).A_nonneg
  obtain ⟨n, hn⟩ := ((Finset.eventually_all Φ).2 fun φ hφ =>
    Metric.tendsto_nhds.1 (mol_loc hp.hom.meas hgr.int (hΦ φ hφ).1 (hΦ φ hφ).2) (δ / 2) (by positivity)).exists
  set w := mol n volume h with hw
  have hw0 : ∀ x, 0 ≤ w x := mol_nonneg n _ hp.nonneg
  let c : ℕ → ℝ := fun T => 1 - 1 / ((T : ℝ) + 2)
  have hc0 : ∀ T, 0 ≤ c T := fun T => by
    have : 1 / ((T : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)])
    simp only [c]; linarith
  have hc1 : ∀ T, c T < 1 := fun T => by have : 0 < 1 / ((T : ℝ) + 2) := by positivity
                                         simp only [c]; linarith
  have hcl : Tendsto c atTop (𝓝 1) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
    have h2 : Tendsto c atTop (𝓝 (1 - 0)) := (this.const_sub 1).congr fun T => by simp [c]
    rwa [sub_zero] at h2
  let g : ℕ → Eu d → ℝ := fun T x => c T * (lc T x * w x)
  have g1 : ∀ T, Smooth (g T) := fun T => contDiff_const.mul ((lc_smooth T).mul (m1 n))
  have g2 : ∀ T, HasCompactSupport (g T) := fun T => ((lc_supp T).mul_right).mul_left
  have g3 : ∀ T x, 0 ≤ g T x := fun T x => mul_nonneg (hc0 T) (mul_nonneg (lc_nonneg T x) (hw0 x))
  have g4 : ∀ T x, g T x ≤ c T * w x := fun T x => mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hw0 x) (lc_le_one T x)) (hc0 T)
  have g5 : ∀ T x, g T x ≤ w x := fun T x => (g4 T x).trans (mul_le_of_le_one_left (hw0 x) (hc1 T).le)
  -- occupation
  have l1 : ∀ φ ∈ Φ, Tendsto (fun T => ∫ x, φ x * g T x ^ 2) atTop (𝓝 (∫ x, φ x * w x ^ 2)) := fun φ hφ => by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖φ x * w x ^ 2‖) (fun T =>
      ((hΦ φ hφ).1.mul ((g1 T).continuous.pow 2)).aestronglyMeasurable) ((m4 n).integrable_mul (hΦ φ hφ).1 (hΦ φ hφ).2).norm
      (fun T => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (g3 T x) (g5 T x) 2
    · have := hcl.mul ((lc_tendsto x).mul_const (w x))
      rw [one_mul, one_mul] at this
      exact (this.pow 2).const_mul _
  -- energy
  set η := ξ / (2 * (D + 1)) with hη
  have hη0 : 0 < η := by positivity
  have l2 : Tendsto (fun T : ℕ => (1 + 1 / η) * (9 * chiM d * A / T)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (9 * chiM d * A)).const_mul (1 + 1 / η)
  have g6 : ∀ T : ℕ, 0 < T → ∫ x, gsq (g T) x ≤ (1 + η) * D + (1 + 1 / η) * (9 * chiM d * A / T) := fun T hT => by
    have i1 : Integrable fun x => gsq (lc T) x * w x ^ 2 := (m4 n).integrable_mul (gsq_cont (lc_smooth T)) (gsq_supp (lc_supp T))
    have i2 : Integrable fun x => (1 + η) * gsq w x + (1 + 1 / η) * (gsq (lc T) x * w x ^ 2) := ((m2 n).const_mul _).add (i1.const_mul _)
    calc _ ≤ ∫ x, ((1 + η) * gsq w x + (1 + 1 / η) * (gsq (lc T) x * w x ^ 2)) := by
          refine integral_mono ((gsq_cont (g1 T)).integrable_of_hasCompactSupport (gsq_supp (g2 T))) i2 fun x => ?_
          have e1 : gsq (g T) x = c T ^ 2 * gsq (fun y => lc T y * w y) x := gsq_const_mul ((lc_smooth T).mul (m1 n)) _ x
          have e2 : c T ^ 2 ≤ 1 := pow_le_one₀ (hc0 T) (hc1 T).le
          have e3 : lc T x ^ 2 ≤ 1 := pow_le_one₀ (lc_nonneg T x) (lc_le_one T x)
          have e4 := gsq_mul_le (lc_smooth T) (m1 n) hη0 x
          have e5 := gsq_nonneg w x
          beta_reduce
          rw [e1]
          refine (mul_le_of_le_one_left (gsq_nonneg _ _) e2).trans (e4.trans ?_)
          have : lc T x ^ 2 * gsq w x ≤ gsq w x := mul_le_of_le_one_left e5 e3
          have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 + η by positivity)
          linarith
      _ = (1 + η) * (∫ x, gsq w x) + (1 + 1 / η) * ∫ x, gsq (lc T) x * w x ^ 2 := by
          rw [integral_add ((m2 n).const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (m3 n) (by positivity)) (mul_le_mul_of_nonneg_left ((m4 n).lc_cost hT) (by positivity))
  -- mass
  have g7 : ∀ T, ENNReal.ofReal (∫ x, g T x ^ 2) < b := fun T => by
    rcases eq_or_ne b ∞ with hbt | hbt
    · rw [hbt]; exact ENNReal.ofReal_lt_top
    have hi : Integrable fun x => h x ^ 2 := by
      refine ⟨hp.hom.meas.pow 2, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)]
      exact hp.mass.trans_lt hbt.lt_top
    have hmb : ENNReal.ofReal (∫ x, h x ^ 2) ≤ b := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by positivity)]; exact hp.mass
    have hl := locInt_of_balls (hgr.locInt hp.hom.meas)
    obtain ⟨j1, j2⟩ := mol_int n hi
    have hwi : Integrable fun x => w x ^ 2 := j1.mono' ((m1 n).continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact mol_sq n hl hi.locallyIntegrable x)
    have hwm : ∫ x, w x ^ 2 ≤ ∫ x, h x ^ 2 := (integral_mono hwi j1 (mol_sq n hl hi.locallyIntegrable)).trans j2.le
    have hgm : ∫ x, g T x ^ 2 ≤ c T ^ 2 * ∫ x, h x ^ 2 := by
      calc _ ≤ ∫ x, c T ^ 2 * w x ^ 2 := by
            refine integral_mono (((g1 T).continuous.pow 2).integrable_of_hasCompactSupport (sq_supp (g2 T))) (hwi.const_mul _) fun x => ?_
            beta_reduce
            rw [← mul_pow]; exact pow_le_pow_left₀ (g3 T x) (g4 T x) 2
        _ = c T ^ 2 * ∫ x, w x ^ 2 := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hwm (by positivity)
    have hc2 : c T ^ 2 < 1 := pow_lt_one₀ (hc0 T) (hc1 T) two_ne_zero
    have hI0 : 0 ≤ ∫ x, h x ^ 2 := integral_nonneg fun x => by positivity
    rcases hI0.eq_or_lt with h0 | h0
    · have h0' : ∫ x, h x ^ 2 = 0 := h0.symm
      rw [h0', mul_zero] at hgm
      rwa [ENNReal.ofReal_of_nonpos hgm]
    · have h0' : 0 < ∫ x, h x ^ 2 := h0
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff h0').2 (hgm.trans_lt ?_)) hmb
      exact mul_lt_of_lt_one_left h0' hc2
  obtain ⟨T, t1, t2, t3⟩ := (((Finset.eventually_all Φ).2 fun φ hφ =>
    Metric.tendsto_nhds.1 (l1 φ hφ) (δ / 2) (by positivity)).and ((l2.eventually_le_const (show 0 < ξ / 2 by positivity)).and
      (eventually_gt_atTop 0))).exists
  refine ⟨g T, g1 T, g2 T, g3 T, fun φ hφ => ?_, (g6 T t3).trans ?_, g7 T⟩
  · have a1 := t1 φ hφ; have a2 := hn φ hφ
    exact (dist_triangle _ _ _).trans ((add_le_add a1.le a2.le).trans (by linarith))
  · have : η * D ≤ ξ / 2 := by rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith

/-- **Approximation by tilts.** -/
theorem approx (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} {b : ℝ≥0∞} (hp : Prof h D b) (hb : 0 < b) (Φ : Finset (Eu d → ℝ))
    (hΦ : ∀ φ ∈ Φ, Continuous φ ∧ HasCompactSupport φ) {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∃ T : TD d, (∀ φ ∈ Φ, |(∫ x, φ x * T.u x ^ 2) - ∫ x, φ x * h x ^ 2| ≤ δ) ∧ T.E ≤ D + ξ ∧ ENNReal.ofReal T.m < b := by
  obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := approx_cpt hd hp hb Φ hΦ (half_pos hδ) (half_pos hξ)
  obtain ⟨R, hR⟩ := g2.isCompact.isBounded.subset_ball 0
  have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal ((∫ x, g x ^ 2) + t)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (∫ x, g x ^ 2))) := by
    have : Continuous fun t : ℝ => ENNReal.ofReal ((∫ x, g x ^ 2) + t) := ENNReal.continuous_ofReal.comp (by fun_prop)
    have := this.tendsto 0
    rw [add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, t1, t2⟩ := ((h1.eventually_lt_const g6).and self_mem_nhdsWithin).exists
  have t0 : 0 < t := t2
  have hL' : 0 < max R 1 := by positivity
  obtain ⟨L, hL⟩ := exists_nat_gt (max R 1)
  obtain ⟨T, a1, a2, a3⟩ := near (L := L) hL' hL g1 (fun x hx i => (coord_le_norm x i).trans_lt
    ((mem_ball_zero_iff.1 (hR hx)).trans_le (le_max_left _ _))) g3 (δ := min t (min (δ / 2) (ξ / 2))) (by positivity) Φ hΦ
  have m1 : min t (min (δ / 2) (ξ / 2)) ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have m2 : min t (min (δ / 2) (ξ / 2)) ≤ ξ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨T, fun φ hφ => ?_, ?_, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) t1⟩
  · have b1 := a1 φ hφ; have b2 := g4 φ hφ
    refine (abs_sub_le _ (∫ x, φ x * g x ^ 2) _).trans ?_
    linarith
  · have := (abs_le.1 a3).2; linarith
  · have := (abs_le.1 a2).2; linarith [min_le_left t (min (δ / 2) (ξ / 2))]

end PartialCubeProfiles
