import Conjectures.LyonGammaMedian.Median
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv

/-!
# The Berg–Pedersen theorems

`0 < m'(a) < 1`, `m''(a) > 0` and `m(a) > a - 1/3` for the gamma median, proved unconditionally.
-/

namespace LyonGammaMedian

open Real Set Filter Topology MeasureTheory intervalIntegral

/-! ### Elementary facts about `w0`, `qf` -/

lemma qf_nonneg {a : ℝ} (_ha : -1 ≤ a) : 0 ≤ qf a := by
  have h1 := add_one_le_exp a
  have h2 : (1 + a) * exp (-a) ≤ exp a * exp (-a) :=
    mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h2
  unfold qf; linarith

lemma exp_neg_le_quadratic {a : ℝ} (ha : 0 ≤ a) : exp (-a) ≤ 1 - a + a ^ 2 / 2 := by
  have h1 := quadratic_le_exp_of_nonneg ha
  have h2 : 1 ≤ (1 - a + a ^ 2 / 2) * (1 + a + a ^ 2 / 2) := by
    nlinarith [sq_nonneg (a ^ 2)]
  have h3 : 0 ≤ 1 - a + a ^ 2 / 2 := by nlinarith [sq_nonneg (a - 1)]
  have h4 := mul_le_mul_of_nonneg_left h1 h3
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos a)]
  linarith

lemma qf_le_sq {a : ℝ} (ha : 0 ≤ a) : qf a ≤ a ^ 2 / 2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => t ^ 2 / 2 - qf t) (t - t * exp (-t)) t := by
    intro t
    have := ((hasDerivAt_pow 2 t).div_const 2).sub
      ((((hasDerivAt_id t).const_add 1).mul (hasDerivAt_neg t).exp).const_sub 1)
    refine this.congr_deriv ?_
    simp only [id]; push_cast; ring
  have mono : MonotoneOn (fun t => t ^ 2 / 2 - qf t) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => t - t * exp (-t)) (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
      (fun t ht => ?_)
    rw [interior_Ici] at ht
    have ht0 : (0:ℝ) < t := ht
    have : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have := mul_le_mul_of_nonneg_left this ht0.le
    linarith
  have := mono self_mem_Ici ha ha
  simp [qf] at this ⊢
  linarith

lemma qf_le_self {a : ℝ} (ha : 0 ≤ a) : qf a ≤ a := by
  have h1 := add_one_le_exp (-a)
  have h2 : 0 ≤ a * exp (-a) := mul_nonneg ha (exp_pos _).le
  unfold qf; linarith

lemma w0_pos (x s : ℝ) : 0 < w0 x s := exp_pos _

lemma w0_le_one {x s : ℝ} (hx : 0 < x) : w0 x s ≤ 1 := by
  refine exp_le_one_iff.2 ?_
  have h := add_one_le_exp (-(s / x))
  have : x * (1 - exp (-(s / x))) ≤ x * (s / x) :=
    mul_le_mul_of_nonneg_left (by linarith) hx.le
  rw [mul_div_cancel₀ s hx.ne'] at this
  linarith

lemma continuousAt_w0 {z : ℝ × ℝ} (hz : z.1 ≠ 0) : ContinuousAt (fun z : ℝ × ℝ => w0 z.1 z.2) z := by
  unfold w0; fun_prop (disch := exact hz)

lemma continuousAt_w {z : ℝ × ℝ} (hz : z.1 ≠ 0) : ContinuousAt (fun z : ℝ × ℝ => w z.1 z.2) z := by
  unfold w w0 qf; fun_prop (disch := exact hz)

lemma continuousAt_dw {z : ℝ × ℝ} (hz : z.1 ≠ 0) :
    ContinuousAt (fun z : ℝ × ℝ => dw z.1 z.2) z := by
  have h3 : z.1 ^ 3 ≠ 0 := pow_ne_zero 3 hz
  unfold dw w0 qf; fun_prop (disch := assumption)

lemma continuous_section {k : ℝ → ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hk : ∀ z : ℝ × ℝ, z.1 ≠ 0 → ContinuousAt (fun z : ℝ × ℝ => k z.1 z.2) z) :
    Continuous (k x) := by
  refine continuous_iff_continuousAt.2 (fun s => ?_)
  exact ContinuousAt.comp (g := fun z : ℝ × ℝ => k z.1 z.2) (hk (x, s) hx)
    (Continuous.prodMk_right x).continuousAt

lemma hasDerivAt_w0 {x : ℝ} (hx : x ≠ 0) (s : ℝ) :
    HasDerivAt (fun x => w0 x s) (w x s) x := by
  have a : HasDerivAt (fun x => -(s / x)) (s / x ^ 2) x := by
    have := ((hasDerivAt_inv hx).const_mul s).neg
    refine this.congr_deriv ?_
    ring
  have := (((hasDerivAt_id x).mul (a.exp.const_sub 1)).sub_const s).exp
  refine this.congr_deriv ?_
  unfold w w0 qf; simp only [id, Pi.mul_apply]
  field_simp
  ring

lemma hasDerivAt_w {x : ℝ} (hx : x ≠ 0) (s : ℝ) :
    HasDerivAt (fun x => w x s) (dw x s) x := by
  have a : HasDerivAt (fun x => s / x) (-(s / x ^ 2)) x := by
    have := (hasDerivAt_inv hx).const_mul s
    refine this.congr_deriv ?_
    ring
  have q' : HasDerivAt (fun x => qf (s / x)) (-(s ^ 2 / x ^ 3 * exp (-(s / x)))) x := by
    have := ((a.const_add 1).mul (a.neg.exp)).const_sub 1
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
    ring
  refine ((hasDerivAt_w0 hx s).mul q').congr_deriv ?_
  unfold dw w; ring

/-! ### Differentiating `∫₀^{y(x)} k(x,s) ds` -/

lemma hasDerivAt_param {k k' : ℝ → ℝ → ℝ} {x y : ℝ} (hx : 0 < x)
    (hk : ∀ z : ℝ × ℝ, z.1 ≠ 0 → ContinuousAt (fun z : ℝ × ℝ => k z.1 z.2) z)
    (hk' : ∀ z : ℝ × ℝ, z.1 ≠ 0 → ContinuousAt (fun z : ℝ × ℝ => k' z.1 z.2) z)
    (hd : ∀ x s : ℝ, x ≠ 0 → HasDerivAt (fun x => k x s) (k' x s) x) :
    HasDerivAt (fun x => ∫ s in (0:ℝ)..y, k x s) (∫ s in (0:ℝ)..y, k' x s) x := by
  have hb : Metric.ball x (x / 2) ∈ 𝓝 x := Metric.ball_mem_nhds _ (by linarith)
  have pos : ∀ t ∈ Metric.closedBall x (x / 2), t ≠ 0 := by
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    exact ne_of_gt (by linarith)
  have comp : IsCompact (Metric.closedBall x (x / 2) ×ˢ uIcc (0:ℝ) y) :=
    (isCompact_closedBall _ _).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := comp.exists_bound_of_continuousOn (f := fun z : ℝ × ℝ => k' z.1 z.2)
    (fun z hz => (hk' z (pos _ hz.1)).continuousWithinAt)
  have hx0 := hx.ne'
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := k) (F' := k')
    (x₀ := x) (a := 0) (b := y) (bound := fun _ => M) hb ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [isOpen_ne.mem_nhds hx0] with t ht
    exact (continuous_section ht hk).aestronglyMeasurable
  · exact (continuous_section hx0 hk).intervalIntegrable _ _
  · exact (continuous_section hx0 hk').aestronglyMeasurable
  · filter_upwards with s hs
    intro t ht
    exact hM (t, s) ⟨Metric.ball_subset_closedBall ht, uIoc_subset_uIcc hs⟩
  · exact intervalIntegrable_const
  · filter_upwards with s _
    intro t ht
    exact hd t s (pos t (Metric.ball_subset_closedBall ht))

/-- Mean value theorem for the upper end of the integral, in a form uniform in `x`. -/
lemma exists_increment {k : ℝ → ℝ → ℝ}
    (hk : ∀ z : ℝ × ℝ, z.1 ≠ 0 → ContinuousAt (fun z : ℝ × ℝ => k z.1 z.2) z)
    {x : ℝ} (hx : x ≠ 0) (a b : ℝ) :
    ∃ ξ ∈ uIcc a b, ∫ s in a..b, k x s = k x ξ * (b - a) := by
  have c := continuous_section hx hk
  have d : ∀ t, HasDerivAt (fun t => ∫ s in a..t, k x s) (k x t) t := fun t =>
    (c.integral_hasStrictDerivAt a t).hasDerivAt
  have cont : Continuous (fun t => ∫ s in a..t, k x s) :=
    continuous_iff_continuousAt.2 (fun t => (d t).continuousAt)
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope _ _ h cont.continuousOn (fun t _ => d t)
    refine ⟨ξ, Icc_subset_uIcc (Ioo_subset_Icc_self hξ), ?_⟩
    rw [e, integral_same, sub_zero, div_mul_cancel₀]
    exact sub_ne_zero.2 h.ne'
  · exact ⟨a, left_mem_uIcc, by rw [h, integral_same, sub_self, mul_zero]⟩
  · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope _ _ h cont.continuousOn (fun t _ => d t)
    refine ⟨ξ, Icc_subset_uIcc' (Ioo_subset_Icc_self hξ), ?_⟩
    rw [e, integral_same, zero_sub, neg_div, ← div_neg, neg_sub, div_mul_cancel₀]
    exact sub_ne_zero.2 h.ne

lemma exists_midpoint {k : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hk : ∀ z : ℝ × ℝ, z.1 ≠ 0 → ContinuousAt (fun z : ℝ × ℝ => k z.1 z.2) z)
    (hy : ContinuousAt y x) :
    ∃ ξ : ℝ → ℝ, Tendsto (fun t => k t (ξ t)) (𝓝 x) (𝓝 (k x (y x))) ∧
      ∀ᶠ t in 𝓝 x, ∫ s in (y x)..(y t), k t s = k t (ξ t) * (y t - y x) := by
  have h : ∀ t : ℝ, ∃ ξ : ℝ, t ≠ 0 →
      ξ ∈ uIcc (y x) (y t) ∧ ∫ s in (y x)..(y t), k t s = k t ξ * (y t - y x) := by
    intro t
    by_cases ht : t = 0
    · exact ⟨0, fun h => absurd ht h⟩
    · obtain ⟨ξ, h1, h2⟩ := exists_increment hk ht (y x) (y t)
      exact ⟨ξ, fun _ => ⟨h1, h2⟩⟩
  choose ξ hξ using h
  have ne : ∀ᶠ t in 𝓝 x, t ≠ 0 := isOpen_ne.mem_nhds hx.ne'
  refine ⟨ξ, ?_, ne.mono (fun t ht => (hξ t ht).2)⟩
  have lim : Tendsto ξ (𝓝 x) (𝓝 (y x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      (tendsto_iff_norm_sub_tendsto_zero.1 hy)
    refine ne.mono (fun t ht => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_sub_left_of_mem_uIcc (hξ t ht).1
  exact (hk (x, y x) hx.ne').tendsto.comp (tendsto_id.prodMk_nhds lim)

/-- The total derivative of `x ↦ ∫₀^{y x} k(x,s) ds` when `y` is differentiable. -/
lemma hasDerivAt_moving {k k' : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {x y' : ℝ} (hx : 0 < x)
    (hk : ∀ z : ℝ × ℝ, z.1 ≠ 0 → ContinuousAt (fun z : ℝ × ℝ => k z.1 z.2) z)
    (hk' : ∀ z : ℝ × ℝ, z.1 ≠ 0 → ContinuousAt (fun z : ℝ × ℝ => k' z.1 z.2) z)
    (hd : ∀ x s : ℝ, x ≠ 0 → HasDerivAt (fun x => k x s) (k' x s) x)
    (hy : HasDerivAt y y' x) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..(y t), k t s)
      (k x (y x) * y' + ∫ s in (0:ℝ)..(y x), k' x s) x := by
  obtain ⟨ξ, lim, ev⟩ := exists_midpoint hx hk hy.continuousAt
  have E := hasDerivAt_param (y := y x) hx hk hk' hd
  have D : HasDerivAt (fun t => ∫ s in (y x)..(y t), k t s) (k x (y x) * y') x := by
    rw [hasDerivAt_iff_tendsto_slope]
    have := (lim.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))).mul
      (hasDerivAt_iff_tendsto_slope.1 hy)
    refine this.congr' ?_
    filter_upwards [nhdsWithin_le_nhds ev] with t ht
    simp only [slope_def_field, integral_same, sub_zero]
    rw [ht, mul_div_assoc]
  refine (D.add E).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx.ne'] with t ht
  have c := continuous_section ht hk
  rw [Pi.add_apply, add_comm,
    integral_add_adjacent_intervals (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]

/-- The derivative of an implicitly defined upper end. -/
lemma hasDerivAt_implicit {k k' : ℝ → ℝ → ℝ} {y F : ℝ → ℝ} {x F' : ℝ} (hx : 0 < x)
    (hk : ∀ z : ℝ × ℝ, z.1 ≠ 0 → ContinuousAt (fun z : ℝ × ℝ => k z.1 z.2) z)
    (hk' : ∀ z : ℝ × ℝ, z.1 ≠ 0 → ContinuousAt (fun z : ℝ × ℝ => k' z.1 z.2) z)
    (hd : ∀ x s : ℝ, x ≠ 0 → HasDerivAt (fun x => k x s) (k' x s) x)
    (hy : ContinuousAt y x) (hF : HasDerivAt F F' x) (hne : k x (y x) ≠ 0)
    (heq : ∀ᶠ t in 𝓝 x, ∫ s in (0:ℝ)..(y t), k t s = F t) :
    HasDerivAt y ((F' - ∫ s in (0:ℝ)..(y x), k' x s) / k x (y x)) x := by
  obtain ⟨ξ, lim, ev⟩ := exists_midpoint hx hk hy
  have E := hasDerivAt_param (y := y x) hx hk hk' hd
  have D := hF.sub E
  rw [hasDerivAt_iff_tendsto_slope]
  have := (hasDerivAt_iff_tendsto_slope.1 D).div
    (lim.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))) hne
  refine this.congr' ?_
  have nz : ∀ᶠ t in 𝓝 x, k t (ξ t) ≠ 0 := lim.eventually_ne hne
  filter_upwards [nhdsWithin_le_nhds ev, nhdsWithin_le_nhds heq, nhdsWithin_le_nhds nz,
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx.ne')] with t h1 h2 h3 h4
  have c := continuous_section h4 hk
  have inc : F t - (∫ s in (0:ℝ)..(y x), k t s) = k t (ξ t) * (y t - y x) := by
    rw [← h2, ← h1, sub_eq_iff_eq_add', integral_add_adjacent_intervals
      (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  have base : F x - (∫ s in (0:ℝ)..(y x), k x s) = 0 := by
    rw [sub_eq_zero]; exact (heq.self_of_nhds).symm
  simp only [Pi.div_apply, slope_def_field, Pi.sub_apply, inc, base, sub_zero]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ h3]

/-! ### Bounds for `ψ` -/

lemma identity' {x : ℝ} (hx : 0 < x) : ∫ s in (0:ℝ)..(psi x), w0 x s = K x / 2 := by
  have := main_identity hx; linarith

lemma K_ge (x : ℝ) : 2 / 3 ≤ K x := by have := J_nonneg 0 x; unfold K; linarith
lemma K_le {x : ℝ} (hx : 0 < x) : K x ≤ 1 := by have := J0_le hx; unfold K; linarith
lemma K_le' {x : ℝ} (hx : 0 < x) : K x ≤ 2 / 3 + 8 / (135 * x) := by
  have := J_le hx 0
  have e : (8:ℝ) / 135 * ((Nat.factorial 0 : ℝ) / x ^ (0 + 1)) = 8 / (135 * x) := by
    simp; field_simp
  rw [e] at this
  unfold K; linarith

lemma w0_int {x a b : ℝ} (hx : x ≠ 0) : IntervalIntegrable (w0 x) volume a b :=
  (continuous_section hx (fun _ h => continuousAt_w0 h)).intervalIntegrable _ _

lemma psi_pos {x : ℝ} (hx : 0 < x) : 0 < psi x := by
  by_contra h
  push Not at h
  have h1 : 0 ≤ ∫ s in (psi x)..0, w0 x s :=
    intervalIntegral.integral_nonneg h (fun s _ => (w0_pos x s).le)
  rw [integral_symm, identity' hx] at h1
  have := K_ge x
  linarith

lemma psi_ge {x : ℝ} (hx : 0 < x) : 1 / 3 ≤ psi x := by
  have h0 := (psi_pos hx).le
  have h1 : ∫ s in (0:ℝ)..(psi x), w0 x s ≤ ∫ _ in (0:ℝ)..(psi x), (1:ℝ) :=
    integral_mono_on h0 (w0_int hx.ne') intervalIntegrable_const (fun s _ => w0_le_one hx)
  rw [identity' hx, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
  have := K_ge x
  linarith

lemma psi_le {x : ℝ} (hx : 0 < x) : psi x ≤ log 2 := by
  have h0 := (psi_pos hx).le
  have h1 : ∫ s in (0:ℝ)..(psi x), exp (-s) ≤ ∫ s in (0:ℝ)..(psi x), w0 x s := by
    refine integral_mono_on h0 (Continuous.intervalIntegrable (by fun_prop) _ _) (w0_int hx.ne')
      (fun s hs => exp_le_exp.2 ?_)
    have : exp (-(s / x)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg hs.1 hx.le))
    have := mul_nonneg hx.le (sub_nonneg.2 this)
    linarith
  have h2 : ∫ s in (0:ℝ)..(psi x), exp (-s) = 1 - exp (-psi x) := by
    rw [intervalIntegral.integral_comp_neg fun s => exp s, neg_zero, integral_exp, exp_zero]
  rw [h2, identity' hx] at h1
  have := K_le hx
  have h3 : (1:ℝ) / 2 ≤ exp (-psi x) := by linarith
  have h4 := log_le_log (by norm_num) h3
  rw [log_exp, one_div, log_inv] at h4
  linarith

lemma psi_le' {x : ℝ} (hx : 0 < x) : psi x ≤ 7 / 10 :=
  (psi_le hx).trans (by have := log_two_lt_d9; linarith)

/-- `ψ(x) ≤ 1/3 + 1/(10 x)`. -/
lemma psi_le_asymp {x : ℝ} (hx : 0 < x) : psi x ≤ 1 / 3 + 1 / (10 * x) := by
  have h0 := (psi_pos hx).le
  have h1 : ∫ s in (0:ℝ)..(psi x), (1 - s ^ 2 / (2 * x)) ≤ ∫ s in (0:ℝ)..(psi x), w0 x s := by
    refine integral_mono_on h0 (Continuous.intervalIntegrable (by fun_prop) _ _) (w0_int hx.ne')
      (fun s hs => ?_)
    have h2 := exp_neg_le_quadratic (div_nonneg hs.1 hx.le)
    have h3 : x * (s / x - (s / x) ^ 2 / 2) ≤ x * (1 - exp (-(s / x))) :=
      mul_le_mul_of_nonneg_left (by linarith) hx.le
    have e : x * (s / x - (s / x) ^ 2 / 2) = s - s ^ 2 / (2 * x) := by
      have := hx.ne'; field_simp
    rw [e] at h3
    have h4 := add_one_le_exp (x * (1 - exp (-(s / x))) - s)
    unfold w0; linarith
  have h2 : ∫ s in (0:ℝ)..(psi x), (1 - s ^ 2 / (2 * x)) = psi x - psi x ^ 3 / (6 * x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_div,
      integral_pow]
    simp; field_simp; ring
  rw [h2, identity' hx] at h1
  have := K_le' hx
  have c3 : psi x ^ 3 ≤ (7 / 10) ^ 3 := by have := psi_le' hx; gcongr
  have d : psi x ^ 3 / (6 * x) ≤ (7 / 10) ^ 3 / (6 * x) := by gcongr
  have e : (7 / 10 : ℝ) ^ 3 / (6 * x) + 8 / (135 * x) / 2 ≤ 1 / (10 * x) := by
    have : 0 ≤ x⁻¹ := (inv_pos.2 hx).le
    have e1 : (7 / 10 : ℝ) ^ 3 / (6 * x) + 8 / (135 * x) / 2 = (343 / 6000 + 4 / 135) * x⁻¹ := by
      field_simp; ring
    have e2 : (1:ℝ) / (10 * x) = 1 / 10 * x⁻¹ := by field_simp
    rw [e1, e2]; exact mul_le_mul_of_nonneg_right (by norm_num) this
  linarith

/-! ### Derivative of `ψ` -/

lemma continuousAt_psi {x : ℝ} (hx : 0 < x) : ContinuousAt psi x := by
  have side : ∀ y : ℝ, ContinuousAt (fun t => (∫ s in (0:ℝ)..y, w0 t s) - K t / 2) x := by
    intro y
    have a := hasDerivAt_param (k := w0) (k' := w) (y := y) hx (fun _ h => continuousAt_w0 h)
      (fun _ h => continuousAt_w h) (fun _ s h => hasDerivAt_w0 h s)
    have b : ContinuousAt K x := ((hasDerivAt_J hx 0).continuousAt.const_add (2/3))
    exact a.continuousAt.sub (b.div_const 2)
  have mono : ∀ t : ℝ, 0 < t → StrictMono (fun y => ∫ s in (0:ℝ)..y, w0 t s) := by
    intro t ht a b hab
    have : 0 < ∫ s in a..b, w0 t s :=
      intervalIntegral_pos_of_pos_on (w0_int ht.ne') (fun s _ => w0_pos t s) hab
    have e := integral_add_adjacent_intervals (w0_int (a := 0) (b := a) ht.ne')
      (w0_int (a := a) (b := b) ht.ne')
    show (∫ s in (0:ℝ)..a, w0 t s) < ∫ s in (0:ℝ)..b, w0 t s
    linarith
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have h1 : (∫ s in (0:ℝ)..y, w0 x s) - K x / 2 < 0 := by
      have := mono x hx hy
      simp only at this
      rw [identity' hx] at this; linarith
    filter_upwards [(side y).eventually_lt_const h1, Ioi_mem_nhds hx] with t ht ht0
    have : (∫ s in (0:ℝ)..y, w0 t s) < ∫ s in (0:ℝ)..(psi t), w0 t s := by
      rw [identity' ht0]; linarith
    exact (mono t ht0).lt_iff_lt.1 this
  · have h1 : 0 < (∫ s in (0:ℝ)..y, w0 x s) - K x / 2 := by
      have := mono x hx hy
      simp only at this
      rw [identity' hx] at this; linarith
    filter_upwards [(side y).eventually_const_lt h1, Ioi_mem_nhds hx] with t ht ht0
    have : (∫ s in (0:ℝ)..(psi t), w0 t s) < ∫ s in (0:ℝ)..y, w0 t s := by
      rw [identity' ht0]; linarith
    exact (mono t ht0).lt_iff_lt.1 this

noncomputable def Af (x : ℝ) : ℝ := ∫ s in (0:ℝ)..(psi x), w x s

/-- `ψ'`. -/
noncomputable def psi' (x : ℝ) : ℝ := -(Af x + J 1 x / 2) / w0 x (psi x)

lemma hasDerivAt_psi {x : ℝ} (hx : 0 < x) : HasDerivAt psi (psi' x) x := by
  have hK : HasDerivAt (fun t => K t / 2) (-J 1 x / 2) x :=
    ((hasDerivAt_J hx 0).const_add (2/3)).div_const 2
  have := hasDerivAt_implicit (k := w0) (k' := w) (y := psi) (F := fun t => K t / 2) hx
    (fun _ h => continuousAt_w0 h) (fun _ h => continuousAt_w h) (fun _ s h => hasDerivAt_w0 h s)
    (continuousAt_psi hx) hK (w0_pos _ _).ne'
    (by filter_upwards [Ioi_mem_nhds hx] with t ht using identity' ht)
  refine this.congr_deriv ?_
  unfold psi' Af; ring

lemma w_int {x a b : ℝ} (hx : x ≠ 0) : IntervalIntegrable (w x) volume a b :=
  (continuous_section hx (fun _ h => continuousAt_w h)).intervalIntegrable _ _

lemma Af_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ Af x :=
  intervalIntegral.integral_nonneg (psi_pos hx).le (fun _ hs =>
    mul_nonneg (w0_pos _ _).le (qf_nonneg (le_trans (by norm_num) (div_nonneg hs.1 hx.le))))

lemma Af_le {x : ℝ} (hx : 0 < x) : Af x ≤ psi x ^ 3 / (6 * x ^ 2) := by
  have h1 : Af x ≤ ∫ s in (0:ℝ)..(psi x), s ^ 2 / (2 * x ^ 2) := by
    refine integral_mono_on (psi_pos hx).le (w_int hx.ne')
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun s hs => ?_)
    have h2 := qf_le_sq (div_nonneg hs.1 hx.le)
    have h3 := mul_le_mul (w0_le_one (s := s) hx) h2 (qf_nonneg (le_trans (by norm_num) (div_nonneg hs.1 hx.le)))
      zero_le_one
    have e : s ^ 2 / (2 * x ^ 2) = 1 * ((s / x) ^ 2 / 2) := by
      have := hx.ne'; field_simp
    rw [e]; exact h3
  have e : ∫ s in (0:ℝ)..(psi x), s ^ 2 / (2 * x ^ 2) = psi x ^ 3 / (6 * x ^ 2) := by
    rw [intervalIntegral.integral_div, integral_pow]
    have := hx.ne'; simp; field_simp; ring
  linarith

lemma J1_le {x : ℝ} (hx : 0 < x) : J 1 x / 2 ≤ 4 / (135 * x ^ 2) := by
  have := J_le hx 1
  have e : (8:ℝ) / 135 * ((Nat.factorial 1 : ℝ) / x ^ (1 + 1)) = 2 * (4 / (135 * x ^ 2)) := by
    simp; field_simp; ring
  rw [e] at this; linarith

lemma J2_le {x : ℝ} (hx : 0 < x) : J 2 x / 2 ≤ 8 / (135 * x ^ 3) := by
  have := J_le hx 2
  have e : (8:ℝ) / 135 * ((Nat.factorial 2 : ℝ) / x ^ (2 + 1)) = 2 * (8 / (135 * x ^ 3)) := by
    simp [Nat.factorial]; field_simp
  rw [e] at this; linarith

lemma psi'_nonpos {x : ℝ} (hx : 0 < x) : psi' x ≤ 0 := by
  have := Af_nonneg hx
  have := J_nonneg 1 x
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (w0_pos _ _).le

lemma psi_antitone : AntitoneOn psi (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := psi') (convex_Ioi 0)
    (fun x hx => (continuousAt_psi hx).continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Ioi] at hx; exact (hasDerivAt_psi hx).hasDerivWithinAt
  · rw [interior_Ioi] at hx; exact psi'_nonpos hx

/-! ### `0 < m' < 1` -/

/-- `m'`. -/
noncomputable def med' (x : ℝ) : ℝ := exp (-phi x) * (1 + phi x - psi' x)

lemma phi_eq {x : ℝ} (hx : 0 < x) : phi x = psi x / x := by
  unfold psi; rw [mul_div_cancel_left₀ _ hx.ne']

lemma phi_pos {x : ℝ} (hx : 0 < x) : 0 < phi x := by
  rw [phi_eq hx]; exact div_pos (psi_pos hx) hx

lemma hasDerivAt_phi {x : ℝ} (hx : 0 < x) : HasDerivAt phi ((psi' x - phi x) / x) x := by
  have := (hasDerivAt_psi hx).div (hasDerivAt_id x) hx.ne'
  have e : phi =ᶠ[𝓝 x] fun t => psi t / t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using phi_eq ht
  refine (this.congr_of_eventuallyEq e).congr_deriv ?_
  rw [phi_eq hx]; simp only [id]; have := hx.ne'; field_simp

lemma hasDerivAt_med {x : ℝ} (hx : 0 < x) : HasDerivAt med (med' x) x := by
  have := (hasDerivAt_id x).mul (hasDerivAt_phi hx).neg.exp
  have e : med =ᶠ[𝓝 x] fun t => t * exp (-phi t) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using med_eq_exp ht
  refine (this.congr_of_eventuallyEq e).congr_deriv ?_
  unfold med'; simp only [id, Pi.neg_apply]; have := hx.ne'; field_simp; ring

lemma med'_pos {x : ℝ} (hx : 0 < x) : 0 < med' x := by
  have := phi_pos hx
  have := psi'_nonpos hx
  exact mul_pos (exp_pos _) (by linarith)

/-- Polynomial upper bound for `exp` on `[0,1]`. -/
noncomputable def expUp (t : ℝ) : ℝ :=
  1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 * 7 / 4320

lemma exp_le_expUp {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : exp t ≤ expUp t := by
  have := exp_bound' h0 h1 (n := 6) (by norm_num)
  refine this.trans (le_of_eq ?_)
  unfold expUp
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

lemma rho_bound {t : ℝ} (h1 : 1 / 3 ≤ t) (h2 : t ≤ 7 / 10) :
    exp t * (t / 6 + 4 / (135 * t ^ 2)) < 1 / 2 := by
  have piece : ∀ a b : ℝ, 0 < a → a ≤ t → t ≤ b → b ≤ 1 →
      expUp b * (b / 6 + 4 / (135 * a ^ 2)) < 1 / 2 →
      exp t * (t / 6 + 4 / (135 * t ^ 2)) < 1 / 2 := by
    intro a b ha hat htb hb h
    have ht : 0 < t := ha.trans_le hat
    have e1 : exp t ≤ expUp b :=
      (exp_le_exp.2 htb).trans (exp_le_expUp (by linarith) hb)
    have e2 : t / 6 + 4 / (135 * t ^ 2) ≤ b / 6 + 4 / (135 * a ^ 2) := by gcongr
    exact lt_of_le_of_lt (mul_le_mul e1 e2 (by positivity) ((exp_pos t).le.trans e1)) h
  rcases le_total t (2 / 5) with h | h
  · exact piece (1/3) (2/5) (by norm_num) h1 h (by norm_num) (by unfold expUp; norm_num)
  rcases le_total t (1 / 2) with h' | h'
  · exact piece (2/5) (1/2) (by norm_num) h h' (by norm_num) (by unfold expUp; norm_num)
  · exact piece (1/2) (7/10) (by norm_num) h' h2 (by norm_num) (by unfold expUp; norm_num)

lemma neg_psi'_le {x : ℝ} (hx : 0 < x) :
    -psi' x ≤ exp (psi x) * ((psi x ^ 3 / 6 + 4 / 135) / x ^ 2) := by
  have h1 : Af x + J 1 x / 2 ≤ (psi x ^ 3 / 6 + 4 / 135) / x ^ 2 := by
    have := Af_le hx
    have := J1_le hx
    have e : (psi x ^ 3 / 6 + 4 / 135) / x ^ 2
        = psi x ^ 3 / (6 * x ^ 2) + 4 / (135 * x ^ 2) := by
      have := hx.ne'; field_simp
    linarith
  have h2 : (w0 x (psi x))⁻¹ ≤ exp (psi x) := by
    unfold w0; rw [← exp_neg]
    refine exp_le_exp.2 ?_
    have : exp (-(psi x / x)) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (psi_pos hx).le hx.le))
    have := mul_nonneg hx.le (sub_nonneg.2 this)
    linarith
  have h3 : 0 ≤ Af x + J 1 x / 2 := by
    have := Af_nonneg hx
    have := J_nonneg 1 x
    linarith
  have e : -psi' x = (w0 x (psi x))⁻¹ * (Af x + J 1 x / 2) := by unfold psi'; ring
  rw [e]
  exact mul_le_mul h2 h1 h3 (exp_pos _).le

lemma med'_lt_one {x : ℝ} (hx : 0 < x) : med' x < 1 := by
  have h1 := neg_psi'_le hx
  have r := rho_bound (psi_ge hx) (psi_le' hx)
  have pp := psi_pos hx
  have fp := phi_pos hx
  have e : exp (psi x) * ((psi x ^ 3 / 6 + 4 / 135) / x ^ 2)
      = exp (psi x) * (psi x / 6 + 4 / (135 * psi x ^ 2)) * phi x ^ 2 := by
    rw [phi_eq hx]; have := hx.ne'; have := pp.ne'; field_simp
  have h2 : -psi' x < phi x ^ 2 / 2 := by
    refine lt_of_le_of_lt h1 ?_
    rw [e]
    have := mul_lt_mul_of_pos_right r (pow_pos fp 2)
    linarith
  have h3 := quadratic_le_exp_of_nonneg fp.le
  unfold med'
  rw [exp_neg, inv_mul_lt_one₀ (exp_pos _)]
  linarith

/-! ### Convexity -/

lemma hasDerivAt_Af {x : ℝ} (hx : 0 < x) :
    HasDerivAt Af (w x (psi x) * psi' x + ∫ s in (0:ℝ)..(psi x), dw x s) x :=
  hasDerivAt_moving hx (fun _ h => continuousAt_w h) (fun _ h => continuousAt_dw h)
    (fun _ s h => hasDerivAt_w h s) (hasDerivAt_psi hx)

/-- `ψ''`. -/
noncomputable def psi'' (x : ℝ) : ℝ :=
  (-(psi' x * (1 - exp (-(psi x / x))) - qf (psi x / x)) * (Af x + J 1 x / 2)
    + (-(w x (psi x) * psi' x + ∫ s in (0:ℝ)..(psi x), dw x s)) + J 2 x / 2)
    / w0 x (psi x)

lemma hasDerivAt_psi' {x : ℝ} (hx : 0 < x) : HasDerivAt psi' (psi'' x) x := by
  have hW : HasDerivAt (fun t => w0 t (psi t))
      (w0 x (psi x) * (-(psi' x * (1 - exp (-(psi x / x))) - qf (psi x / x)))) x := by
    have a : HasDerivAt (fun t => -(psi t / t)) (-((psi' x * x - psi x * 1) / x ^ 2)) x :=
      ((hasDerivAt_psi hx).div (hasDerivAt_id x) hx.ne').neg
    have := (((hasDerivAt_id x).mul (a.exp.const_sub 1)).sub (hasDerivAt_psi hx)).exp
    refine this.congr_deriv ?_
    unfold w0 qf; simp only [id, Pi.mul_apply, Pi.sub_apply]
    congr 1
    have := hx.ne'; field_simp; ring
  have hN := ((hasDerivAt_Af hx).add ((hasDerivAt_J hx 1).div_const 2)).neg
  have := hN.div hW (w0_pos x (psi x)).ne'
  refine this.congr_deriv ?_
  unfold psi''
  have := (w0_pos x (psi x)).ne'
  simp only [Pi.add_apply, Pi.neg_apply]
  field_simp
  ring

/-- `h₁(t) < 1` on `[1/3, 7/10]`. -/
lemma h1_bound {t : ℝ} (h1 : 1 / 3 ≤ t) (h2 : t ≤ 7 / 10) :
    exp t * (t ^ 3 / 6 + 4 / 135 + t / 3 + 8 / (135 * t ^ 2)) < 1 := by
  have piece : ∀ a b : ℝ, 0 < a → a ≤ t → t ≤ b → b ≤ 1 →
      expUp b * (b ^ 3 / 6 + 4 / 135 + b / 3 + 8 / (135 * a ^ 2)) < 1 →
      exp t * (t ^ 3 / 6 + 4 / 135 + t / 3 + 8 / (135 * t ^ 2)) < 1 := by
    intro a b ha hat htb hb h
    have ht : 0 < t := ha.trans_le hat
    have e1 : exp t ≤ expUp b :=
      (exp_le_exp.2 htb).trans (exp_le_expUp (by linarith) hb)
    have e2 : t ^ 3 / 6 + 4 / 135 + t / 3 + 8 / (135 * t ^ 2)
        ≤ b ^ 3 / 6 + 4 / 135 + b / 3 + 8 / (135 * a ^ 2) := by gcongr
    exact lt_of_le_of_lt (mul_le_mul e1 e2 (by positivity) ((exp_pos t).le.trans e1)) h
  rcases le_total t (17/50) with h | h
  · exact piece (1/3) (17/50) (by norm_num) h1 h (by norm_num) (by unfold expUp; norm_num)
  rcases le_total t (7/20) with g | g
  · exact piece (17/50) (7/20) (by norm_num) h g (by norm_num) (by unfold expUp; norm_num)
  rcases le_total t (37/100) with i | i
  · exact piece (7/20) (37/100) (by norm_num) g i (by norm_num) (by unfold expUp; norm_num)
  rcases le_total t (2/5) with j | j
  · exact piece (37/100) (2/5) (by norm_num) i j (by norm_num) (by unfold expUp; norm_num)
  rcases le_total t (9/20) with k | k
  · exact piece (2/5) (9/20) (by norm_num) j k (by norm_num) (by unfold expUp; norm_num)
  rcases le_total t (1/2) with l | l
  · exact piece (9/20) (1/2) (by norm_num) k l (by norm_num) (by unfold expUp; norm_num)
  rcases le_total t (3/5) with m | m
  · exact piece (1/2) (3/5) (by norm_num) l m (by norm_num) (by unfold expUp; norm_num)
  · exact piece (3/5) (7/10) (by norm_num) m h2 (by norm_num) (by unfold expUp; norm_num)

/-- `h₂(t) < 1` on `[0.366, 7/10]`. -/
lemma h2_bound {t : ℝ} (h1 : 366 / 1000 ≤ t) (h2 : t ≤ 7 / 10) :
    exp t * (t ^ 2 / 6 + 4 / (135 * t) + t / 3 + 8 / (135 * t ^ 2)) < 1 := by
  have piece : ∀ a b : ℝ, 0 < a → a ≤ t → t ≤ b → b ≤ 1 →
      expUp b * (b ^ 2 / 6 + 4 / (135 * a) + b / 3 + 8 / (135 * a ^ 2)) < 1 →
      exp t * (t ^ 2 / 6 + 4 / (135 * t) + t / 3 + 8 / (135 * t ^ 2)) < 1 := by
    intro a b ha hat htb hb h
    have ht : 0 < t := ha.trans_le hat
    have e1 : exp t ≤ expUp b :=
      (exp_le_exp.2 htb).trans (exp_le_expUp (by linarith) hb)
    have e2 : t ^ 2 / 6 + 4 / (135 * t) + t / 3 + 8 / (135 * t ^ 2)
        ≤ b ^ 2 / 6 + 4 / (135 * a) + b / 3 + 8 / (135 * a ^ 2) := by gcongr
    exact lt_of_le_of_lt (mul_le_mul e1 e2 (by positivity) ((exp_pos t).le.trans e1)) h
  rcases le_total t (372/1000) with h0 | h0'
  · exact piece (366/1000) (372/1000) (by norm_num) h1 h0 (by norm_num) (by unfold expUp; norm_num)
  rcases le_total t (19/50) with h1 | h1'
  · exact piece (372/1000) (19/50) (by norm_num) h0' h1 (by norm_num) (by unfold expUp; norm_num)
  rcases le_total t (2/5) with h2 | h2'
  · exact piece (19/50) (2/5) (by norm_num) h1' h2 (by norm_num) (by unfold expUp; norm_num)
  rcases le_total t (43/100) with h3 | h3'
  · exact piece (2/5) (43/100) (by norm_num) h2' h3 (by norm_num) (by unfold expUp; norm_num)
  rcases le_total t (47/100) with h4 | h4'
  · exact piece (43/100) (47/100) (by norm_num) h3' h4 (by norm_num) (by unfold expUp; norm_num)
  rcases le_total t (1/2) with h5 | h5'
  · exact piece (47/100) (1/2) (by norm_num) h4' h5 (by norm_num) (by unfold expUp; norm_num)
  rcases le_total t (27/50) with h6 | h6'
  · exact piece (1/2) (27/50) (by norm_num) h5' h6 (by norm_num) (by unfold expUp; norm_num)
  rcases le_total t (3/5) with h7 | h7'
  · exact piece (27/50) (3/5) (by norm_num) h6' h7 (by norm_num) (by unfold expUp; norm_num)
  rcases le_total t (13/20) with h8 | h8'
  · exact piece (3/5) (13/20) (by norm_num) h7' h8 (by norm_num) (by unfold expUp; norm_num)
  rcases le_total t (27/40) with h9 | h9'
  · exact piece (13/20) (27/40) (by norm_num) h8' h9 (by norm_num) (by unfold expUp; norm_num)
  exact piece (27/40) (7/10) (by norm_num) h9' h2 (by norm_num) (by unfold expUp; norm_num)

lemma med_one : med 1 = log 2 := by
  symm
  refine eq_med one_pos (log_nonneg one_le_two) ?_
  have h : ∫ t in (0:ℝ)..(log 2), ker 1 t = ∫ t in (0:ℝ)..(log 2), exp (-t) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    unfold ker; simp
  unfold P
  rw [h, intervalIntegral.integral_comp_neg fun s => exp s, neg_zero, integral_exp, exp_zero,
    exp_neg, exp_log two_pos, Gamma_one]
  norm_num

lemma psi_one : 366 / 1000 ≤ psi 1 := by
  have e : psi 1 = -log (log 2) := by
    unfold psi phi; rw [med_one, one_mul, one_div, log_inv]
  have h1 := log_two_lt_d9
  have h2 : log 2 < exp (-(366 / 1000)) := by
    have h3 := exp_bound' (x := 366/1000) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    have h4 : exp (366 / 1000) < 14420 / 10000 := by
      refine lt_of_le_of_lt h3 ?_
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    rw [exp_neg]
    have h5 : (14420 / 10000 : ℝ)⁻¹ < (exp (366 / 1000))⁻¹ := by
      exact inv_strictAnti₀ (exp_pos _) h4
    refine h1.trans (lt_of_le_of_lt ?_ h5)
    norm_num
  have h6 := log_lt_log (log_pos one_lt_two) h2
  rw [log_exp] at h6
  linarith

lemma psi''_lt {x : ℝ} (hx : 0 < x) : psi'' x < (psi' x - phi x) ^ 2 / x := by
  set a := phi x with ha
  set y := psi x with hy
  set P1 := a - psi' x with hP
  have a0 : 0 < a := phi_pos hx
  have y0 : 0 < y := psi_pos hx
  have hay : psi x / x = a := (phi_eq hx).symm
  have yx : y = a * x := by rw [hy, ← hay, div_mul_cancel₀ _ hx.ne']
  have d0 := psi'_nonpos hx
  have Pa : a ≤ P1 := by rw [hP]; linarith
  have P0 : 0 < P1 := a0.trans_le Pa
  set S := Af x + J 1 x / 2 with hS
  have S0 : 0 ≤ S := by
    have := Af_nonneg hx
    have := J_nonneg 1 x
    rw [hS]; linarith
  have Sle : S ≤ (y ^ 3 / 6 + 4 / 135) / x ^ 2 := by
    have := Af_le hx
    have := J1_le hx
    have e : (y ^ 3 / 6 + 4 / 135) / x ^ 2 = y ^ 3 / (6 * x ^ 2) + 4 / (135 * x ^ 2) := by
      have := hx.ne'; field_simp
    rw [hS, e, hy]; linarith
  -- the three terms
  set g1 := -(psi' x * (1 - exp (-a)) - qf a) with hg1
  have qa : 0 ≤ qf a := qf_nonneg (by linarith)
  have e1 : 1 - exp (-a) ≤ a := by have := add_one_le_exp (-a); linarith
  have e0 : 0 ≤ 1 - exp (-a) := by
    have : exp (-a) ≤ 1 := exp_le_one_iff.2 (by linarith)
    linarith
  have g1a : g1 ≤ P1 * a := by
    have h1 : -psi' x * (1 - exp (-a)) ≤ -psi' x * a :=
      mul_le_mul_of_nonneg_left e1 (by linarith)
    have h2 := qf_le_sq a0.le
    have h3 : 0 ≤ a ^ 2 := sq_nonneg a
    rw [hg1, hP]; nlinarith
  have g1b : g1 ≤ P1 := by
    have h1 : -psi' x * (1 - exp (-a)) ≤ -psi' x * 1 :=
      mul_le_mul_of_nonneg_left (by have := exp_pos (-a); linarith) (by linarith)
    have h2 := qf_le_self a0.le
    rw [hg1, hP]; nlinarith
  have intb : -(w x y * psi' x + ∫ s in (0:ℝ)..y, dw x s)
      ≤ P1 * a ^ 2 / 2 - a ^ 3 / 6 := by
    have h1 : w x y ≤ a ^ 2 / 2 := by
      unfold w
      rw [show y / x = a from by rw [hy]; exact hay]
      have := mul_le_mul (w0_le_one (s := y) hx) (qf_le_sq a0.le) qa zero_le_one
      linarith
    have h2 : -(∫ s in (0:ℝ)..y, dw x s) ≤ a ^ 3 / 3 := by
      rw [← intervalIntegral.integral_neg]
      have h3 : ∫ s in (0:ℝ)..y, -dw x s ≤ ∫ s in (0:ℝ)..y, s ^ 2 / x ^ 3 := by
        refine integral_mono_on y0.le
          ((continuous_section hx.ne' (fun _ h => continuousAt_dw h)).neg.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) (fun s hs => ?_)
        have i1 : exp (-(s / x)) ≤ 1 :=
          exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg hs.1 hx.le))
        have i2 : 0 ≤ s ^ 2 / x ^ 3 := div_nonneg (sq_nonneg _) (pow_nonneg hx.le _)
        have i3 : w0 x s * (s ^ 2 / x ^ 3 * exp (-(s / x))) ≤ 1 * (s ^ 2 / x ^ 3 * 1) :=
          mul_le_mul (w0_le_one hx) (mul_le_mul_of_nonneg_left i1 i2)
            (mul_nonneg i2 (exp_pos _).le) zero_le_one
        have i4 : 0 ≤ w0 x s * qf (s / x) ^ 2 := mul_nonneg (w0_pos _ _).le (sq_nonneg _)
        unfold dw; linarith
      have e : ∫ s in (0:ℝ)..y, s ^ 2 / x ^ 3 = a ^ 3 / 3 := by
        rw [intervalIntegral.integral_div, integral_pow, yx]
        have := hx.ne'; simp; field_simp; norm_num
      linarith
    have h4 : w x y * (-psi' x) ≤ a ^ 2 / 2 * (-psi' x) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have e : P1 * a ^ 2 / 2 - a ^ 3 / 6 = a ^ 2 / 2 * (-psi' x) + a ^ 3 / 3 := by
      rw [hP]; ring
    rw [e]; linarith
  have J2b : J 2 x / 2 ≤ a ^ 2 / x * (8 / (135 * y ^ 2)) := by
    have e : a ^ 2 / x * (8 / (135 * y ^ 2)) = 8 / (135 * x ^ 3) := by
      rw [yx]; have := hx.ne'; have := a0.ne'; field_simp
    rw [e]; exact J2_le hx
  have y13 : 1 / 3 ≤ y := psi_ge hx
  have y7 : y ≤ 7 / 10 := psi_le' hx
  have rest : -(w x y * psi' x + ∫ s in (0:ℝ)..y, dw x s) + J 2 x / 2
      ≤ P1 ^ 2 / x * (y / 2 - y / 6 + 8 / (135 * y ^ 2)) := by
    have br : 0 ≤ 8 / (135 * y ^ 2) - y / 6 := by
      rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by positivity)]
      have : y ^ 3 ≤ (7 / 10) ^ 3 := by gcongr
      nlinarith
    have e3 : a ^ 3 / 6 = a ^ 2 / x * (y / 6) := by rw [yx]; have := hx.ne'; field_simp
    have s1 : a ^ 2 / x * (8 / (135 * y ^ 2) - y / 6)
        ≤ P1 ^ 2 / x * (8 / (135 * y ^ 2) - y / 6) := by
      refine mul_le_mul_of_nonneg_right ?_ br
      gcongr
    have s2 : P1 * a ^ 2 / 2 ≤ P1 ^ 2 / x * (y / 2) := by
      have e : P1 ^ 2 / x * (y / 2) = P1 * (P1 * a) / 2 := by
        rw [yx]; have := hx.ne'; field_simp
      rw [e]
      have : P1 * (a * a) ≤ P1 * (P1 * a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Pa a0.le) P0.le
      nlinarith
    have e4 : P1 ^ 2 / x * (y / 2 - y / 6 + 8 / (135 * y ^ 2))
        = P1 ^ 2 / x * (y / 2) + P1 ^ 2 / x * (8 / (135 * y ^ 2) - y / 6) := by ring
    rw [mul_sub] at s1
    rw [e4]; rw [mul_sub]; linarith
  -- assemble
  have num : g1 * S + (-(w x y * psi' x + ∫ s in (0:ℝ)..y, dw x s)) + J 2 x / 2
      < P1 ^ 2 / x * exp (-y) := by
    have key : ∀ C : ℝ, g1 * S ≤ P1 ^ 2 / x * C →
        exp y * (C + y / 3 + 8 / (135 * y ^ 2)) < 1 →
        g1 * S + (-(w x y * psi' x + ∫ s in (0:ℝ)..y, dw x s)) + J 2 x / 2
          < P1 ^ 2 / x * exp (-y) := by
      intro C h1 h2
      have h3 : C + y / 3 + 8 / (135 * y ^ 2) < exp (-y) := by
        rw [exp_neg, ← one_div, lt_div_iff₀ (exp_pos y), mul_comm]
        exact h2
      have h4 := mul_lt_mul_of_pos_left h3 (div_pos (pow_pos P0 2) hx)
      have e : P1 ^ 2 / x * (C + y / 3 + 8 / (135 * y ^ 2))
          = P1 ^ 2 / x * C + P1 ^ 2 / x * (y / 2 - y / 6 + 8 / (135 * y ^ 2)) := by ring
      linarith
    have gS : ∀ G : ℝ, g1 ≤ G → 0 ≤ G → g1 * S ≤ G * ((y ^ 3 / 6 + 4 / 135) / x ^ 2) :=
      fun G hG G0 => (mul_le_mul_of_nonneg_right hG S0).trans (mul_le_mul_of_nonneg_left Sle G0)
    set c0 := y ^ 3 / 6 + 4 / 135 with hc0
    have c00 : 0 ≤ c0 := by positivity
    rcases le_or_gt 1 x with hx1 | hx1
    · refine key c0 ?_ (by rw [hc0]; exact h1_bound y13 y7)
      have s1 := gS (P1 * a) g1a (mul_nonneg P0.le a0.le)
      have s2 : P1 * a * (c0 / x ^ 2) ≤ P1 * P1 * (c0 / x ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Pa P0.le)
          (div_nonneg c00 (sq_nonneg _))
      have s3 : P1 * P1 * (c0 / x ^ 2) ≤ P1 ^ 2 / x * c0 := by
        have e : P1 * P1 * (c0 / x ^ 2) = P1 ^ 2 / x * c0 * (1 / x) := by
          have := hx.ne'; field_simp
        rw [e]
        refine mul_le_of_le_one_right (mul_nonneg (div_nonneg (sq_nonneg _) hx.le) c00) ?_
        rw [div_le_one hx]; exact hx1
      linarith
    · have y1 : 366 / 1000 ≤ y :=
        psi_one.trans (psi_antitone hx (mem_Ioi.2 one_pos) hx1.le)
      refine key (c0 / y) ?_ ?_
      · have s1 := gS P1 g1b P0.le
        have s2 : P1 * (c0 / x ^ 2) ≤ P1 * (P1 / a) * (c0 / x ^ 2) := by
          refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right P0.le ?_)
            (div_nonneg c00 (sq_nonneg _))
          rw [one_le_div a0]; exact Pa
        have e : P1 * (P1 / a) * (c0 / x ^ 2) = P1 ^ 2 / x * (c0 / y) := by
          rw [yx]; have := hx.ne'; have := a0.ne'; field_simp
        linarith
      · have e : c0 / y = y ^ 2 / 6 + 4 / (135 * y) := by
          rw [hc0]; have := y0.ne'; field_simp
        rw [e]; exact h2_bound y1 y7
  have w0le : exp (-y) ≤ w0 x y := by
    unfold w0
    refine exp_le_exp.2 ?_
    have : exp (-(y / x)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg y0.le hx.le))
    have := mul_nonneg hx.le (sub_nonneg.2 this)
    linarith
  have e : (psi' x - a) ^ 2 = P1 ^ 2 := by rw [hP]; ring
  rw [e]
  unfold psi''
  rw [hay, ← hS, ← hy, ← hg1, div_lt_iff₀ (w0_pos _ _)]
  exact num.trans_le (mul_le_mul_of_nonneg_left w0le (div_nonneg (sq_nonneg _) hx.le))

/-- `m''`. -/
noncomputable def med'' (x : ℝ) : ℝ :=
  exp (-phi x) * ((psi' x - phi x) ^ 2 / x - psi'' x)

lemma hasDerivAt_med' {x : ℝ} (hx : 0 < x) : HasDerivAt med' (med'' x) x := by
  have := (hasDerivAt_phi hx).neg.exp.mul
    (((hasDerivAt_phi hx).const_add 1).sub (hasDerivAt_psi' hx))
  refine this.congr_deriv ?_
  unfold med''; simp only [Pi.neg_apply, Pi.sub_apply]; have := hx.ne'; field_simp; ring

lemma med''_pos {x : ℝ} (hx : 0 < x) : 0 < med'' x :=
  mul_pos (exp_pos _) (sub_pos.2 (psi''_lt hx))

/-! ### Chen–Rubin -/

lemma strictAntiOn_med_sub : StrictAntiOn (fun x => med x - x) (Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun x => med' x - 1) (convex_Ioi 0)
    (fun x hx => ((hasDerivAt_med hx).continuousAt.sub continuousAt_id).continuousWithinAt)
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Ioi] at hx
    exact ((hasDerivAt_med hx).sub (hasDerivAt_id x)).hasDerivWithinAt
  · rw [interior_Ioi] at hx
    exact sub_neg.2 (med'_lt_one hx)

lemma med_sub_ge {x : ℝ} (hx : 0 < x) : -(1 / 3) - 1 / (10 * x) ≤ med x - x := by
  have h1 := psi_le_asymp hx
  have h2 := add_one_le_exp (-phi x)
  have h3 := mul_le_mul_of_nonneg_left h2 hx.le
  rw [← med_eq_exp hx] at h3
  have e : x * (-phi x + 1) = x - psi x := by unfold psi; ring
  linarith

theorem sub_third_lt_med {x : ℝ} (hx : 0 < x) : x - 1 / 3 < med x := by
  have h1 : -(1 / 3) ≤ med (x + 1) - (x + 1) := by
    have lim : Tendsto (fun y : ℝ => -(1 / 3) - 1 / (10 * y)) atTop (𝓝 (-(1 / 3) - 0)) := by
      refine Tendsto.const_sub _ ?_
      exact tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    rw [sub_zero] at lim
    refine le_of_tendsto lim ?_
    filter_upwards [eventually_gt_atTop (x + 1)] with y hy
    have hy0 : 0 < y := by linarith
    exact (med_sub_ge hy0).trans
      (strictAntiOn_med_sub.antitoneOn (show x + 1 ∈ Ioi 0 by exact mem_Ioi.2 (by linarith))
        hy0 hy.le)
  have h2 := strictAntiOn_med_sub (show x ∈ Ioi 0 from hx)
    (show x + 1 ∈ Ioi 0 from mem_Ioi.2 (by linarith)) (lt_add_one x)
  simp only at h2
  linarith

end LyonGammaMedian
