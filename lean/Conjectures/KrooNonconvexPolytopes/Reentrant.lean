import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Conjectures.KrooNonconvexPolytopes.Basic
import Conjectures.KrooNonconvexPolytopes.Jensen

/-!
# Decay at reentrant angles

Theorem 2 of the written proof. Near a boundary point where the gauge is the minimum of two
different linear functionals, homogeneous polynomials of degree `N` that are bounded by `C` on the
boundary are at most `C exp (-s N)`.
-/

open Set Filter Topology MeasureTheory Real
open scoped Interval

namespace KrooNonconvexPolytopes

/-! ## One variable -/

lemma ae_eval_sin_ne_zero (P : Polynomial ℝ) (hP : P ≠ 0) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ u : ℝ, P.eval (s / Real.sin u) ≠ 0 ∧ P.eval (-(s / Real.sin u)) ≠ 0 := by
  have hmp := (volume.measurePreserving_sub_left (π / 2)).quasiMeasurePreserving
  have h1 := hmp.ae (ae_eval_ne_zero P hP hs)
  have hP' : P.comp (-Polynomial.X) ≠ 0 := by
    intro h
    apply hP
    have := congrArg (fun Q ↦ Polynomial.comp Q (-Polynomial.X)) h
    simpa [Polynomial.comp_assoc] using this
  have h2 := hmp.ae (ae_eval_ne_zero _ hP' hs)
  filter_upwards [h1, h2] with u h1 h2
  simp only [Real.cos_pi_div_two_sub] at h1 h2
  exact ⟨h1.2, by simpa using h2.2⟩

/-- `log (B (1 + x)) ≤ 2 √B (1 + √a u ^ (-1/2))` if `x ≤ a / u`. -/
lemma log_growth_le {B a u x : ℝ} (hB : 1 ≤ B) (ha : 0 < a) (hu : 0 < u) (hx0 : 0 ≤ x)
    (hx : x ≤ a / u) :
    log (B * (1 + x)) ≤ 2 * √B * (1 + √a * u ^ (-(1 / 2) : ℝ)) := by
  have hB0 : 0 < B := by linarith
  have h1 : u ^ (-(1 / 2) : ℝ) = (√u)⁻¹ := by rw [rpow_neg hu.le, ← sqrt_eq_rpow]
  have h2 : √a * u ^ (-(1 / 2) : ℝ) = √(a / u) := by
    rw [h1, sqrt_div ha.le, div_eq_mul_inv]
  rw [h2]
  have h3 : 0 < B * (1 + x) := by positivity
  have h4 : log (B * (1 + x)) = 2 * log √(B * (1 + x)) := by
    rw [log_sqrt h3.le]; ring
  have h5 := log_le_sub_one_of_pos (sqrt_pos.2 h3)
  have h6 : √(B * (1 + x)) ≤ √B * (1 + √(a / u)) := by
    rw [sqrt_mul hB0.le]
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    rw [sqrt_le_left (by positivity)]
    nlinarith [sq_sqrt (div_pos ha hu).le, sqrt_nonneg (a / u)]
  rw [h4]; linarith

/-- The one-variable estimate behind Theorem 2. The number `s` depends only on `B` and `r`. -/
lemma line_bound {B r : ℝ} (hB : 1 ≤ B) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ (N : ℕ) (P : Polynomial ℝ) (C : ℝ), 0 < C →
      (∀ t, |P.eval t| ≤ C * (B * (1 + |t|)) ^ N) → (∀ t, |t| ≤ r → |P.eval t| ≤ C) →
      (∀ t, s ≤ t → t ≤ r → |P.eval t| ≤ C * exp (-(t / 2)) ^ N) →
      |P.eval 0| ≤ C * exp (-(s * N)) := by
  have hpi := Real.pi_pos
  set c : ℝ := 6 * √B * π / r + π with hc
  have hc0 : π ≤ c := by rw [hc]; have : 0 ≤ 6 * √B * π / r := by positivity
                         linarith
  set s : ℝ := r * exp (-(2 * c)) with hs
  have hs0 : 0 < s := by positivity
  have hsr : s ≤ r := by
    rw [hs]
    exact mul_le_of_le_one_right hr0.le (exp_le_one_iff.2 (by linarith))
  refine ⟨s, hs0, fun N P C hC h1 h2 h3 ↦ ?_⟩
  by_cases h0 : P.eval 0 = 0
  · rw [h0, abs_zero]; positivity
  have hP : P ≠ 0 := by rintro rfl; simp at h0
  set a : ℝ := π * s / (2 * r) with ha
  have ha0 : 0 < a := by positivity
  have har : a ≤ π / 2 := by
    rw [ha, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  have hlogr : log (π / 2 / a) = 2 * c := by
    have : π / 2 / a = exp (2 * c) := by
      rw [ha, hs, Real.exp_neg]
      field_simp
    rw [this, log_exp]
  obtain ⟨hi1, hi2⟩ := intervalIntegrable_log_sin P hP hs0
  set F : ℝ → ℝ := fun u ↦ log |P.eval (s / Real.sin u)| + log |P.eval (-(s / Real.sin u))|
    with hF
  have hFi : IntervalIntegrable F volume 0 (π / 2) := hi1.add hi2
  have hF1 : IntervalIntegrable F volume 0 a :=
    hFi.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [mem_uIcc]; left; exact ⟨ha0.le, har⟩))
  have hF2 : IntervalIntegrable F volume a (π / 2) :=
    hFi.mono_set (uIcc_subset_uIcc (by rw [mem_uIcc]; left; exact ⟨ha0.le, har⟩) right_mem_uIcc)
  have hae := ae_eval_sin_ne_zero P hP hs0
  -- the logarithm of a bound of the form `C q ^ N`
  have hlog : ∀ {t q : ℝ}, 0 < q → P.eval t ≠ 0 → |P.eval t| ≤ C * q ^ N →
      log |P.eval t| ≤ log C + N * log q := by
    intro t q hq ht h
    rw [← log_pow, ← log_mul hC.ne' (pow_pos hq N).ne']
    exact log_le_log (abs_pos.2 ht) h
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2) : ℝ)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hG1 : IntervalIntegrable (fun u : ℝ ↦ 2 * log C +
      N * (4 * √B) * (1 + √a * u ^ (-(1 / 2) : ℝ))) volume 0 a :=
    intervalIntegrable_const.add ((intervalIntegrable_const.add (hint1.const_mul _)).const_mul _)
  have hinv : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume a (π / 2) := by
    refine intervalIntegral.intervalIntegrable_inv (fun x hx ↦ ?_) continuousOn_id
    rw [uIcc_of_le har] at hx
    exact (ha0.trans_le hx.1).ne'
  have hG2 : IntervalIntegrable (fun u : ℝ ↦ 2 * log C + (-(N * s / 2)) * u⁻¹) volume a (π / 2) :=
    intervalIntegrable_const.add (hinv.const_mul _)
  have hJ : 2 / π * a = s / r := by rw [ha]; field_simp
  have hI1 : ∫ u in (0 : ℝ)..a, F u ≤ ∫ u in (0 : ℝ)..a, (2 * log C +
      N * (4 * √B) * (1 + √a * u ^ (-(1 / 2) : ℝ))) := by
    refine intervalIntegral.integral_mono_ae_restrict ha0.le hF1 hG1 ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae, compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with u hu hu0 hu'
    have hu1 : 0 < u := lt_of_le_of_ne hu'.1 (Ne.symm hu0)
    have h4 := Real.mul_le_sin hu1.le (hu'.2.trans har)
    have h5 : 0 < 2 / π * u := by positivity
    have hsin : 0 < Real.sin u := h5.trans_le h4
    have hx0 : 0 ≤ s / Real.sin u := by positivity
    have hx : s / Real.sin u ≤ a / u := by
      calc s / Real.sin u ≤ s / (2 / π * u) := by gcongr
        _ = r * (a / u) := by rw [ha]; field_simp
        _ ≤ a / u := mul_le_of_le_one_left (by positivity) hr1
    have h6 := log_growth_le hB ha0 hu1 hx0 hx
    have h7 := hlog (by positivity) hu.1 (h1 _)
    have h8 := hlog (by positivity) hu.2 (h1 _)
    rw [abs_neg] at h8
    rw [abs_of_nonneg hx0] at h7 h8
    have h9 := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) N)
    simp only [hF]
    linarith
  have hI2 : ∫ u in a..(π / 2), F u ≤
      ∫ u in a..(π / 2), (2 * log C + (-(N * s / 2)) * u⁻¹) := by
    refine intervalIntegral.integral_mono_ae_restrict har hF2 hG2 ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae] with u hu hu'
    have hu1 : 0 < u := ha0.trans_le hu'.1
    have h4 := Real.mul_le_sin hu1.le hu'.2
    have h5 : s / r ≤ Real.sin u := by
      rw [← hJ]
      exact (mul_le_mul_of_nonneg_left hu'.1 (by positivity)).trans h4
    have hsin : 0 < Real.sin u := (div_pos hs0 hr0).trans_le h5
    have h6 : s / Real.sin u ≤ r := by
      rw [div_le_iff₀ hsin]; rwa [div_le_iff₀ hr0, mul_comm] at h5
    have h7 : s ≤ s / Real.sin u := by
      rw [le_div_iff₀ hsin]; exact mul_le_of_le_one_right hs0.le (Real.sin_le_one u)
    have h8 : s * u⁻¹ ≤ s / Real.sin u := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hs0.le hsin (Real.sin_le hu1.le)
    have hx0 : 0 ≤ s / Real.sin u := by positivity
    have h9 := hlog (exp_pos _) hu.1 (h3 _ h7 h6)
    have h10 := hlog one_pos hu.2 (by
      rw [one_pow, mul_one]; exact h2 _ (by rwa [abs_neg, abs_of_nonneg hx0]))
    rw [log_exp] at h9
    rw [log_one, mul_zero, add_zero] at h10
    have h11 := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α := ℝ) N)
    simp only [hF]
    linarith
  have hE1 : ∫ u in (0 : ℝ)..a, (2 * log C + N * (4 * √B) * (1 + √a * u ^ (-(1 / 2) : ℝ))) =
      2 * log C * a + N * (12 * √B * a) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((intervalIntegrable_const.add (hint1.const_mul _)).const_mul _),
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      (hint1.const_mul _), intervalIntegral.integral_const_mul, integral_rpow (by norm_num)]
    have h4 : (-(1 / 2) + 1 : ℝ) = 1 / 2 := by norm_num
    rw [h4, zero_rpow (by norm_num), ← sqrt_eq_rpow]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have := mul_self_sqrt ha0.le
    linear_combination (N * (4 * √B) * 2) * this
  have hE2 : ∫ u in a..(π / 2), (2 * log C + (-(N * s / 2)) * u⁻¹) =
      2 * log C * (π / 2 - a) - N * s * c := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hinv.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_inv_of_pos ha0 (by positivity), hlogr]
    simp only [smul_eq_mul]
    ring
  have hmain := pi_mul_log_le P h0 hs0
  rw [← intervalIntegral.integral_add_adjacent_intervals hF1 hF2] at hmain
  have h12 : 12 * √B * a = s * (c - π) := by rw [ha, hc]; field_simp; ring
  rw [hE1, h12] at hI1
  rw [hE2] at hI2
  have h13 : π * log |P.eval 0| ≤ π * (log C - s * N) := by linarith
  have h14 := le_of_mul_le_mul_left h13 hpi
  rw [← exp_log (abs_pos.2 h0), ← exp_log hC, ← exp_add]
  exact exp_le_exp.2 (by linarith)

/-! ## The restriction to a line -/

/-- The restriction of a homogeneous polynomial to the line `t ↦ v + t w`. -/
lemma exists_line_restriction {d n : ℕ} {h : MvPolynomial (Fin d) ℝ} (hh : h.IsHomogeneous n)
    (v w : Fin d → ℝ) : ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧
      ∀ t : ℝ, P.eval t = MvPolynomial.eval (v + t • w) h := by
  refine ⟨∑ m ∈ h.support, Polynomial.C (h.coeff m) *
    ∏ i, (Polynomial.C (w i) * Polynomial.X + Polynomial.C (v i)) ^ m i, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
    have hd : ∑ i, m i = n := sum_exponents hh hm
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_prod_le _ _).trans ?_)
    rw [← hd]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine Polynomial.natDegree_pow_le.trans ?_
    calc _ ≤ m i * 1 := Nat.mul_le_mul le_rfl Polynomial.natDegree_linear_le
      _ = m i := mul_one _
  · intro t
    rw [MvPolynomial.eval_eq', Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The bound on the part `l₁ = 1` of the boundary near `v`. -/
lemma one_sided_decay {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsStarLike K) {v : Fin d → ℝ}
    (hv : v ∈ frontier K) (l₁ l₂ : (Fin d → ℝ) →L[ℝ] ℝ) (hne : l₁ ≠ l₂) (h1 : l₁ v = 1)
    (h2 : l₂ v = 1) (hp : ∀ᶠ x in 𝓝 v, gauge K x = min (l₁ x) (l₂ x)) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ y in 𝓝 v, y ∈ frontier K → l₁ y = 1 →
      ∀ (N : ℕ) (h : MvPolynomial (Fin d) ℝ), h.IsHomogeneous N → ∀ C : ℝ, 0 < C →
        (∀ x ∈ frontier K, |MvPolynomial.eval x h| ≤ C) →
        |MvPolynomial.eval y h| ≤ C * exp (-(s * N)) := by
  have hKne : K.Nonempty := ⟨v, hK.isCompact.isClosed.frontier_subset hv⟩
  obtain ⟨w, hw1, hw2⟩ : ∃ w, l₁ w = 0 ∧ l₂ w = -1 := by
    obtain ⟨x, hx⟩ : ∃ x, l₁ x ≠ l₂ x := by
      by_contra! h
      exact hne (ContinuousLinearMap.ext h)
    refine ⟨(l₁ x - l₂ x)⁻¹ • (x - l₁ x • v), ?_, ?_⟩
    · simp [h1]
    · have : l₁ x - l₂ x ≠ 0 := sub_ne_zero.2 hx
      simp only [map_smul, map_sub, h2, smul_eq_mul, mul_one]
      field_simp
      ring
  obtain ⟨b, hb0, hb⟩ := hK.exists_gauge_le hKne
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hp
  set W : ℝ := ‖w‖ + 1 with hW
  have hW0 : 0 < W := by positivity
  set r : ℝ := min 1 (ε / (2 * W)) with hr
  have hr0 : 0 < r := by positivity
  have hrW : r * ‖w‖ ≤ ε / 2 := by
    calc r * ‖w‖ ≤ ε / (2 * W) * W := by
          refine mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  obtain ⟨s, hs0, hs⟩ := line_bound (B := max 1 (b * (‖v‖ + ε + ‖w‖))) (le_max_left _ _) hr0
    (min_le_left _ _)
  refine ⟨s, hs0, ?_⟩
  have hU : ∀ᶠ y in 𝓝 v, l₂ y < 1 + s / 2 :=
    l₂.continuous.continuousAt.eventually_lt continuousAt_const (by rw [h2]; linarith)
  filter_upwards [Metric.ball_mem_nhds v (half_pos hε), hU] with y hy hyl hyK hy1 N h hh C hC hCb
  rw [mem_ball_iff_norm] at hy
  have hyn : ‖y‖ ≤ ‖v‖ + ε := by
    have := norm_add_le v (y - v)
    rw [add_sub_cancel] at this
    linarith
  have hnear : ∀ t : ℝ, |t| ≤ r → gauge K (y + t • w) = min 1 (l₂ y - t) := by
    intro t ht
    have : y + t • w ∈ Metric.ball v ε := by
      rw [mem_ball_iff_norm, show y + t • w - v = (y - v) + t • w by abel]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_right ht (norm_nonneg w)
      linarith
    rw [hball _ this, map_add, map_add, map_smul, map_smul, hw1, hw2, hy1]
    simp [sub_eq_add_neg]
  obtain ⟨P, -, hP⟩ := exists_line_restriction hh y w
  have hPb : ∀ t, |P.eval t| ≤ C * gauge K (y + t • w) ^ N := by
    intro t; rw [hP]; exact hK.abs_eval_le hv hh hCb _
  have key := hs N P C hC ?_ ?_ ?_
  · rw [hP, zero_smul, add_zero] at key; exact key
  · intro t
    refine (hPb t).trans ?_
    gcongr
    · exact gauge_nonneg _
    · calc gauge K (y + t • w) ≤ b * ‖y + t • w‖ := hb _
        _ ≤ b * (‖y‖ + |t| * ‖w‖) := by
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
        _ ≤ b * ((‖v‖ + ε + ‖w‖) * (1 + |t|)) := by
          gcongr
          nlinarith [abs_nonneg t, norm_nonneg v, norm_nonneg w,
            mul_nonneg (add_nonneg (norm_nonneg v) hε.le) (abs_nonneg t)]
        _ = b * (‖v‖ + ε + ‖w‖) * (1 + |t|) := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
  · intro t ht
    refine (hPb t).trans (mul_le_of_le_one_right hC.le (pow_le_one₀ (gauge_nonneg _) ?_))
    rw [hnear t ht]; exact min_le_left _ _
  · intro t hst htr
    refine (hPb t).trans ?_
    gcongr
    · exact gauge_nonneg _
    · rw [hnear t (by rwa [abs_of_nonneg (hs0.le.trans hst)])]
      refine (min_le_right _ _).trans ?_
      have := add_one_le_exp (-(t / 2))
      linarith

/-- **Exponential decay at a reentrant angle.** If the gauge of `K` is the minimum of two
different linear functionals near the boundary point `v`, there are `s > 0` and a neighbourhood of
`v` in the boundary on which every homogeneous polynomial of degree `N` that is bounded by `C` on
the boundary is at most `C exp (-s N)`. -/
theorem exponential_decay {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsStarLike K) {v : Fin d → ℝ}
    (hv : v ∈ frontier K) (l₁ l₂ : (Fin d → ℝ) →L[ℝ] ℝ) (hne : l₁ ≠ l₂) (h1 : l₁ v = 1)
    (h2 : l₂ v = 1) (hp : ∀ᶠ x in 𝓝 v, gauge K x = min (l₁ x) (l₂ x)) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ y in 𝓝[frontier K] v,
      ∀ (N : ℕ) (h : MvPolynomial (Fin d) ℝ), h.IsHomogeneous N → ∀ C : ℝ, 0 < C →
        (∀ x ∈ frontier K, |MvPolynomial.eval x h| ≤ C) →
        |MvPolynomial.eval y h| ≤ C * exp (-(s * N)) := by
  have hKne : K.Nonempty := ⟨v, hK.isCompact.isClosed.frontier_subset hv⟩
  obtain ⟨s, hs0, hs⟩ := one_sided_decay hK hv l₁ l₂ hne h1 h2 hp
  obtain ⟨s', hs0', hs'⟩ := one_sided_decay hK hv l₂ l₁ hne.symm h2 h1
    (hp.mono fun x hx ↦ by rw [hx, min_comm])
  refine ⟨min s s', lt_min hs0 hs0', ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hs, hs', hp] with y hy hy' hpy hyK N h hh C hC hCb
  have hg := (hK.mem_frontier_iff hKne).1 hyK
  rw [hpy] at hg
  rcases min_choice (l₁ y) (l₂ y) with h | h
  · refine (hy hyK (by rw [← h, hg]) N _ hh C hC hCb).trans ?_
    gcongr; exact min_le_left _ _
  · refine (hy' hyK (by rw [← h, hg]) N _ hh C hC hCb).trans ?_
    gcongr; exact min_le_right _ _

/-- **Theorem 2**, for limits along any sequence of degrees. -/
theorem subseqZeroSet_mem_nhdsWithin {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsStarLike K)
    {v : Fin d → ℝ} (hv : v ∈ frontier K) (l₁ l₂ : (Fin d → ℝ) →L[ℝ] ℝ) (hne : l₁ ≠ l₂)
    (h1 : l₁ v = 1) (h2 : l₂ v = 1) (hp : ∀ᶠ x in 𝓝 v, gauge K x = min (l₁ x) (l₂ x)) :
    subseqZeroSet K ∈ 𝓝[frontier K] v := by
  obtain ⟨s, hs0, hs⟩ := exponential_decay hK hv l₁ l₂ hne h1 h2 hp
  filter_upwards [hs, self_mem_nhdsWithin] with y hy hyK
  refine ⟨hyK, ?_⟩
  rintro f ⟨N, h, g, hN, hh, hg, hf⟩
  have hfc : ContinuousOn f (frontier K) :=
    hf.continuousOn (Eventually.of_forall fun k ↦
      ((continuous_eval (h k)).add (continuous_eval (g k))).continuousOn).frequently
  obtain ⟨M, hM⟩ := (hK.isCompact.of_isClosed_subset isClosed_frontier
    hK.isCompact.isClosed.frontier_subset).exists_bound_of_continuousOn hfc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM v hv)
  -- the two summands are bounded by `M + 1` on the boundary
  have hbd : ∀ᶠ k in atTop, ∀ x ∈ frontier K,
      |MvPolynomial.eval x (h k)| ≤ M + 1 ∧ |MvPolynomial.eval x (g k)| ≤ M + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hf 1 one_pos] with k hk x hx
    have hS : ∀ x ∈ frontier K,
        |MvPolynomial.eval x (h k) + MvPolynomial.eval x (g k)| ≤ M + 1 := by
      intro x hx
      have h1 := hk x hx
      have h2 := hM x hx
      rw [Real.dist_eq, abs_lt] at h1
      rw [Real.norm_eq_abs, abs_le] at h2
      rw [abs_le]; constructor <;> linarith
    have h1 := hS x hx
    have h2 := hS (-x) (hK.neg_mem_frontier hx)
    have e1 := eval_smul_homogeneous (hh k) (-1) x
    have e2 := eval_smul_homogeneous (hg k) (-1) x
    rw [neg_one_smul] at e1 e2
    rw [e1, e2, pow_succ] at h2
    rw [abs_le] at h1 h2
    simp only [abs_le]
    rcases neg_one_pow_eq_or ℝ (N k) with e | e <;> rw [e] at h2 <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hexp : Tendsto (fun k ↦ (M + 1) * exp (-(s * (N k : ℝ)))) atTop (𝓝 0) := by
    have : Tendsto (fun k ↦ s * (N k : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hs0
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp this).const_mul (M + 1)
  have hh0 : Tendsto (fun k ↦ MvPolynomial.eval y (h k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [hbd] with k hk
    exact hy _ _ (hh k) _ (by linarith) fun x hx ↦ (hk x hx).1
  have hg0 : Tendsto (fun k ↦ MvPolynomial.eval y (g k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [hbd] with k hk
    refine (hy _ _ (hg k) _ (by linarith) fun x hx ↦ (hk x hx).2).trans ?_
    push_cast
    gcongr
    linarith
  have := hh0.add hg0
  rw [add_zero] at this
  exact tendsto_nhds_unique (hf.tendsto_at hyK) this

/-- **Theorem 2.** Let `K = -K` be star-like, and let `v` be a boundary point near which the gauge
of `K` is the minimum of two different linear functionals with value `1` at `v`. Then `Z(K)`
contains a neighbourhood of `v` in the boundary of `K`. -/
theorem zeroSet_mem_nhdsWithin {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsStarLike K)
    {v : Fin d → ℝ} (hv : v ∈ frontier K) (l₁ l₂ : (Fin d → ℝ) →L[ℝ] ℝ) (hne : l₁ ≠ l₂)
    (h1 : l₁ v = 1) (h2 : l₂ v = 1) (hp : ∀ᶠ x in 𝓝 v, gauge K x = min (l₁ x) (l₂ x)) :
    zeroSet K ∈ 𝓝[frontier K] v :=
  mem_of_superset (subseqZeroSet_mem_nhdsWithin hK hv l₁ l₂ hne h1 h2 hp) (subseqZeroSet_subset K)

end KrooNonconvexPolytopes
