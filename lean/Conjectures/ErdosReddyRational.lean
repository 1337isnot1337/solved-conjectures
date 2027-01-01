import Conjectures.ErdosReddyRational.Construction
import Conjectures.ErdosReddyRational.Examples
import Conjectures.ErdosReddyRational.LocalApprox

/-!
# Rational approximation of reciprocals of monotone entire functions

`R n h` is the infimum of `‖h - P / Q‖` on `[0, ∞)` over complex polynomials `P`, `Q` of degree at
most `n` with `Q` zero-free on the ray.

* `theorem1`: for every positive `η n → 0` and `τ > 0` there is a real entire `F` of order `1/2` and
  type `τ`, increasing on the ray from `1` to `2`, with `η n ≤ R n h` for all large `n` and
  `h = 1 / F, F, 1 / (3 - F), 3 - F`; `theorem1_tendsto_zero`: these errors tend to `0`.
* `erdos_reddy_problem_nine`: the bound asked for in Problem 9 fails.
* `eq_const_of_bounded_ray`: the order `1/2` is minimal.
* `theorem2_upper`, `theorem2_examples`, `theorem2_examples_increasing`: Theorem 2.
* `increasing_upper`, `increasing_sharp`: the case of order `1/2` and one derivative.
* `lemma3`: the local rational approximation estimate.
* `not_monotone_example`: `2 + sin x / x`.
-/

open Complex Set MeasureTheory Filter Metric Asymptotics
open scoped Real Topology ContDiff

namespace ErdosReddyRational

/-- All four errors of Theorem 1 tend to zero. -/
theorem theorem1_tendsto_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : (F 0).re = 1)
    (hd : ∀ x : ℝ, 0 ≤ x → 0 < deriv (fun t : ℝ => (F t).re) x)
    (hl : Tendsto (fun x : ℝ => (F x).re) atTop (𝓝 2)) :
    Tendsto (fun n => R n (fun x => ((F x).re)⁻¹)) atTop (𝓝 0) ∧
      Tendsto (fun n => R n (fun x => (F x).re)) atTop (𝓝 0) ∧
      Tendsto (fun n => R n (fun x => (3 - (F x).re)⁻¹)) atTop (𝓝 0) ∧
      Tendsto (fun n => R n (fun x => 3 - (F x).re)) atTop (𝓝 0) := by
  set f : ℝ → ℝ := fun x => (F x).re with hf
  have hc : Continuous f := continuous_re.comp (hF.continuous.comp continuous_ofReal)
  have hmono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    exact hd x (le_of_lt hx)
  have h12 : ∀ x ∈ Ici (0 : ℝ), 1 ≤ f x ∧ f x ≤ 2 := by
    intro x hx
    refine ⟨?_, ge_of_tendsto hl ?_⟩
    · have h := hmono.monotoneOn self_mem_Ici hx hx
      have h1 : f 0 = 1 := by simp [hf, h0]
      rwa [h1] at h
    · filter_upwards [eventually_ge_atTop x] with y hy
      exact hmono.monotoneOn hx (le_trans hx hy) hy
  refine ⟨tendsto_R_zero (L := (2 : ℝ)⁻¹) (hc.continuousOn.inv₀ fun x hx => ?_)
      (hl.inv₀ two_ne_zero),
    tendsto_R_zero hc.continuousOn hl,
    tendsto_R_zero (L := (3 - 2 : ℝ)⁻¹)
      ((continuousOn_const.sub hc.continuousOn).inv₀ fun x hx => ?_)
      ((hl.const_sub 3).inv₀ (by norm_num)),
    tendsto_R_zero (continuousOn_const.sub hc.continuousOn) (hl.const_sub 3)⟩
  · exact (lt_of_lt_of_le one_pos (h12 x hx).1).ne'
  · exact (show (0 : ℝ) < 3 - f x by linarith [(h12 x hx).2]).ne'

/-- **Problem 9 of Erdős and Reddy has a negative answer**: there is a real entire function,
increasing on the ray from `1` to `2`, of order `1/2` and type `τ`, such that for every `ε > 0` the
error of its reciprocal exceeds `exp (-n / (log n) ^ (1 + ε))` for all large `n`. -/
theorem erdos_reddy_problem_nine (τ : ℝ) (hτ : 0 < τ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, (F x).im = 0) ∧ HasOrderType F (1 / 2) τ ∧
      (F 0).re = 1 ∧ (∀ x : ℝ, 0 ≤ x → 0 < deriv (fun t : ℝ => (F t).re) x) ∧
      Tendsto (fun x : ℝ => (F x).re) atTop (𝓝 2) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (Real.exp (-n / Real.log n ^ (1 + ε))) <
          R n (fun x => ((F x).re)⁻¹) := by
  obtain ⟨F, hF, hr, ho, h0, hd, hl, hR⟩ := theorem1 τ hτ (fun n => 1 / ((n : ℝ) + 1))
    (fun n => by positivity) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨F, hF, hr, ho, h0, hd, hl, fun ε hε => ?_⟩
  have h1 : ∀ᶠ x : ℝ in atTop, 2 * Real.log x ^ (2 + ε) < x := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 + ε) one_pos).bound (c := 1 / 4) (by norm_num)
    filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
    rw [Real.rpow_one, Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at hx
    linarith
  filter_upwards [hR, tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 3]
    with n hn h2 h3
  refine lt_of_lt_of_le ?_ hn.1
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hsucc : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < n + 1)
      (show (n : ℝ) + 1 ≤ n ^ 2 by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hkey : Real.log ((n : ℝ) + 1) < n / Real.log n ^ (1 + ε) := by
    rw [lt_div_iff₀ (Real.rpow_pos_of_pos hlog _)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsucc
      (Real.rpow_nonneg hlog.le _)) (lt_of_le_of_lt (le_of_eq ?_) h2)
    have e : Real.log n ^ (2 + ε) = Real.log n * Real.log n ^ (1 + ε) := by
      conv_rhs => lhs; rw [← Real.rpow_one (Real.log n)]
      rw [← Real.rpow_add hlog]
      congr 1; ring
    rw [e, mul_assoc]
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), one_div,
    ← Real.exp_log (show (0 : ℝ) < n + 1 by linarith), ← Real.exp_neg, neg_div]
  exact Real.exp_lt_exp.2 (neg_lt_neg hkey)

/-- Subtracting from a constant preserves a positive type. -/
lemma HasOrderType.const_sub {F : ℂ → ℂ} {ρ σ : ℝ} (h : HasOrderType F ρ σ)
    (hF : Continuous F) (hρ : 0 < ρ) (hσ : 0 < σ) (c : ℂ) :
    HasOrderType (fun z => c - F z) ρ σ := by
  have hG : Continuous fun z => c - F z := continuous_const.sub hF
  have h1 : ∀ r : ℝ, 0 ≤ r → maxMod (fun z => c - F z) r ≤ maxMod F r + ‖c‖ := by
    intro r _
    refine maxMod_le (add_nonneg (maxMod_nonneg _ _) (norm_nonneg _)) fun z hz => ?_
    rw [← hz, add_comm]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (le_maxMod hF z))
  have h2 : ∀ r : ℝ, 0 ≤ r → maxMod F r ≤ maxMod (fun z => c - F z) r + ‖c‖ := by
    intro r _
    refine maxMod_le (add_nonneg (maxMod_nonneg _ _) (norm_nonneg _)) fun z hz => ?_
    have h3 := le_maxMod hG z
    have h4 := norm_sub_norm_le (F z) c
    rw [norm_sub_rev] at h4
    rw [← hz]
    linarith
  have hrρ : Tendsto (fun r : ℝ => r ^ ρ) atTop atTop := tendsto_rpow_atTop hρ
  constructor
  · intro ε hε
    filter_upwards [h.1 (ε / 2) (half_pos hε), eventually_ge_atTop 0,
      hrρ.eventually_ge_atTop (Real.log (1 + ‖c‖) / (ε / 2))] with r hr hr0 hbig
    rw [div_le_iff₀ (half_pos hε)] at hbig
    have hc0 : 0 ≤ Real.log (1 + ‖c‖) := Real.log_nonneg (by linarith [norm_nonneg c])
    have hrp : 0 ≤ r ^ ρ := Real.rpow_nonneg hr0 _
    have hgoal : Real.log (maxMod (fun z => c - F z) r)
        ≤ (σ + ε / 2) * r ^ ρ + Real.log (1 + ‖c‖) := by
      have hR : 0 ≤ (σ + ε / 2) * r ^ ρ := mul_nonneg (by linarith) hrp
      rcases eq_or_lt_of_le (maxMod_nonneg (fun z => c - F z) r) with h0 | h0
      · rw [← h0, Real.log_zero]; linarith
      set M := max (maxMod F r) 1 with hM
      have hM1 : 1 ≤ M := le_max_right _ _
      have h5 : maxMod (fun z => c - F z) r ≤ M * (1 + ‖c‖) := by
        have h6 := h1 r hr0
        have h7 : maxMod F r ≤ M := le_max_left _ _
        have h8 := mul_le_mul_of_nonneg_right hM1 (norm_nonneg c)
        linarith
      have h9 := Real.log_le_log h0 h5
      rw [Real.log_mul (by linarith) (by linarith [norm_nonneg c])] at h9
      have h10 : Real.log M ≤ (σ + ε / 2) * r ^ ρ := by
        rcases le_total (maxMod F r) 1 with h11 | h11
        · rw [hM, max_eq_right h11, Real.log_one]; exact hR
        · rw [hM, max_eq_left h11]; exact hr
      linarith
    linarith
  · intro ε hε
    set δ := min ε σ / 2 with hδ
    have hδ0 : 0 < δ := half_pos (lt_min hε hσ)
    have hδε : 2 * δ ≤ ε := by
      have := min_le_left ε σ
      linarith
    have hδσ : 2 * δ ≤ σ := by
      have := min_le_right ε σ
      linarith
    have hbig : ∀ᶠ r : ℝ in atTop, 0 ≤ r ∧ Real.log (2 * ‖c‖ + 1) ≤ (σ - δ) * r ^ ρ ∧
        Real.log 2 ≤ δ * r ^ ρ := by
      filter_upwards [eventually_ge_atTop 0,
        (hrρ.const_mul_atTop (show 0 < σ - δ by linarith)).eventually_ge_atTop
          (Real.log (2 * ‖c‖ + 1)),
        (hrρ.const_mul_atTop hδ0).eventually_ge_atTop (Real.log 2)] with r h1 h2 h3
      exact ⟨h1, h2, h3⟩
    refine ((h.2 δ hδ0).and_eventually hbig).mono fun r hr => ?_
    obtain ⟨hr, hr0, hr1, hr2⟩ := hr
    have hrp : 0 ≤ r ^ ρ := Real.rpow_nonneg hr0 _
    have hM0 : 0 < maxMod F r := by
      rcases eq_or_lt_of_le (maxMod_nonneg F r) with h0 | h0
      · rw [← h0, Real.log_zero] at hr
        have h3 : 0 < δ * r ^ ρ := lt_of_lt_of_le (Real.log_pos one_lt_two) hr2
        have h4 : δ * r ^ ρ ≤ (σ - δ) * r ^ ρ := mul_le_mul_of_nonneg_right (by linarith) hrp
        linarith
      · exact h0
    have hM : 2 * ‖c‖ + 1 ≤ maxMod F r :=
      (Real.log_le_log_iff (by positivity) hM0).1 (hr1.trans hr)
    have h5 : maxMod F r / 2 ≤ maxMod (fun z => c - F z) r := by
      have := h2 r hr0
      linarith
    have h6 := Real.log_le_log (half_pos hM0) h5
    rw [Real.log_div hM0.ne' two_ne_zero] at h6
    have h7 : (σ - ε) * r ^ ρ ≤ (σ - 2 * δ) * r ^ ρ :=
      mul_le_mul_of_nonneg_right (by linarith) hrp
    linarith

/-- **Theorem 2, the increasing examples.** For `k ≥ 1` the example can be taken to increase from
`1` to `2` with `(-1) ^ (j - 1) f ^ (j) > 0` for `1 ≤ j ≤ k`, and with `2 - f` asymptotic to a
positive multiple of `x ^ (-α)`. For the same `f` the decreasing function `3 - f` has
`(-1) ^ j (3 - f) ^ (j) > 0` for `0 ≤ j ≤ k` and errors of the same order. -/
theorem theorem2_examples_increasing {ρ α τ : ℝ} (hρ : 1 / 2 ≤ ρ) (hα : 0 < α) (hτ : 0 < τ)
    (k : ℕ) (hk : k ≠ 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ x : ℝ, (f x).im = 0) ∧ HasOrderType f ρ τ ∧
      (∃ A : ℝ, ∀ z, ‖f z‖ ≤ Real.exp (A * (1 + ‖z‖ ^ ρ))) ∧
      (f 0).re = 1 ∧ (∀ x : ℝ, 0 ≤ x → 1 ≤ (f x).re ∧ (f x).re ≤ 2) ∧
      (∀ j, 1 ≤ j → j ≤ k → ∀ x : ℝ, 0 ≤ x →
        0 < (-1) ^ (j - 1) * iteratedDeriv j (fun t : ℝ => (f t).re) x) ∧
      (∀ j ≤ k, ∀ x : ℝ, 0 ≤ x →
        0 < (-1) ^ j * iteratedDeriv j (fun t : ℝ => 3 - (f t).re) x) ∧
      (∃ L : ℝ, 0 < L ∧ Tendsto (fun x : ℝ => x ^ α * (2 - (f x).re)) atTop (𝓝 L)) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        (ENNReal.ofReal (c * (n : ℝ) ^ (-(k + α / ρ))) ≤ R n (fun x => (f x).re) ∧
          R n (fun x => (f x).re) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(k + α / ρ)))) ∧
        (ENNReal.ofReal (c * (n : ℝ) ^ (-(k + α / ρ))) ≤ R n (fun x => ((f x).re)⁻¹) ∧
          R n (fun x => ((f x).re)⁻¹) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(k + α / ρ)))) ∧
        (ENNReal.ofReal (c * (n : ℝ) ^ (-(k + α / ρ))) ≤ R n (fun x => 3 - (f x).re) ∧
          R n (fun x => 3 - (f x).re) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(k + α / ρ)))) ∧
        (ENNReal.ofReal (c * (n : ℝ) ^ (-(k + α / ρ))) ≤ R n (fun x => (3 - (f x).re)⁻¹) ∧
          R n (fun x => (3 - (f x).re)⁻¹) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(k + α / ρ)))) := by
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨F, hF, hr, ho, ⟨A, hA⟩, h12, h0, hs, _, hlim, c, C, hc, hC, hR⟩ :=
    theorem2_examples hρ hα hτ k
  set f : ℂ → ℂ := fun z => 3 - F z with hf
  have hfre : ∀ x : ℝ, (f x).re = 3 - (F x).re := fun x => by simp [hf]
  have hf12 : ∀ x : ℝ, 0 ≤ x → 1 ≤ (f x).re ∧ (f x).re ≤ 2 := by
    intro x hx
    have := h12 x hx
    rw [hfre]
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hp : (0 : ℝ) < k + α / ρ := by
    have := div_pos hα hρ0
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  have hpt : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(k + α / ρ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).const_mul C
  have hRf : ∀ n : ℕ, R n (fun x => (f x).re) = R n (fun x => (F x).re) := by
    intro n
    simp only [hfre]
    exact R_const_sub n 3 fun x => (F x).re
  refine ⟨f, hF.const_sub 3, fun x => by simp [hf, hr x],
    ho.const_sub hF.continuous hρ0 hτ 3, ?_, by
      have h := h0 hk
      simp only [hf, sub_re, h]
      norm_num, hf12, fun j hj1 hjk x hx => ?_, fun j hjk x hx => ?_, ?_,
    c / 16, max C (8 * C), by positivity, lt_max_of_lt_left hC, ?_⟩
  · refine ⟨max A 0 + Real.log 4, fun z => ?_⟩
    set E := 1 + ‖z‖ ^ ρ with hE
    have hE1 : 1 ≤ E := by
      have := Real.rpow_nonneg (norm_nonneg z) ρ
      linarith
    have h1 : ‖F z‖ ≤ Real.exp (max A 0 * E) := (hA z).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
    have h2 : 1 ≤ Real.exp (max A 0 * E) :=
      Real.one_le_exp (mul_nonneg (le_max_right _ _) (by linarith))
    have h3 : (4 : ℝ) ≤ Real.exp (Real.log 4 * E) := by
      conv_lhs => rw [← Real.exp_log (show (0 : ℝ) < 4 by norm_num)]
      exact Real.exp_le_exp.2 (le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hE1)
    have h4 : ‖f z‖ ≤ 4 * Real.exp (max A 0 * E) := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_ofNat]
      linarith
    refine h4.trans ((mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [← Real.exp_add]; congr 1; ring
  · have e : (fun t : ℝ => (f t).re) = fun t : ℝ => 2 - ((F t).re - 1) := by
      funext t; rw [hfre]; ring
    have h := hs j hjk x hx
    rw [e, iteratedDeriv_const_sub hj1, iteratedDeriv_neg]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    rwa [pow_succ, mul_neg_one, neg_mul, ← mul_neg] at h
  · have e : (fun t : ℝ => 3 - (f t).re) = fun t : ℝ => 1 + ((F t).re - 1) := by
      funext t; rw [hfre]; ring
    rw [e]
    cases j with
    | zero =>
      have h := hs 0 hjk x hx
      simp only [iteratedDeriv_zero, pow_zero, one_mul] at h ⊢
      linarith
    | succ j =>
      rw [iteratedDeriv_const_add j.succ_pos]
      exact hs _ hjk x hx
  · obtain ⟨L, hL, h⟩ := hlim hk
    refine ⟨L, hL, h.congr fun x => ?_⟩
    rw [hfre]; ring
  · filter_upwards [hR, hpt.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      eventually_gt_atTop 0] with n hn hsmall hn0
    obtain ⟨⟨hl, hu⟩, hl', hu'⟩ := hn
    have hsub : ∀ x : ℝ, 3 - (f x).re = (F x).re := fun x => by rw [hfre]; ring
    have hRs : R n (fun x => 3 - (f x).re) = R n (fun x => (f x).re) := R_const_sub n 3 _
    have hnp : 0 < (n : ℝ) ^ (-(k + α / ρ)) := Real.rpow_pos_of_pos (by exact_mod_cast hn0) _
    have hlow : ENNReal.ofReal (c / 16 * (n : ℝ) ^ (-(k + α / ρ)))
        ≤ ENNReal.ofReal (c * (n : ℝ) ^ (-(k + α / ρ))) :=
      ENNReal.ofReal_le_ofReal (by nlinarith [mul_pos hc hnp])
    have hupp : ENNReal.ofReal (C * (n : ℝ) ^ (-(k + α / ρ)))
        ≤ ENNReal.ofReal (max C (8 * C) * (n : ℝ) ^ (-(k + α / ρ))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hnp.le)
    rw [hRs]
    simp only [hsub]
    rw [← hRf] at hl hu
    set w := (n : ℝ) ^ (-(k + α / ρ)) with hw
    have hinv : R n (fun x => ((f x).re)⁻¹)
        ≤ ENNReal.ofReal (8 * C * (n : ℝ) ^ (-(k + α / ρ))) := by
      by_contra hcon
      have hlt : R n (fun x => (f x).re)
          < ENNReal.ofReal (2 * C * (n : ℝ) ^ (-(k + α / ρ))) := by
        refine lt_of_le_of_lt hu ((ENNReal.ofReal_lt_ofReal_iff ?_).2 ?_) <;> nlinarith
      have h1 := R_inv_le (h := fun x => (f x).re) (m := 1) one_pos (fun x hx => by
        have := (hf12 x hx).1
        rwa [abs_of_pos (by linarith)]) hlt (by linarith)
      refine hcon (h1.trans (ENNReal.ofReal_le_ofReal ?_))
      have := mul_pos hC hnp
      have e : (2 : ℝ) / 1 ^ 2 * (2 * C * w) = 4 * (C * w) := by ring
      rw [e]
      linarith
    refine ⟨⟨hlow.trans hl, hu.trans hupp⟩, ⟨?_, hinv.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hnp.le))⟩,
      ⟨hlow.trans hl, hu.trans hupp⟩, hlow.trans hl', hu'.trans hupp⟩
    by_contra hcon
    have h1 := R_inv_le (n := n) (h := fun x => ((f x).re)⁻¹) (m := 1 / 2)
      (e := c / 16 * w) (by norm_num) (fun x hx => by
        have h12' := hf12 x hx
        rw [abs_of_pos (inv_pos.2 (by linarith [h12'.1])), one_div]
        exact inv_anti₀ (by linarith [h12'.1]) h12'.2) (not_le.1 hcon)
      (by
        have h2 : c ≤ C := by
          have h3 := hl.trans hu
          rw [ENNReal.ofReal_le_ofReal_iff (mul_pos hC hnp).le] at h3
          exact le_of_mul_le_mul_right h3 hnp
        have := mul_le_mul_of_nonneg_right h2 hnp.le
        linarith)
    simp only [inv_inv] at h1
    have h2 := hl.trans h1
    have hcw := mul_pos hc hnp
    have e : (2 : ℝ) / (1 / 2) ^ 2 * (c / 16 * w) = c * w / 2 := by ring
    rw [e, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h2
    linarith

/-- In the increasing class of order `1/2`, a gap `2 - f = O (x ^ (-α))` gives
`R n (1 / f) = O (n ^ (-(1 + 2 α)))`. -/
theorem increasing_upper {f : ℂ → ℂ} (hf : Differentiable ℂ f) {α : ℝ} (hα : 0 < α)
    (hgrowth : ∃ A : ℝ, ∀ z, ‖f z‖ ≤ Real.exp (A * (1 + ‖z‖ ^ (1 / 2 : ℝ))))
    (h0 : (f 0).re = 1) (hmono : MonotoneOn (fun x : ℝ => (f x).re) (Ici 0))
    (hgap : (fun x : ℝ => 2 - (f x).re) =O[atTop] fun x : ℝ => x ^ (-α)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      R n (fun x => ((f x).re)⁻¹) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(1 + 2 * α))) := by
  have h := (theorem2_upper (f := f) hf (ρ := 1 / 2) (α := α) (L := 2) (by norm_num) hα 1
    hgrowth (hgap.neg_left.congr_left fun x => by ring) fun _ => Or.inl ?_).2
  · have e : -(((1 : ℕ) : ℝ) + α / (1 / 2)) = -(1 + 2 * α) := by
      rw [Nat.cast_one]; ring
    rw [e] at h
    refine h ⟨1, one_pos, fun x hx => ?_⟩
    have h1 := hmono self_mem_Ici hx hx
    simp only [ofReal_zero, h0] at h1
    rwa [abs_of_pos (by linarith)]
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [iteratedDeriv_one, ← derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
    exact hmono.derivWithin_nonneg

/-- The exponent `1 + 2 α` is attained by a member of the class. -/
theorem increasing_sharp {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ x : ℝ, (f x).im = 0) ∧ HasOrderType f (1 / 2) τ ∧
      (f 0).re = 1 ∧ (∀ x : ℝ, 0 ≤ x → 0 < deriv (fun t : ℝ => (f t).re) x) ∧
      (∃ L : ℝ, 0 < L ∧ Tendsto (fun x : ℝ => x ^ α * (2 - (f x).re)) atTop (𝓝 L)) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * (n : ℝ) ^ (-(1 + 2 * α))) ≤ R n (fun x => ((f x).re)⁻¹) ∧
          R n (fun x => ((f x).re)⁻¹) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(1 + 2 * α))) := by
  obtain ⟨f, hf, hr, ho, _, h0, _, hs, _, hlim, c, C, hc, hC, hR⟩ :=
    theorem2_examples_increasing (ρ := 1 / 2) le_rfl hα hτ 1 one_ne_zero
  have e : -(((1 : ℕ) : ℝ) + α / (1 / 2)) = -(1 + 2 * α) := by
    rw [Nat.cast_one]; ring
  rw [e] at hR
  refine ⟨f, hf, hr, ho, h0, fun x hx => ?_, hlim, c, C, hc, hC, hR.mono fun n hn => hn.2.1⟩
  have h := hs 1 le_rfl le_rfl x hx
  rwa [Nat.sub_self, pow_zero, one_mul, iteratedDeriv_one] at h

/-- Without monotonicity: for `f x = 2 + sin x / x` (with `f 0 = 3`) the error of `1 / f` is at
least a constant times `1 / n`. -/
theorem not_monotone_example :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ x : ℝ, x ≠ 0 → f x = ((2 + Real.sin x / x : ℝ) : ℂ)) ∧
      f 0 = 3 ∧ Tendsto (fun x : ℝ => (f x).re) atTop (𝓝 2) ∧
      (∀ x : ℝ, 0 ≤ x → 1 ≤ (f x).re ∧ (f x).re ≤ 3) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c / n) ≤ R n (fun x => ((f x).re)⁻¹) := by
  set f : ℂ → ℂ := fun z => 2 + S z with hf
  have hfre : ∀ x : ℝ, (f x).re = 2 + sincR x := fun x => by simp [hf, sincR]
  have hsinc : ∀ x : ℝ, x ≠ 0 → sincR x = Real.sin x / x := by
    intro x hx
    rw [sincR, S_of_ne (ofReal_ne_zero.2 hx), ← ofReal_sin, ← ofReal_div, ofReal_re]
  have hsb : ∀ x : ℝ, |sincR x| ≤ 1 := by
    intro x
    have h := norm_S_le_exp (x : ℂ)
    rwa [ofReal_im, abs_zero, Real.exp_zero, S_ofReal, Complex.norm_real] at h
  have h13 : ∀ x : ℝ, 1 ≤ (f x).re ∧ (f x).re ≤ 3 := by
    intro x
    have := abs_le.1 (hsb x)
    rw [hfre]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  refine ⟨f, differentiable_S.const_add 2, fun x hx => ?_, by norm_num [hf, S_zero], ?_,
    fun x _ => h13 x, 1 / (24 * π), by positivity, ?_⟩
  · simp only [hf, S_ofReal, hsinc x hx]
    push_cast; ring
  · have h : Tendsto sincR atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x : ℝ => x⁻¹) ?_ tendsto_inv_atTop_zero
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [hsinc x hx.ne', Real.norm_eq_abs, abs_div, abs_of_pos hx, ← one_div]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hx.le
    simp only [hfre]
    simpa using h.const_add 2
  filter_upwards [eventually_ge_atTop 1] with n hn
  by_contra hcon
  obtain ⟨u, hu, happ⟩ := exists_real_of_R_lt (not_le.1 hcon)
  have hπ := Real.pi_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set y : ℕ → ℝ := fun j => π / 2 + j * π with hy
  have hymono : StrictMono y := by
    intro i j hij
    have h : (i : ℝ) * π < j * π := mul_lt_mul_of_pos_right (by exact_mod_cast hij) hπ
    simp only [hy]
    linarith
  have halt : ∀ j ∈ Finset.Icc 0 (2 * n + 1), 0 < (-1 : ℝ) ^ j * (2⁻¹ - u (y j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hy0 : 0 < y j := by
      simp only [hy]; positivity
    have hsin : Real.sin (y j) = (-1) ^ j := by
      simp only [hy]
      rw [Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
    have hyu : y j ≤ 2 * π * (n + 1) := by
      have h1 : (j : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hj.2
      have h2 := mul_le_mul_of_nonneg_right h1 hπ.le
      simp only [hy]
      linarith
    have h1 := happ (y j) hy0.le
    set v := (f (y j)).re with hv
    have hv13 := h13 (y j)
    rw [← hv] at hv13
    have hv0 : 0 < v := by linarith [hv13.1]
    -- the size of the oscillation of `1 / f` about `1 / 2`
    have hdev : (-1 : ℝ) ^ j * (2⁻¹ - v⁻¹) = (2 * v * y j)⁻¹ := by
      have h2 : v = 2 + (-1) ^ j / y j := by
        rw [hv, hfre, hsinc _ hy0.ne', hsin]
      have h3 : (-1 : ℝ) ^ j * (v - 2) = (y j)⁻¹ := by
        have h4 : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
        rw [h2, add_sub_cancel_left, ← mul_div_assoc, h4, one_div]
      rw [mul_inv, mul_inv, ← h3]
      field_simp
    have h5 : 1 / (24 * π) / n ≤ (2 * v * y j)⁻¹ := by
      rw [div_div, one_div]
      refine inv_anti₀ (by positivity) ?_
      have h6 : 2 * v * y j ≤ 2 * 3 * (2 * π * (n + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv13.2 two_pos.le) hyu hy0.le (by norm_num)
      have h7 := mul_le_mul_of_nonneg_left hn1 (show (0 : ℝ) ≤ 12 * π by positivity)
      nlinarith
    have h8 := abs_lt.1 (h1.trans_le h5)
    rcases neg_one_pow_eq_or ℝ j with hj1 | hj1
    · rw [hj1, one_mul] at hdev ⊢
      linarith [h8.2]
    · rw [hj1] at hdev ⊢
      linarith [h8.1]
  have hrat : IsRat (Ici 0) (2 * n) (fun x => 2⁻¹ - u x) := by
    have h := (IsRat.const (S := Ici 0) (n := 0) 2⁻¹).add hu.neg
    rw [zero_add] at h
    exact h.congr fun x _ => sub_eq_add_neg _ _
  have := le_of_alternating (w := fun j => 2⁻¹ - u (y j)) (y := y)
    (r := fun x => 2⁻¹ - u x) (J0 := 0) (J1 := 2 * n + 1) hrat (fun _ => rfl) (fun j _ => by
      simp only [hy]; positivity) hymono halt
  omega

/-- **Problem 9 as printed is false.** It is not true that every entire function, real on the real
line and with a finite limit `L` at infinity (even a positive one, and with no zero on the ray)
admits a sequence of rational functions `P n / Q n` of degree at most `n`, zero-free denominators on
the ray, such that for every `ε > 0` the error of `1 / F` is at most `exp (-n / (log n) ^ (1 + ε))`
for infinitely many `n`. -/
theorem not_erdos_reddy_problem_nine :
    ¬ ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ x : ℝ, (F x).im = 0) →
      (∀ x : ℝ, 0 ≤ x → 0 < (F x).re) →
      (∃ L : ℝ, 0 < L ∧ Tendsto (fun x : ℝ => (F x).re) atTop (𝓝 L)) →
      ∃ P Q : ℕ → Polynomial ℂ, (∀ n, Admissible n (P n) (Q n)) ∧ ∀ ε : ℝ, 0 < ε →
        ∃ᶠ n : ℕ in atTop, rayError (fun x => ((F x).re)⁻¹) (P n) (Q n) ≤
          ENNReal.ofReal (Real.exp (-n / Real.log n ^ (1 + ε))) := by
  intro H
  obtain ⟨F, hF, hr, _, h0, hd, hl, hR⟩ := erdos_reddy_problem_nine 1 one_pos
  have hc : Continuous fun x : ℝ => (F x).re :=
    continuous_re.comp (hF.continuous.comp continuous_ofReal)
  have hmono : StrictMonoOn (fun x : ℝ => (F x).re) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    exact hd x (le_of_lt hx)
  have hpos : ∀ x : ℝ, 0 ≤ x → 0 < (F x).re := by
    intro x hx
    have h := hmono.monotoneOn self_mem_Ici hx hx
    simp only [ofReal_zero, h0] at h
    linarith
  obtain ⟨P, Q, hPQ, h⟩ := H F hF hr hpos ⟨2, two_pos, hl⟩
  obtain ⟨n, hn, hn'⟩ := ((h 1 one_pos).and_eventually (hR 1 one_pos)).exists
  exact absurd (hn'.trans_le (R_le_rayError (hPQ n))) (not_lt.2 hn)

end ErdosReddyRational
