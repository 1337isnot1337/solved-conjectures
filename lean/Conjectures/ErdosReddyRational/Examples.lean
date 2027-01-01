import Conjectures.ErdosReddyRational.Cutoff
import Conjectures.ErdosReddyRational.Differences
import Conjectures.ErdosReddyRational.Growth
import Conjectures.ErdosReddyRational.Tail
import Conjectures.ErdosReddyRational.TheoremTwo
import Mathlib.Analysis.Complex.Liouville

/-!
# The examples of Theorem 2 (Sections 6 and 7)

`theorem2_examples`: for every `ρ ≥ 1/2`, `α > 0`, `k` and `τ > 0` there is a real entire function
of order `ρ` and type `τ` whose rational approximation errors, and those of its reciprocal, are of
exact order `n ^ (-(k + α / ρ))`.
-/

open Complex Set MeasureTheory Filter Metric Asymptotics
open scoped Real Topology ContDiff

namespace ErdosReddyRational

/-- The data carried along the repeated integration (22). -/
structure Positive (ρ β a L : ℝ) (H : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ H
  real : ∀ x : ℝ, (H x).im = 0
  bound : ExpBound ρ H
  pos : ∀ x : ℝ, 0 ≤ x → 0 < (H x).re
  lim : Tendsto (fun x : ℝ => x ^ β * (H x).re - a * Real.cos (x ^ ρ)) atTop (𝓝 L)

/-- One integration from infinity. -/
lemma Positive.exists_tail {ρ β a L : ℝ} {G : ℂ → ℂ} (h : Positive ρ β a L G) (hρ : 0 < ρ)
    (hβ : 1 < β) :
    ∃ H : ℂ → ℂ, Positive ρ (β - 1) 0 (L / (β - 1)) H ∧ deriv H = fun z => -G z := by
  obtain ⟨P, hP⟩ := h.diff.isExactOn_univ
  replace hP : ∀ z, HasDerivAt P (G z) z := fun z => hP z (mem_univ z)
  set g : ℝ → ℝ := fun x => (G x).re with hg
  have hgc : Continuous g :=
    continuous_re.comp (h.diff.continuous.comp continuous_ofReal)
  obtain ⟨hgi, hgl⟩ := tendsto_tail hβ hρ hgc.continuousOn h.lim
  set I0 := ∫ t in Ioi (0 : ℝ), g t with hI0
  set H : ℂ → ℂ := fun z => (I0 : ℂ) - (P z - P 0) with hH
  have hHd : ∀ z, HasDerivAt H (-G z) z := fun z => ((hP z).sub_const (P 0)).const_sub _
  have hGr : ∀ t : ℝ, G t = (g t : ℂ) := fun t =>
    Complex.ext (by simp [hg]) (by rw [ofReal_im]; exact h.real t)
  have hHr : ∀ x : ℝ, H x = ((I0 - ∫ t in (0 : ℝ)..x, g t : ℝ) : ℂ) := by
    intro x
    have h1 : ∫ t in (0 : ℝ)..x, G t = P x - P 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => P t) (f' := fun t : ℝ => G t) (fun t _ => (hP t).comp_ofReal)
        ((h.diff.continuous.comp continuous_ofReal).intervalIntegrable _ _), ofReal_zero]
    have h2 : ∫ t in (0 : ℝ)..x, G t = ((∫ t in (0 : ℝ)..x, g t : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun t _ => hGr t
    simp only [hH]
    rw [← h1, h2, ofReal_sub]
  have hHx : ∀ x : ℝ, 0 ≤ x → (H x).re = ∫ t in Ioi x, g t := by
    intro x hx
    rw [hHr, ofReal_re, hI0, ← intervalIntegral.integral_interval_add_Ioi hgi
      (hgi.mono_set (Ioi_subset_Ioi hx)), add_sub_cancel_left]
  refine ⟨H, ⟨fun z => (hHd z).differentiableAt, fun x => by rw [hHr, ofReal_im], ?_, ?_, ?_⟩,
    funext fun z => (hHd z).deriv⟩
  · refine h.bound.of_le_add (K := |I0|) hρ (abs_nonneg _) fun z M hM => ?_
    have h1 : ‖P z - P 0‖ ≤ M * ‖z - 0‖ :=
      (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w _ => (hP w).hasDerivWithinAt)
        (fun w hw => hM w (mem_closedBall_zero_iff.1 hw))
        (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl)
    rw [sub_zero, mul_comm] at h1
    simp only [hH]
    refine (norm_sub_le _ _).trans (add_le_add ?_ h1)
    rw [Complex.norm_real, Real.norm_eq_abs]
  · intro x hx
    rw [hHx x hx]
    have hpos : ∀ t ∈ Ioi x, 0 < g t := fun t ht => h.pos t (hx.trans ht.le)
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hpos t ht).le)
      (hgi.mono_set (Ioi_subset_Ioi hx))]
    have e : Function.support g ∩ Ioi x = Ioi x :=
      inter_eq_right.2 fun t ht => (hpos t ht).ne'
    rw [e, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · refine hgl.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [hHx x hx, zero_mul, sub_zero]

/-- `k` integrations from infinity. -/
lemma Positive.exists_iterate {ρ b a L : ℝ} {G : ℂ → ℂ} (h : Positive ρ b a L G) (hρ : 0 < ρ)
    (hL : 0 < L) (k : ℕ) (hk : 1 ≤ k) (hkb : (k : ℝ) < b) :
    ∃ H : ℂ → ℂ, ∃ L' : ℝ, 0 < L' ∧ Positive ρ (b - k) 0 L' H ∧
      iteratedDeriv k H = (fun z => (-1) ^ k * G z) ∧
      ∀ j ≤ k, ∀ x : ℝ, 0 ≤ x → 0 < ((-1) ^ j * iteratedDeriv j H x).re := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.cast_one] at hkb
    obtain ⟨H, hH, hd⟩ := h.exists_tail hρ hkb
    refine ⟨H, L / (b - 1), div_pos hL (by linarith), by rwa [Nat.cast_one], ?_, ?_⟩
    · rw [iteratedDeriv_one, hd]
      simp
    · intro j hj x hx
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
      · simpa using hH.pos x hx
      · rw [iteratedDeriv_one, hd]
        simpa using h.pos x hx
  | succ k hk ih =>
    push_cast at hkb
    obtain ⟨H, L', hL', hH, hd, hs⟩ := ih (by linarith)
    obtain ⟨H', hH', hd'⟩ := hH.exists_tail hρ (by linarith)
    have hstep : ∀ j, iteratedDeriv (j + 1) H' = fun z => -iteratedDeriv j H z := by
      intro j
      rw [iteratedDeriv_succ', hd']
      funext z
      exact iteratedDeriv_fun_neg j H z
    refine ⟨H', L' / (b - k - 1), div_pos hL' (by linarith), ?_, ?_, ?_⟩
    · rwa [Nat.cast_add_one, ← sub_sub]
    · rw [hstep, hd]
      funext z
      rw [pow_succ]; ring
    · intro j hj x hx
      cases j with
      | zero => simpa using hH'.pos x hx
      | succ j =>
        have h1 := hs j (by omega) x hx
        rw [hstep]
        rwa [pow_succ, mul_neg_one, neg_mul_neg]

/-- **Theorem 2, the examples.** For all `ρ ≥ 1/2`, `α > 0`, `k` and `τ > 0` there is a single real
entire function `F` of order `ρ` and type `τ`, with `1 ≤ F ≤ 2` on the ray and `F - 1` of exact
order `x ^ (-α)`, whose derivatives of order at most `k` have strict signs and for which the errors
of `F` and `1 / F` are both of exact order `n ^ (-(k + α / ρ))`. -/
theorem theorem2_examples {ρ α τ : ℝ} (hρ : 1 / 2 ≤ ρ) (hα : 0 < α) (hτ : 0 < τ) (k : ℕ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, (F x).im = 0) ∧ HasOrderType F ρ τ ∧
      (∃ A : ℝ, ∀ z, ‖F z‖ ≤ Real.exp (A * (1 + ‖z‖ ^ ρ))) ∧
      (∀ x : ℝ, 0 ≤ x → 1 ≤ (F x).re ∧ (F x).re ≤ 2) ∧ (k ≠ 0 → (F 0).re = 2) ∧
      (∀ j ≤ k, ∀ x : ℝ, 0 ≤ x →
        0 < (-1) ^ j * iteratedDeriv j (fun t : ℝ => (F t).re - 1) x) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop,
        c * x ^ (-α) ≤ (F x).re - 1 ∧ (F x).re - 1 ≤ C * x ^ (-α)) ∧
      (k ≠ 0 → ∃ L : ℝ, 0 < L ∧ Tendsto (fun x : ℝ => x ^ α * ((F x).re - 1)) atTop (𝓝 L)) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        (ENNReal.ofReal (c * (n : ℝ) ^ (-(k + α / ρ))) ≤ R n (fun x => (F x).re) ∧
          R n (fun x => (F x).re) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(k + α / ρ)))) ∧
        (ENNReal.ofReal (c * (n : ℝ) ^ (-(k + α / ρ))) ≤ R n (fun x => ((F x).re)⁻¹) ∧
          R n (fun x => ((F x).re)⁻¹) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(k + α / ρ)))) := by
  have hρ0 : 0 < ρ := by linarith
  set b := α + k with hb
  have hb0 : 0 < b := by positivity
  have hkb : (k : ℝ) < b := by rw [hb]; linarith
  obtain ⟨A, B0, hAd, hAr, hA0, hAb, hAp, hB0, hAl⟩ :=
    exists_positive_factor hb0 (⌊b⌋₊ + 1) (by exact_mod_cast Nat.lt_floor_add_one b)
  obtain ⟨D, hDd, hD0, hDr, ⟨CD, hDb⟩, hDl⟩ := exists_oscillator hρ
  -- the oscillating factor is bounded on the ray
  have hDre : Continuous fun x : ℝ => (D x).re :=
    continuous_re.comp (hDd.continuous.comp continuous_ofReal)
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 ≤ x → |(D x).re| ≤ M := by
    obtain ⟨X, hX⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hDl 1 one_pos)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := X)).exists_bound_of_continuousOn
      hDre.continuousOn
    refine ⟨max B 2, le_trans zero_le_two (le_max_right _ _), fun x hx => ?_⟩
    rcases le_total x X with h | h
    · exact (hB x ⟨hx, h⟩).trans (le_max_left _ _)
    · have h1 := hX x h
      rw [dist_zero_right, Real.norm_eq_abs] at h1
      have h2 := abs_sub_abs_le_abs_sub (D x).re (Real.cos (x ^ ρ))
      have h3 := Real.abs_cos_le_one (x ^ ρ)
      exact le_trans (by linarith) (le_max_right _ _)
  set lam := (2 * (M + 1))⁻¹ with hlam
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlam2 : lam ≤ 1 / 2 := by
    rw [hlam, one_div]
    exact inv_anti₀ two_pos (by linarith)
  have hlamD : ∀ x : ℝ, 0 ≤ x → |lam * (D x).re| ≤ 1 / 2 := by
    intro x hx
    rw [abs_mul, abs_of_pos hlam0]
    refine (mul_le_mul_of_nonneg_left (hM x hx) hlam0.le).trans ?_
    rw [hlam, inv_mul_le_iff₀ (by positivity)]
    linarith
  set q : ℂ → ℂ := fun z => A z * (1 + (lam : ℂ) * D z) with hq
  have hqre : ∀ x : ℝ, (q x).re = (A x).re * (1 + lam * (D x).re) := by
    intro x
    simp [hq, mul_re, hAr x, hDr x]
  have hsqrt : ∀ z : ℂ, √‖z‖ ≤ 1 + ‖z‖ ^ ρ := by
    intro z
    rw [Real.sqrt_eq_rpow]
    have h0 := Real.rpow_nonneg (norm_nonneg z) ρ
    rcases le_total ‖z‖ 1 with h | h
    · have := Real.rpow_le_one (norm_nonneg z) h (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h hρ
      linarith
  have hAbound : ∀ z : ℂ, ‖A z‖ ≤ Real.exp (2 * (⌊b⌋₊ + 1 : ℕ) * √‖z‖) / b := hAb
  set m := ⌊b⌋₊ + 1 with hm
  have hqP : Positive ρ b (B0 * lam) B0 q := by
    refine ⟨hAd.mul ((hDd.const_mul _).const_add _), fun x => ?_, ?_, fun x hx => ?_, ?_⟩
    · simp [hq, mul_im, hAr x, hDr x]
    · refine ⟨max (Real.log (b⁻¹ * (1 + lam))) 0 + (2 * m + max CD 0), fun z => ?_⟩
      set E := 1 + ‖z‖ ^ ρ with hE
      have hE1 : 1 ≤ E := by
        have := Real.rpow_nonneg (norm_nonneg z) ρ
        linarith
      have h1 : ‖A z‖ ≤ b⁻¹ * Real.exp (2 * m * E) := by
        refine (hAbound z).trans ?_
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (hsqrt z) (by positivity))) (inv_nonneg.2 hb0.le)
      have h2 : ‖1 + (lam : ℂ) * D z‖ ≤ (1 + lam) * Real.exp (max CD 0 * E) := by
        have h3 : 1 ≤ Real.exp (max CD 0 * E) :=
          Real.one_le_exp (mul_nonneg (le_max_right _ _) (by linarith))
        have h4 : ‖D z‖ ≤ Real.exp (max CD 0 * E) := (hDb z).trans
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le, add_mul, one_mul]
        exact add_le_add h3 (mul_le_mul_of_nonneg_left h4 hlam0.le)
      set K := b⁻¹ * (1 + lam) with hK
      have hK0 : 0 < K := mul_pos (inv_pos.2 hb0) (by linarith)
      have h5 : ‖q z‖ ≤ K * Real.exp ((2 * m + max CD 0) * E) := by
        rw [norm_mul]
        refine (mul_le_mul h1 h2 (norm_nonneg _)
          (mul_nonneg (inv_nonneg.2 hb0.le) (Real.exp_pos _).le)).trans (le_of_eq ?_)
        rw [add_mul (2 * (m : ℝ)), Real.exp_add, hK]
        ring
      refine h5.trans ?_
      have h6 : K ≤ Real.exp (max (Real.log K) 0 * E) := by
        conv_lhs => rw [← Real.exp_log hK0]
        refine Real.exp_le_exp.2 ((le_max_left _ 0).trans ?_)
        exact le_mul_of_one_le_right (le_max_right _ _) hE1
      refine (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans ?_
      exact le_of_eq (by rw [← Real.exp_add, ← add_mul])
    · rw [hqre]
      have := abs_le.1 (hlamD x hx)
      exact mul_pos (hAp x hx).1 (by linarith [this.1])
    · have h1 : Tendsto (fun x : ℝ => (x ^ b * (A x).re - B0) * (1 + lam * (D x).re)
          + B0 * (1 + lam * ((D x).re - Real.cos (x ^ ρ)))) atTop (𝓝 B0) := by
        have h2 : Tendsto (fun x : ℝ => (x ^ b * (A x).re - B0) * (1 + lam * (D x).re))
            atTop (𝓝 0) := by
          have h3 : Tendsto (fun x : ℝ => x ^ b * (A x).re - B0) atTop (𝓝 0) := by
            simpa using hAl.sub_const B0
          refine squeeze_zero_norm' (a := fun x : ℝ => |x ^ b * (A x).re - B0| * 2) ?_ ?_
          · filter_upwards [eventually_ge_atTop 0] with x hx
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have := abs_le.1 (hlamD x hx)
            exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
          · simpa using h3.abs.mul_const 2
        have h4 := ((hDl.const_mul lam).const_add 1).const_mul B0
        simpa using h2.add h4
      refine h1.congr fun x => ?_
      rw [hqre]; ring
  -- the `k`-fold tail
  obtain ⟨H, hHd, hHr, hHb, hHk, hHs, U, hU, hHU, hH2, hHl⟩ :
      ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ x : ℝ, (H x).im = 0) ∧ ExpBound ρ H ∧
        iteratedDeriv k H = (fun z => (-1) ^ k * q z) ∧
        (∀ j ≤ k, ∀ x : ℝ, 0 ≤ x → 0 < ((-1) ^ j * iteratedDeriv j H x).re) ∧
        ∃ U : ℝ, 0 < U ∧ (∀ x : ℝ, 0 ≤ x → (H x).re ≤ U) ∧ (k ≠ 0 → (H 0).re = U) ∧
        ((∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop,
            c * x ^ (-α) ≤ (H x).re ∧ (H x).re ≤ C * x ^ (-α)) ∧
          (k ≠ 0 → ∃ L : ℝ, 0 < L ∧ Tendsto (fun x : ℝ => x ^ α * (H x).re) atTop (𝓝 L))) := by
    have hrp : ∀ x : ℝ, 0 < x → x ^ (-α) * x ^ α = 1 := fun x hx => by
      rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
    have htwo : ∀ (f : ℝ → ℝ) (l u : ℝ), 0 < l → l < u →
        (∀ᶠ x in atTop, l ≤ x ^ α * f x ∧ x ^ α * f x ≤ u) →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop,
          c * x ^ (-α) ≤ f x ∧ f x ≤ C * x ^ (-α) := by
      intro f l u hl hlu h
      refine ⟨l, u, hl, hl.trans hlu, ?_⟩
      filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
      have h0 : 0 ≤ x ^ (-α) := Real.rpow_nonneg hx0.le _
      have e : x ^ (-α) * (x ^ α * f x) = f x := by rw [← mul_assoc, hrp x hx0, one_mul]
      have h1 := mul_le_mul_of_nonneg_left hx.1 h0
      have h2 := mul_le_mul_of_nonneg_left hx.2 h0
      rw [e, mul_comm] at h1 h2
      exact ⟨h1, h2⟩
    rcases eq_or_ne k 0 with hk0 | hk0
    · have hbα : b = α := by rw [hb, hk0, Nat.cast_zero, add_zero]
      refine ⟨q, hqP.diff, hqP.real, hqP.bound, by rw [hk0]; simp, fun j hj x hx => ?_,
        b⁻¹ * (3 / 2), mul_pos (inv_pos.2 hb0) (by norm_num), fun x hx => ?_,
        fun h => absurd hk0 h, ?_, fun h => absurd hk0 h⟩
      · obtain rfl : j = 0 := by omega
        simpa using hqP.pos x hx
      · rw [hqre]
        have h1 := abs_le.1 (hlamD x hx)
        exact mul_le_mul (hAp x hx).2 (by linarith [h1.2]) (by linarith [h1.1])
          (inv_nonneg.2 hb0.le)
      · refine htwo _ (B0 / 4) (2 * B0) (by positivity) (by linarith) ?_
        have h := Metric.tendsto_nhds.1 hqP.lim (B0 / 4) (by positivity)
        filter_upwards [h] with x hx
        rw [Real.dist_eq, hbα] at hx
        have h1 := abs_le.1 hx.le
        have h2 : |B0 * lam * Real.cos (x ^ ρ)| ≤ B0 / 2 := by
          rw [abs_mul, abs_of_pos (mul_pos hB0 hlam0)]
          refine (mul_le_of_le_one_right (mul_pos hB0 hlam0).le (Real.abs_cos_le_one _)).trans ?_
          have := mul_le_mul_of_nonneg_left hlam2 hB0.le
          linarith
        have h3 := abs_le.1 h2
        exact ⟨by linarith [h1.1, h3.1], by linarith [h1.2, h3.2]⟩
    · obtain ⟨H, L', hL', hHP, hHk, hHs⟩ :=
        hqP.exists_iterate hρ0 hB0 k (Nat.one_le_iff_ne_zero.2 hk0) hkb
      have hbk : b - k = α := by rw [hb]; ring
      have hlim : Tendsto (fun x : ℝ => x ^ α * (H x).re) atTop (𝓝 L') := by
        have h := hHP.lim
        simpa only [zero_mul, sub_zero, hbk] using h
      have hanti : AntitoneOn (fun x : ℝ => (H x).re) (Ici 0) := by
        have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (H t).re) (deriv H x).re x :=
          fun x => (hHP.diff x).hasDerivAt.real_of_complex
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
          (fun x _ => (hd x).continuousAt.continuousWithinAt)
          (fun x _ => (hd x).hasDerivWithinAt) fun x hx => ?_
        rw [interior_Ici] at hx
        have h1 := hHs 1 (Nat.one_le_iff_ne_zero.2 hk0) x (le_of_lt hx)
        rw [pow_one, neg_one_mul, neg_re, iteratedDeriv_one] at h1
        linarith
      refine ⟨H, hHP.diff, hHP.real, hHP.bound, hHk, hHs, (H 0).re, ?_, fun x hx => ?_,
        fun _ => rfl, ?_, fun _ => ⟨L', hL', hlim⟩⟩
      · exact_mod_cast hHP.pos 0 le_rfl
      · have := hanti self_mem_Ici hx hx
        simpa using this
      · refine htwo _ (L' / 2) (2 * L') (by positivity) (by linarith) ?_
        filter_upwards [hlim.eventually (Ioo_mem_nhds (half_lt_self hL')
          (show L' < 2 * L' by linarith))] with x hx using ⟨hx.1.le, hx.2.le⟩
  -- the example before dilation
  set κ := U⁻¹ with hκ
  have hκ0 : 0 < κ := inv_pos.2 hU
  set F : ℂ → ℂ := fun z => 1 + (κ : ℂ) * H z with hF
  have hFd : Differentiable ℂ F := (hHd.const_mul _).const_add _
  have hFre : ∀ x : ℝ, (F x).re = 1 + κ * (H x).re := fun x => by simp [hF]
  have hFim : ∀ x : ℝ, (F x).im = 0 := fun x => by simp [hF, hHr x]
  have hHpos : ∀ x : ℝ, 0 ≤ x → 0 < (H x).re := fun x hx => by
    simpa using hHs 0 (Nat.zero_le _) x hx
  have hF12 : ∀ x : ℝ, 0 ≤ x → 1 ≤ (F x).re ∧ (F x).re ≤ 2 := by
    intro x hx
    rw [hFre]
    have h1 := mul_nonneg hκ0.le (hHpos x hx).le
    have h2 : κ * (H x).re ≤ 1 := by
      rw [hκ, inv_mul_le_iff₀ hU, mul_one]
      exact hHU x hx
    exact ⟨by linarith, by linarith⟩
  have hFbound : ExpBound ρ F := by
    obtain ⟨C, hC⟩ := hHb
    refine ⟨max C 0 + Real.log (1 + κ) , fun z => ?_⟩
    set E := 1 + ‖z‖ ^ ρ with hE
    have hE1 : 1 ≤ E := by
      have := Real.rpow_nonneg (norm_nonneg z) ρ
      linarith
    have h1 : ‖H z‖ ≤ Real.exp (max C 0 * E) := (hC z).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
    have h2 : 1 ≤ Real.exp (max C 0 * E) :=
      Real.one_le_exp (mul_nonneg (le_max_right _ _) (by linarith))
    have h3 : 1 + κ ≤ Real.exp (Real.log (1 + κ) * E) := by
      conv_lhs => rw [← Real.exp_log (show 0 < 1 + κ by linarith)]
      exact Real.exp_le_exp.2 (le_mul_of_one_le_right (Real.log_nonneg (by linarith)) hE1)
    have h4 : ‖F z‖ ≤ (1 + κ) * Real.exp (max C 0 * E) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0.le, add_mul, one_mul]
      exact add_le_add h2 (mul_le_mul_of_nonneg_left h1 hκ0.le)
    refine h4.trans ((mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [← Real.exp_add]; congr 1; ring
  have hF1 : (fun t : ℝ => (F t).re - 1) = fun t : ℝ => κ * (H t).re := by
    funext t; rw [hFre]; ring
  have hder : ∀ j : ℕ, ∀ x : ℝ, iteratedDeriv j (fun t : ℝ => (F t).re - 1) x
      = κ * (iteratedDeriv j H x).re := by
    intro j x
    rw [hF1, iteratedDeriv_const_mul_field, iteratedDeriv_re hHd]
  have hsign : ∀ j ≤ k, ∀ x : ℝ, 0 ≤ x →
      0 < (-1) ^ j * iteratedDeriv j (fun t : ℝ => (F t).re - 1) x := by
    intro j hj x hx
    have h1 := hHs j hj x hx
    have e : ((-1 : ℂ) ^ j * iteratedDeriv j H x).re = (-1) ^ j * (iteratedDeriv j H x).re := by
      rw [show ((-1 : ℂ) ^ j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
    rw [e] at h1
    rw [hder, mul_left_comm]
    exact mul_pos hκ0 h1
  obtain ⟨c1, C1, hc1, hC1, htwo⟩ := hHl.1
  have hFtwo : ∀ᶠ x : ℝ in atTop,
      κ * c1 * x ^ (-α) ≤ (F x).re - 1 ∧ (F x).re - 1 ≤ κ * C1 * x ^ (-α) := by
    filter_upwards [htwo] with x hx
    rw [hFre, add_sub_cancel_left, mul_assoc, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hκ0.le, mul_le_mul_of_nonneg_left hx.2 hκ0.le⟩
  have hFlim : k ≠ 0 → ∃ L : ℝ, 0 < L ∧
      Tendsto (fun x : ℝ => x ^ α * ((F x).re - 1)) atTop (𝓝 L) := by
    intro hk0
    obtain ⟨L, hL, h⟩ := hHl.2 hk0
    refine ⟨κ * L, mul_pos hκ0 hL, (h.const_mul κ).congr fun x => ?_⟩
    rw [hFre]; ring
  -- the maximum modulus from below
  have hlow : ∃ β > 0, ∃ᶠ r in atTop, β * r ^ ρ ≤ Real.log (maxMod F r) := by
    rcases eq_or_lt_of_le hρ with hρh | hρh
    · rw [← hρh]
      refine exists_frequently_sqrt_le_log hFd ⟨2, fun x hx => ?_⟩ ?_
      · have e : F x = (((F x).re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [ofReal_im, hFim])
        rw [e, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hF12 x hx).1])]
        exact (hF12 x hx).2
      · by_contra hcon
        push Not at hcon
        have h0 : Tendsto (fun x : ℝ => κ * C1 * x ^ (-α)) atTop (𝓝 0) := by
          simpa using (tendsto_rpow_neg_atTop hα).const_mul (κ * C1)
        have h1 : 0 < (F 0).re - 1 := by
          have h2 := hsign 0 (Nat.zero_le _) 0 le_rfl
          simpa using h2
        have h3 : (F 0).re - 1 ≤ 0 := by
          refine ge_of_tendsto h0 ?_
          filter_upwards [hFtwo] with x hx
          rw [← hcon x]
          exact hx.2
        linarith
    · -- zeros of `q - A`
      have hzero : ∀ j : ℕ, ∀ᶠ J : ℕ in atTop, ∀ i, J ≤ i → j = j → ∃ z : ℝ,
          (i * π) ^ ρ⁻¹ < z ∧ z < ((i + 1 : ℕ) * π) ^ ρ⁻¹ ∧ (D z).re = 0 := by
        intro _
        obtain ⟨X, hX⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hDl 1 one_pos)
        have ht : Tendsto (fun i : ℕ => ((i : ℝ) * π) ^ ρ⁻¹) atTop atTop :=
          (tendsto_rpow_atTop (inv_pos.2 hρ0)).comp
            (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos)
        obtain ⟨J, hJ⟩ := eventually_atTop.1 (ht.eventually_ge_atTop X)
        filter_upwards [eventually_ge_atTop J] with J' hJ' i hi _
        set x0 := ((i : ℝ) * π) ^ ρ⁻¹ with hx0
        set x1 := (((i + 1 : ℕ) : ℝ) * π) ^ ρ⁻¹ with hx1
        have h01 : x0 < x1 := by
          refine Real.rpow_lt_rpow (by positivity) ?_ (inv_pos.2 hρ0)
          exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) Real.pi_pos
        have hsign' : ∀ n : ℕ, X ≤ ((n : ℝ) * π) ^ ρ⁻¹ →
            0 < (-1) ^ n * (D (((n : ℝ) * π) ^ ρ⁻¹ : ℝ)).re := by
          intro n hn
          have h1 := hX _ hn
          rw [dist_zero_right, Real.norm_eq_abs, Real.rpow_inv_rpow (by positivity) hρ0.ne',
            Real.cos_nat_mul_pi, abs_lt] at h1
          rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] at h1 ⊢ <;> linarith [h1.1, h1.2]
        have ha : 0 < (-1) ^ i * (D (x0 : ℂ)).re := hsign' i (hJ i (hJ'.trans hi))
        have hb' : 0 < (-1) ^ (i + 1) * (D (x1 : ℂ)).re := hsign' (i + 1) (hJ (i + 1) (by omega))
        have h0m : (0 : ℝ) ∈ uIcc (D x0).re (D x1).re := by
          rw [pow_succ] at hb'
          rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] at ha hb'
          · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
          · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
        obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hDre.continuousOn h0m
        rw [uIcc_of_le h01.le] at hz
        change (D (z : ℂ)).re = 0 at hz0
        refine ⟨z, lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_, hz0⟩
        · rintro rfl
          rw [hz0, mul_zero] at ha
          exact lt_irrefl _ ha
        · intro e
          rw [e] at hz0
          rw [hz0, mul_zero] at hb'
          exact lt_irrefl _ hb'
      obtain ⟨J, hJ⟩ := eventually_atTop.1 (hzero 0)
      have hz : ∀ i : ℕ, ∃ z : ℝ, J ≤ i →
          (i * π) ^ ρ⁻¹ < z ∧ z < ((i + 1 : ℕ) * π) ^ ρ⁻¹ ∧ (D z).re = 0 := by
        intro i
        by_cases h : J ≤ i
        · obtain ⟨z, hz⟩ := hJ J le_rfl i h rfl
          exact ⟨z, fun _ => hz⟩
        · exact ⟨0, fun h' => absurd h' h⟩
      choose y hy using hz
      set h : ℂ → ℂ := fun z => q z - A z with hh
      have hhd : Differentiable ℂ h := hqP.diff.sub hAd
      have hh0 : 0 < ‖h 0‖ := by
        have e : h 0 = A 0 * (lam * D 0) := by simp only [hh, hq]; ring
        rw [e, norm_pos_iff, hA0]
        exact mul_ne_zero (inv_ne_zero (ofReal_ne_zero.2 hb0.ne'))
          (mul_ne_zero (ofReal_ne_zero.2 hlam0.ne') hD0)
      set c2 := Real.log 2 / (4 * π) with hc2
      have hc20 : 0 < c2 := div_pos (Real.log_pos one_lt_two) (mul_pos four_pos Real.pi_pos)
      have hcount : ∀ᶠ r : ℝ in atTop, ‖h 0‖ * Real.exp (2 * c2 * r ^ ρ / 1)
          ≤ maxMod q (2 * r) + Real.exp (2 * m * √(2 * r)) / b := by
        have hbig : ∀ᶠ r : ℝ in atTop, 2 * π * (J + 3) ≤ r ^ ρ :=
          (tendsto_rpow_atTop hρ0).eventually_ge_atTop _
        filter_upwards [hbig, eventually_gt_atTop 0] with r hr hr0
        have hrρ : 0 ≤ r ^ ρ := Real.rpow_nonneg hr0.le _
        set N := ⌊r ^ ρ / π⌋₊ - (J + 1) with hN
        have hπ := Real.pi_pos
        have hfl : J + 1 ≤ ⌊r ^ ρ / π⌋₊ := by
          refine Nat.le_floor ?_
          rw [le_div_iff₀ hπ]
          push_cast
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) J) hπ.le]
        have hNr : r ^ ρ / (2 * π) ≤ (N : ℝ) := by
          have h1 := Nat.lt_floor_add_one (r ^ ρ / π)
          rw [hN, Nat.cast_sub hfl]
          push_cast
          have h2 : r ^ ρ / π = 2 * (r ^ ρ / (2 * π)) := by field_simp
          have h3 : (J : ℝ) + 3 ≤ r ^ ρ / (2 * π) := by
            rw [le_div_iff₀ Real.two_pi_pos]
            linarith
          linarith
        have hymono : StrictMonoOn (fun i => y (J + i)) (Iio (N + 1)) := by
          intro i _ i' _ hii
          have h1 := (hy (J + i) (by omega)).2.1
          have h2 := (hy (J + i') (by omega)).1
          refine h1.trans (lt_of_le_of_lt ?_ h2)
          refine Real.rpow_le_rpow (by positivity) ?_ (inv_pos.2 hρ0).le
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : J + i + 1 ≤ J + i')) hπ.le
        set s : Finset ℂ := (Finset.range N).image fun i => ((y (J + i) : ℝ) : ℂ) with hs
        have hcard : s.card = N := by
          rw [hs, Finset.card_image_of_injOn, Finset.card_range]
          intro i hi i' hi' e
          rw [Finset.coe_range, mem_Iio] at hi hi'
          exact hymono.injOn (show i < N + 1 by omega) (show i' < N + 1 by omega)
            (ofReal_injective e)
        have hmem : ∀ z ∈ s, ∃ x : ℝ, z = x ∧ 0 < x ∧ x ≤ r ∧ (D x).re = 0 := by
          intro z hz
          rw [hs, Finset.mem_image] at hz
          obtain ⟨i, hi, rfl⟩ := hz
          rw [Finset.mem_range] at hi
          have h1 := hy (J + i) (by omega)
          refine ⟨_, rfl, lt_of_le_of_lt (Real.rpow_nonneg (by positivity) _) h1.1, ?_, h1.2.2⟩
          have h2 : ((J + i + 1 : ℕ) : ℝ) * π ≤ r ^ ρ := by
            have h3 : J + i + 1 ≤ ⌊r ^ ρ / π⌋₊ := by omega
            have h4 := (Nat.le_floor_iff (div_nonneg hrρ hπ.le)).1 h3
            rwa [le_div_iff₀ hπ] at h4
          have h5 := Real.rpow_le_rpow (by positivity) h2 (inv_pos.2 hρ0).le
          rw [Real.rpow_rpow_inv hr0.le hρ0.ne'] at h5
          exact h1.2.1.le.trans h5
        have hM : ∀ z : ℂ, ‖z‖ = 2 * r →
            ‖h z‖ ≤ maxMod q (2 * r) + Real.exp (2 * m * √(2 * r)) / b := by
          intro z hz
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [← hz]; exact le_maxMod hqP.diff.continuous z
          · rw [← hz]; exact hAbound z
        have hmain := norm_mul_two_pow_le hr0 s h hhd
          (fun z hz => by
            obtain ⟨x, rfl, _, _, h0⟩ := hmem z hz
            have hD : D x = 0 := Complex.ext h0 (by rw [zero_im, hDr])
            simp only [hh, hq, hD, mul_zero, add_zero, mul_one, sub_self])
          (fun z hz => by
            obtain ⟨x, rfl, hx, _⟩ := hmem z hz
            exact ofReal_ne_zero.2 hx.ne')
          (fun z hz => by
            obtain ⟨x, rfl, hx, hxr, _⟩ := hmem z hz
            rwa [Complex.norm_real, Real.norm_of_nonneg hx.le])
          hM
        rw [hcard] at hmain
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hmain
        rw [← Real.rpow_natCast 2 N, Real.rpow_def_of_pos two_pos]
        refine Real.exp_le_exp.2 ?_
        have h1 := mul_le_mul_of_nonneg_left hNr (Real.log_pos one_lt_two).le
        refine le_trans (le_of_eq ?_) h1
        rw [hc2]
        field_simp
        ring
      -- remove `A`, then pass from `q` to `F` by Cauchy's estimate
      have hAsmall : ∀ᶠ r : ℝ in atTop,
          Real.exp (2 * m * √(2 * r)) / b ≤ ‖h 0‖ / 2 * Real.exp (2 * c2 * r ^ ρ / 1) := by
        have h1 : ∀ᶠ r : ℝ in atTop, 2 * m * √(2 * r) ≤ c2 * r ^ ρ := by
          have h2 : Tendsto (fun r : ℝ => r ^ (ρ - 1 / 2)) atTop atTop :=
            tendsto_rpow_atTop (by linarith)
          filter_upwards [h2.eventually_ge_atTop (2 * m * √2 / c2), eventually_gt_atTop 0]
            with r hr hr0
          rw [div_le_iff₀ hc20] at hr
          have e : r ^ ρ = r ^ (ρ - 1 / 2) * √r := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr0, sub_add_cancel]
          rw [Real.sqrt_mul two_pos.le, e]
          have := mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg r)
          linarith
        have h3 : ∀ᶠ r : ℝ in atTop, 2 / (b * ‖h 0‖) ≤ Real.exp (c2 * r ^ ρ) :=
          (Real.tendsto_exp_atTop.comp
            ((tendsto_rpow_atTop hρ0).const_mul_atTop hc20)).eventually_ge_atTop _
        filter_upwards [h1, h3] with r h1 h3
        rw [div_one, show 2 * c2 * r ^ ρ = c2 * r ^ ρ + c2 * r ^ ρ by ring, Real.exp_add,
          div_le_iff₀ hb0]
        rw [div_le_iff₀ (mul_pos hb0 hh0)] at h3
        refine (Real.exp_le_exp.2 h1).trans ?_
        have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (c2 * r ^ ρ)).le
        nlinarith
      have hCauchy : ∀ s : ℝ, 0 ≤ s → maxMod q s
          ≤ k.factorial * (maxMod F (s + 1) + 1) / κ := by
        intro s hs
        have hFs := maxMod_nonneg F (s + 1)
        refine maxMod_le (by positivity) fun z hz => ?_
        have h1 : ∀ w ∈ sphere z 1, ‖H w‖ ≤ (maxMod F (s + 1) + 1) / κ := by
          intro w hw
          have hw' : ‖w‖ ≤ s + 1 := by
            rw [mem_sphere_iff_norm] at hw
            have := norm_le_norm_add_norm_sub' w z
            linarith
          have h2 : ‖F w‖ ≤ maxMod F (s + 1) := by
            have hs1 : (0 : ℝ) < s + 1 := by linarith
            refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (s + 1))
              isBounded_ball hFd.diffContOnCl (fun v hv => ?_) ?_
            · rw [frontier_ball _ hs1.ne', mem_sphere_zero_iff_norm] at hv
              rw [← hv]; exact le_maxMod hFd.continuous v
            · rw [closure_ball _ hs1.ne', mem_closedBall_zero_iff]; exact hw'
          have e : (κ : ℂ) * H w = F w - 1 := by simp only [hF]; ring
          have h3 : κ * ‖H w‖ ≤ maxMod F (s + 1) + 1 := by
            have h4 := norm_sub_le (F w) 1
            rw [← e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0.le, norm_one] at h4
            linarith
          rw [le_div_iff₀ hκ0, mul_comm]
          exact h3
        have h5 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k one_pos
          hHd.diffContOnCl h1
        rw [hHk, one_pow, div_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h5
        exact h5.trans_eq (mul_div_assoc _ _ _).symm
      set β := c2 / 3 ^ ρ with hβ
      have h3ρ : (0 : ℝ) < 3 ^ ρ := Real.rpow_pos_of_pos (by norm_num) _
      have hfin : ∀ᶠ r : ℝ in atTop, β * (2 * r + 1) ^ ρ ≤ Real.log (maxMod F (2 * r + 1)) := by
        set K := κ * (‖h 0‖ / 2) / k.factorial with hK
        have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
        have hK0 : 0 < K := by
          rw [hK]; positivity
        have h1 : ∀ᶠ r : ℝ in atTop, 2 / K ≤ Real.exp (c2 * r ^ ρ) :=
          (Real.tendsto_exp_atTop.comp
            ((tendsto_rpow_atTop hρ0).const_mul_atTop hc20)).eventually_ge_atTop _
        filter_upwards [hcount, hAsmall, h1, eventually_ge_atTop 1] with r h2 h3 h1 hr1
        have hr0 : 0 < r := by linarith
        have h4 : ‖h 0‖ / 2 * Real.exp (2 * c2 * r ^ ρ / 1) ≤ maxMod q (2 * r) := by
          linarith
        have h5 := h4.trans (hCauchy (2 * r) (by linarith))
        rw [le_div_iff₀ hκ0] at h5
        have h6 : K * Real.exp (2 * c2 * r ^ ρ / 1) ≤ maxMod F (2 * r + 1) + 1 := by
          rw [hK, div_mul_eq_mul_div, div_le_iff₀ hfac]
          linarith
        have h7 : Real.exp (c2 * r ^ ρ) ≤ maxMod F (2 * r + 1) := by
          rw [div_one, show 2 * c2 * r ^ ρ = c2 * r ^ ρ + c2 * r ^ ρ by ring, Real.exp_add] at h6
          rw [div_le_iff₀ hK0] at h1
          have h8 : 1 ≤ Real.exp (c2 * r ^ ρ) :=
            Real.one_le_exp (mul_nonneg hc20.le (Real.rpow_nonneg hr0.le _))
          have h9 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (c2 * r ^ ρ)).le
          nlinarith
        have h10 := Real.log_le_log (Real.exp_pos _) h7
        rw [Real.log_exp] at h10
        refine le_trans ?_ h10
        have h11 : (2 * r + 1) ^ ρ ≤ 3 ^ ρ * r ^ ρ := by
          rw [← Real.mul_rpow (by norm_num) hr0.le]
          exact Real.rpow_le_rpow (by positivity) (by linarith) hρ0.le
        refine (mul_le_mul_of_nonneg_left h11 (div_pos hc20 h3ρ).le).trans (le_of_eq ?_)
        field_simp
      refine ⟨β, div_pos hc20 h3ρ, ?_⟩
      have ht : Tendsto (fun r : ℝ => 2 * r + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 (tendsto_id.const_mul_atTop two_pos)
      exact ht.frequently hfin.frequently
  -- order, type and dilation
  obtain ⟨β, hβ, hfreq⟩ := hlow
  have hup : ∃ B : ℝ, ∀ᶠ r in atTop, Real.log (maxMod F r) ≤ B * r ^ ρ := by
    obtain ⟨C, hC⟩ := hFbound
    refine ⟨2 * max C 0, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hrρ : 1 ≤ r ^ ρ := Real.one_le_rpow hr hρ0.le
    have h1 : maxMod F r ≤ Real.exp (max C 0 * (1 + r ^ ρ)) := by
      refine maxMod_le (Real.exp_pos _).le fun z hz => (hC z).trans ?_
      rw [hz]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    have h2 : Real.log (maxMod F r) ≤ max C 0 * (1 + r ^ ρ) := by
      rcases eq_or_lt_of_le (maxMod_nonneg F r) with h | h
      · rw [← h, Real.log_zero]
        exact mul_nonneg (le_max_right _ _) (by linarith)
      · have h3 := Real.log_le_log h h1
        rwa [Real.log_exp] at h3
    have := mul_le_mul_of_nonneg_left hrρ (le_max_right C 0)
    linarith
  obtain ⟨B, hB⟩ := hup
  obtain ⟨σ, hσ, hot⟩ := exists_hasOrderType hB hβ hfreq
  set a := (τ / σ) ^ ρ⁻¹ with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos (div_pos hτ hσ) _
  have haρ : σ * a ^ ρ = τ := by
    rw [ha, Real.rpow_inv_rpow (div_pos hτ hσ).le hρ0.ne', mul_div_cancel₀ _ hσ.ne']
  set f : ℂ → ℂ := fun z => F (a * z) with hf
  have hfre : ∀ x : ℝ, f x = F (a * x : ℝ) := fun x => by simp [hf]
  have hfd : Differentiable ℂ f := hFd.comp (differentiable_id.const_mul _)
  have hfbound : ∃ A : ℝ, ∀ z, ‖f z‖ ≤ Real.exp (A * (1 + ‖z‖ ^ ρ)) := by
    obtain ⟨C, hC⟩ := hFbound
    refine ⟨max C 0 * max 1 (a ^ ρ), fun z => (hC _).trans (Real.exp_le_exp.2 ?_)⟩
    have hz := Real.rpow_nonneg (norm_nonneg z) ρ
    have haz : ‖(a : ℂ) * z‖ ^ ρ = a ^ ρ * ‖z‖ ^ ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le,
        Real.mul_rpow ha0.le (norm_nonneg _)]
    rw [haz, mul_assoc]
    have h1 : 1 + a ^ ρ * ‖z‖ ^ ρ ≤ max 1 (a ^ ρ) * (1 + ‖z‖ ^ ρ) := by
      have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 (a ^ ρ)) hz
      have h3 := le_max_left 1 (a ^ ρ)
      linarith
    have h4 : 0 ≤ 1 + a ^ ρ * ‖z‖ ^ ρ := by
      have := mul_nonneg (Real.rpow_nonneg ha0.le ρ) hz
      linarith
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) h4).trans
      (mul_le_mul_of_nonneg_left h1 (le_max_right _ _))
  have haα : ∀ x : ℝ, 0 ≤ x → (a * x) ^ (-α) = a ^ (-α) * x ^ (-α) := fun x hx =>
    Real.mul_rpow ha0.le hx
  have hat : Tendsto (fun x : ℝ => a * x) atTop atTop := tendsto_id.const_mul_atTop ha0
  have haα0 : 0 < a ^ (-α) := Real.rpow_pos_of_pos ha0 _
  have hfsign : ∀ j ≤ k, ∀ x : ℝ, 0 ≤ x →
      0 < (-1) ^ j * iteratedDeriv j (fun t : ℝ => (f t).re - 1) x := by
    intro j hj x hx
    have e : (fun t : ℝ => (f t).re - 1) = fun t : ℝ => (fun s : ℝ => (F s).re - 1) (a * t) := by
      funext t; simp only [hfre]
    have hcd : ContDiff ℝ j (fun s : ℝ => (F s).re - 1) :=
      ((contDiff_re hFd).of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).sub contDiff_const
    rw [e, iteratedDeriv_comp_const_mul hcd a]
    have h1 := hsign j hj (a * x) (mul_nonneg ha0.le hx)
    simp only
    rw [mul_left_comm]
    exact mul_pos (pow_pos ha0 j) h1
  -- the rational approximation errors
  obtain ⟨c0, hc0, hlower⟩ : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ u : ℝ → ℝ,
      IsRat (Ici 0) (2 * n) u →
      ¬ ∀ x : ℝ, 0 ≤ x → |(F x).re - u x| < c * (n : ℝ) ^ (-(k + α / ρ)) := by
    refine exists_lower (q := fun x => (q x).re) (κ := κ) (B0 := B0) (lam := lam) hρ0 hα hκ0 hB0
      hlam0 hlam2 (contDiff_re hFd) (fun x => ?_) hqP.lim
    have e : ((-1 : ℂ) ^ k * q x).re = (-1) ^ k * (q x).re := by
      rw [show ((-1 : ℂ) ^ k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
    rw [hder, hHk]
    simp only [e]
    ring
  set p := (k : ℝ) + α / ρ with hp
  have hp0 : 0 < p := by
    have := div_pos hα hρ0
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  have hpt : Tendsto (fun n : ℕ => c0 * (n : ℝ) ^ (-p)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hp0).comp tendsto_natCast_atTop_atTop).const_mul c0
  have hRf : ∀ n : ℕ, R n (fun x => (f x).re) = R n (fun x => (F x).re) := by
    intro n
    simp only [hfre]
    exact R_comp_mul n ha0 (fun x => (F x).re)
  have hRfi : ∀ n : ℕ, R n (fun x => ((f x).re)⁻¹) = R n (fun x => ((F x).re)⁻¹) := by
    intro n
    simp only [hfre]
    exact R_comp_mul n ha0 (fun x => ((F x).re)⁻¹)
  have hlow1 : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (c0 * (n : ℝ) ^ (-p)) ≤ R n (fun x => (F x).re) := by
    filter_upwards [hlower] with n hn
    by_contra hcon
    obtain ⟨u, hu, h⟩ := exists_real_of_R_lt (not_le.1 hcon)
    exact hn u hu h
  have hlow2 : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (c0 / 16 * (n : ℝ) ^ (-p)) ≤ R n (fun x => ((F x).re)⁻¹) := by
    filter_upwards [hlow1, hpt.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_gt_atTop 0] with n hn hs hn0
    by_contra hcon
    have hnp : 0 < c0 * (n : ℝ) ^ (-p) :=
      mul_pos hc0 (Real.rpow_pos_of_pos (by exact_mod_cast hn0) _)
    have h1 := R_inv_le (n := n) (h := fun x => ((F x).re)⁻¹) (m := 1 / 2)
      (e := c0 / 16 * (n : ℝ) ^ (-p)) (by norm_num) (fun x hx => by
        have h12 := hF12 x hx
        rw [abs_of_pos (inv_pos.2 (by linarith [h12.1])), one_div]
        exact inv_anti₀ (by linarith [h12.1]) h12.2) (not_le.1 hcon) (by linarith)
    simp only [inv_inv] at h1
    have h2 := hn.trans h1
    rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h2
    linarith
  have hupper := theorem2_upper (f := f) hfd (ρ := ρ) (α := α) (L := 1) hρ0 hα k hfbound ?_ ?_
  rotate_left
  · obtain ⟨X, hX⟩ := eventually_atTop.1 hFtwo
    refine Asymptotics.IsBigO.of_bound (κ * C1 * a ^ (-α)) ?_
    filter_upwards [hat.eventually_ge_atTop X, eventually_gt_atTop 0] with x hx hx0
    have h1 := hX (a * x) hx
    have h2 : 0 ≤ (f x).re - 1 := by
      rw [hfre]; linarith [(hF12 _ (mul_nonneg ha0.le hx0.le)).1]
    rw [Real.norm_of_nonneg h2, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), hfre, mul_assoc,
      ← haα x hx0.le]
    exact h1.2
  · intro hk0
    have e : ∀ x : ℝ, iteratedDeriv k (fun t : ℝ => (f t).re) x
        = iteratedDeriv k (fun t : ℝ => (f t).re - 1) x := by
      intro x
      have e1 : (fun t : ℝ => (f t).re - 1) = fun t : ℝ => -1 + (f t).re := by
        funext t; ring
      rw [e1, iteratedDeriv_const_add (Nat.pos_of_ne_zero hk0)]
    rcases neg_one_pow_eq_or ℝ k with h | h
    · left
      filter_upwards [eventually_ge_atTop 0] with x hx
      have h1 := hfsign k le_rfl x hx
      rw [h, one_mul] at h1
      rw [e]; exact h1.le
    · right
      filter_upwards [eventually_ge_atTop 0] with x hx
      have h1 := hfsign k le_rfl x hx
      rw [h] at h1
      rw [e]; linarith
  obtain ⟨⟨C2, hC2, hU2⟩, hU3⟩ := hupper
  obtain ⟨C3, hC3, hU3'⟩ := hU3 ⟨1, one_pos, fun x hx => by
    have h1 := (hF12 _ (mul_nonneg ha0.le hx)).1
    rw [hfre, abs_of_pos (by linarith)]
    exact h1⟩
  refine ⟨f, hfd, fun x => by rw [hfre, hFim], haρ ▸ hot.comp_mul ha0, hfbound,
    fun x hx => by rw [hfre]; exact hF12 _ (mul_nonneg ha0.le hx),
    fun hk0 => ?_, hfsign, ?_, fun hk0 => ?_,
    c0 / 16, max C2 C3, by positivity, lt_max_of_lt_left hC2, ?_⟩
  · have h0 : (f ((0 : ℝ) : ℂ)).re = 2 := by
      rw [hfre, mul_zero, hFre, ofReal_zero, hH2 hk0, hκ, inv_mul_cancel₀ hU.ne']
      norm_num
    exact_mod_cast h0
  · refine ⟨κ * c1 * a ^ (-α), κ * C1 * a ^ (-α), mul_pos (mul_pos hκ0 hc1) haα0,
      mul_pos (mul_pos hκ0 hC1) haα0, ?_⟩
    filter_upwards [hat.eventually hFtwo, eventually_ge_atTop 0] with x hx hx0
    rw [hfre, mul_assoc (κ * c1), mul_assoc (κ * C1), ← haα x hx0]
    exact hx
  · obtain ⟨L, hL, h⟩ := hFlim hk0
    refine ⟨a ^ (-α) * L, mul_pos haα0 hL, ((h.comp hat).const_mul (a ^ (-α))).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with x hx
    have h1 : a ^ (-α) * a ^ α = 1 := by
      rw [← Real.rpow_add ha0, neg_add_cancel, Real.rpow_zero]
    simp only [Function.comp, hfre]
    rw [Real.mul_rpow ha0.le hx]
    linear_combination (x ^ α * ((F (a * x : ℝ)).re - 1)) * h1
  · filter_upwards [hlow1, hlow2, hU2, hU3'] with n h1 h2 h3 h4
    have hnp : 0 ≤ (n : ℝ) ^ (-p) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [hRf] at h3 ⊢
    rw [hRfi] at h4 ⊢
    refine ⟨⟨(ENNReal.ofReal_le_ofReal ?_).trans h1,
      h3.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hnp))⟩,
      h2, h4.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hnp))⟩
    exact mul_le_mul_of_nonneg_right (by linarith) hnp

end ErdosReddyRational
