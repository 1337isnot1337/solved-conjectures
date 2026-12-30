import Conjectures.TaylorSeriesCentre.Transfer

/-!
# Theorem 1: finite exceptional sets

A series of packets for geodesics through the point `0` has `W_f = 𝔻 \ {0}`. The general case
follows by a change of the centre and finite sums.
-/

namespace TaylorSeriesCentre

open MeasureTheory Filter Topology ComplexConjugate SchwartzMap
open scoped Real

noncomputable section

/-! ### Fourier coefficients and Taylor coefficients -/

lemma integral_exp_int (k : ℤ) :
    ∫ s in (0 : ℝ)..2 * π, Complex.exp (Complex.I * k * s) = if k = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  · have h1 : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex h1]
    have h2 : Complex.I * (k : ℂ) * ((2 * π : ℝ) : ℂ) = k * (2 * π * Complex.I) := by
      push_cast; ring
    rw [h2, Complex.exp_int_mul_two_pi_mul_I]
    simp

lemma circleCoeff_of_hasSum {g : ℂ → ℂ} {c : ℕ → ℂ} (hc : Summable fun n => ‖c n‖)
    (h : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun n => c n * z ^ n) (g z)) (m : ℤ) :
    circleCoeff g m = if 0 ≤ m then c m.toNat else 0 := by
  have hn : ∀ s : ℝ, ‖Complex.exp (Complex.I * s)‖ = 1 := norm_phase
  have h1 : HasSum (fun n : ℕ => ∫ s in (0 : ℝ)..2 * π,
      c n * Complex.exp (Complex.I * s) ^ n * Complex.exp (-(Complex.I * m * s)))
      (∫ s in (0 : ℝ)..2 * π, g (Complex.exp (Complex.I * s)) *
        Complex.exp (-(Complex.I * m * s))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => ‖c n‖)
      (fun n => (by fun_prop : Continuous _).aestronglyMeasurable) (fun n => ?_)
      (Eventually.of_forall fun s _ => hc) (by simp) ?_
    · refine Eventually.of_forall fun s _ => ?_
      have e : -(Complex.I * m * s) = Complex.I * ((-(m * s) : ℝ) : ℂ) := by push_cast; ring
      rw [norm_mul, norm_mul, norm_pow, hn, e, norm_phase, one_pow, mul_one, mul_one]
    · exact Eventually.of_forall fun s _ => (h _ (hn s)).mul_right _
  have h2 : ∀ n : ℕ, ∫ s in (0 : ℝ)..2 * π,
      c n * Complex.exp (Complex.I * s) ^ n * Complex.exp (-(Complex.I * m * s)) =
      if (n : ℤ) = m then (2 * π : ℂ) * c n else 0 := by
    intro n
    have e : ∀ s : ℝ, c n * Complex.exp (Complex.I * s) ^ n * Complex.exp (-(Complex.I * m * s)) =
        c n * Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * s) := by
      intro s
      rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, integral_exp_int]
    simp only [sub_eq_zero]
    split_ifs <;> ring
  simp_rw [h2] at h1
  have hpi : (2 * π : ℂ) ≠ 0 := by
    simp
  rw [circleCoeff, ← h1.tsum_eq]
  split_ifs with hm
  · rw [tsum_eq_single m.toNat]
    · rw [ite_eq_left (Int.toNat_of_nonneg hm), inv_mul_cancel_left₀ hpi]
    · intro n hne
      rw [ite_eq_right]; omega
  · have : ∀ n : ℕ, (if (n : ℤ) = m then (2 * π : ℂ) * c n else 0) = 0 := fun n => by
      rw [ite_eq_right]; omega
    simp [this]

lemma circleNorm_of_hasSum {g : ℂ → ℂ} {c : ℕ → ℂ} (hc : Summable fun n => ‖c n‖)
    (h : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun n => c n * z ^ n) (g z)) :
    circleNorm g = ∑' n, ‖c n‖ := by
  rw [circleNorm]
  have h1 : Function.support (fun m : ℤ => ‖circleCoeff g m‖) ⊆ Set.range (Nat.cast : ℕ → ℤ) := by
    intro m hm
    rw [Function.mem_support, circleCoeff_of_hasSum hc h] at hm
    by_cases h0 : 0 ≤ m
    · exact ⟨m.toNat, Int.toNat_of_nonneg h0⟩
    · simp [h0] at hm
  rw [← Function.Injective.tsum_eq Nat.cast_injective h1]
  refine tsum_congr fun n => ?_
  rw [circleCoeff_of_hasSum hc h]; simp

/-- Composition of an entire function with a disc automorphism. -/
lemma tc_comp_mob {g : ℂ → ℂ} (hg : Differentiable ℂ g) {w : ℂ} (hw : w ∈ disc) :
    Summable (fun n => ‖tc (fun z => g (mob w z)) n‖) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun n => tc (fun z => g (mob w z)) n * z ^ n) (g (mob w z)) := by
  have hw' := mem_disc.1 hw
  have h0 := norm_nonneg w
  have hR : 1 < 2 / (1 + ‖w‖) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hd : DifferentiableOn ℂ (fun z => g (mob w z)) (Metric.ball 0 (2 / (1 + ‖w‖))) := by
    intro z hz
    rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hz
    have h1 : 1 - conj w * z ≠ 0 := one_sub_ne_zero (by nlinarith [norm_nonneg z])
    have h2 : DifferentiableAt ℂ (mob w) z := by unfold mob; fun_prop (disch := exact h1)
    exact ((hg _).comp z h2).differentiableWithinAt
  exact ⟨summable_tc hR hd, fun z hz => hasSum_tc hd (by
    rw [mem_ball_zero_iff]; linarith)⟩

lemma circleNorm_comp_mob {g : ℂ → ℂ} (hg : Differentiable ℂ g) {w : ℂ} (hw : w ∈ disc) :
    circleNorm (fun z => g (mob w z)) = ∑' n, ‖tc (fun z => g (mob w z)) n‖ :=
  circleNorm_of_hasSum (tc_comp_mob hg hw).1 fun z hz => (tc_comp_mob hg hw).2 z hz.le

/-! ### One packet -/

/-- A polynomial with exponents in `S`. -/
def poly (S : Finset ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑ n ∈ S, c n * z ^ n

lemma differentiable_poly (S : Finset ℕ) (c : ℕ → ℂ) : Differentiable ℂ (poly S c) := by
  unfold poly; fun_prop

/-- For large `N` the packet is a polynomial with small coefficients and large exponents. -/
lemma wave_eq_poly (F : 𝓢(ℝ, ℂ)) (hF : HasCompactSupport (hat F)) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (d : ℕ) : ∀ᶠ N : ℕ in atTop, ∃ (S : Finset ℕ) (c : ℕ → ℂ),
      (∀ n ∈ S, d < n) ∧ (∀ n, ‖c n‖ ≤ 1) ∧ ∀ z, wave F ζ N z = poly S c z := by
  obtain ⟨C, hC, hbd⟩ := wavelet_bounds F one_pos zero_le_one zero_le_one
  obtain ⟨-, -, b2⟩ := hbd 1 id (fun _ => 1) (fun _ => 0) one_pos le_rfl
    (fun u => hasDerivAt_id u) (fun u => hasDerivAt_const u 1) rfl (fun _ => le_rfl)
    (fun _ => by simp) (fun _ => by simp)
  have hF1 : wavelet F 1 1 id = F := by ext σ; simp [wavelet]
  rw [hF1] at b2
  obtain ⟨R, hR⟩ := hF.isCompact.isBounded.subset_closedBall 0
  have hRz : ∀ ξ, max R 0 < |ξ| → hat F ξ = 0 := by
    intro ξ hξ
    by_contra h
    have := hR (subset_tsupport _ h)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    exact absurd (this.trans (le_max_left _ _)) (not_le.2 hξ)
  set R' := max R 0
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hsqrt : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsqrt.eventually_ge_atTop (R' + d + 1), hsqrt.eventually_ge_atTop C,
    hsqrt.eventually_ge_atTop 1] with N h1 h2 h3
  have hs0 : 0 < √(N : ℝ) := by linarith
  have hN : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  set c : ℕ → ℂ := fun n => ((√(N : ℝ) : ℝ) : ℂ)⁻¹ *
    (hat F (((n : ℝ) - N) / √(N : ℝ)) * conj ζ ^ n) with hc
  set S : Finset ℕ := (Finset.range (⌈(N : ℝ) + R' * √(N : ℝ)⌉₊ + 1)).filter
    fun n => |(n : ℝ) - N| ≤ R' * √(N : ℝ) with hS
  refine ⟨S, c, ?_, ?_, ?_⟩
  · intro n hn
    have h4 := (abs_le.1 (Finset.mem_filter.1 hn).2).1
    have : (d : ℝ) < n := by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    exact_mod_cast this
  · intro n
    simp only [hc]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj, hζ, one_pow, mul_one, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hs0.le, inv_mul_le_iff₀ hs0, mul_one]
    refine (b2 _).trans (le_trans ?_ h2)
    refine mul_le_of_le_one_right hC.le (inv_le_one_of_one_le₀ ?_)
    linarith [sq_nonneg (((n : ℝ) - N) / √(N : ℝ))]
  · intro z
    have hz : ∀ m : ℤ, m ∉ S.map ⟨(Nat.cast : ℕ → ℤ), Nat.cast_injective⟩ →
        hat F ((m - N) / √(N : ℝ)) * conj ζ ^ m * z ^ m = 0 := by
      intro m hm
      rw [hRz, zero_mul, zero_mul]
      rw [abs_div, abs_of_pos hs0, lt_div_iff₀ hs0]
      by_contra hle
      rw [not_lt] at hle
      apply hm
      have h4 := abs_le.1 hle
      have h5 : (0 : ℝ) < m := by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      have h6 : 0 ≤ m := by exact_mod_cast h5.le
      have h7 : ((m.toNat : ℕ) : ℝ) = m := by
        have := Int.toNat_of_nonneg h6
        exact_mod_cast this
      refine Finset.mem_map.2 ⟨m.toNat, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩,
        Int.toNat_of_nonneg h6⟩
      · have h8 : (m.toNat : ℝ) ≤ ⌈(N : ℝ) + R' * √(N : ℝ)⌉₊ := by
          rw [h7]; exact le_trans (by linarith) (Nat.le_ceil _)
        have : m.toNat ≤ ⌈(N : ℝ) + R' * √(N : ℝ)⌉₊ := by exact_mod_cast h8
        omega
      · rw [h7]; exact hle
    rw [wave, tsum_eq_sum hz, Finset.sum_map, poly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hc, Function.Embedding.coeFn_mk, zpow_natCast, Int.cast_natCast]
    ring

lemma chirpRate_eq {ζ w : ℂ} (hζ : ‖ζ‖ = 1) :
    chirpRate ζ w = -(2 * (w * conj ζ).im) / ‖1 + w * conj ζ‖ ^ 2 := by
  have h1 : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; simp
  have hz0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  set v := w * conj ζ with hv
  have hw : w = ζ * v := by rw [hv]; linear_combination -w * h1
  have e : (ζ - w) / (ζ + w) = (1 - v) / (1 + v) := by
    rw [hw, ← mul_div_mul_left (1 - v) (1 + v) hz0]
    congr 1 <;> ring
  rw [chirpRate, e, Complex.div_im, ← Complex.normSq_eq_norm_sq, ← sub_div]
  congr 1
  simp; ring

/-- The packet for step `k`. -/
lemma exists_stage (k : ℕ) (hk : 1 ≤ k) (d : ℕ) : ∃ (S : Finset ℕ) (c : ℕ → ℂ),
    (∀ n ∈ S, d < n) ∧ (∀ n, ‖c n‖ ≤ 1) ∧ 1 / 2 ≤ ∑ n ∈ S, ‖c n‖ ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 - 1 / (k + 1) →
        1 / (k : ℝ) ^ 2 ≤ |(w * conj (Complex.exp (Complex.I * ((1 / k : ℝ) : ℂ)))).im| →
        ∑' n, ‖tc (fun z => poly S c (mob w z)) n‖ ≤ (1 / 2) ^ k := by
  set ζ := Complex.exp (Complex.I * ((1 / k : ℝ) : ℂ)) with hζdef
  have hζ : ‖ζ‖ = 1 := norm_phase _
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_packet (η := 1 / (2 * (k : ℝ) ^ 2))
    (B := 2 * ((k : ℝ) + 1) ^ 2) (ε := (1 / 2) ^ (k + 1)) (by positivity) (by nlinarith)
    (by positivity)
  set K : Set ℂ := {w | ‖w‖ ≤ 1 - 1 / (k + 1) ∧ 1 / (k : ℝ) ^ 2 ≤ |(w * conj ζ).im|} with hK
  have hkk : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) (1 - 1 / (k + 1))).of_isClosed_subset ?_ ?_
    · refine (isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const
          (Complex.continuous_im.comp (continuous_id.mul continuous_const)).abs)
    · intro w hw; exact mem_closedBall_zero_iff.2 hw.1
  have hKd : K ⊆ disc := fun w hw => lt_of_le_of_lt hw.1 (by linarith)
  have hK0 : IsCompact ({0} : Set ℂ) := isCompact_singleton
  have t1 := Metric.tendstoUniformlyOn_iff.1 (circleNorm_wave_tendsto F hζ hKc hKd)
    ((1 / 2) ^ (k + 1)) (by positivity)
  have t0 := Metric.tendstoUniformlyOn_iff.1 (circleNorm_wave_tendsto F hζ hK0
    (by simpa using zero_mem_disc)) (1 / 2) (by norm_num)
  obtain ⟨N, h1, h0, S, c, hS, hc, hp⟩ :=
    (t1.and (t0.and (wave_eq_poly F hF1 hζ d))).exists
  have hpw : wave F ζ N = poly S c := funext hp
  refine ⟨S, c, hS, hc, ?_, ?_⟩
  · have h2 := h0 0 rfl
    have hr0 : chirpRate ζ 0 = 0 := by rw [chirpRate_eq hζ]; simp
    rw [hr0, hF2, hpw, Real.dist_eq] at h2
    have h3 : circleNorm (fun z => poly S c (mob 0 z)) = ∑ n ∈ S, ‖c n‖ := by
      have hs : Summable fun n => ‖if n ∈ S then c n else 0‖ :=
        summable_of_ne_finset_zero (s := S) fun n hn => by simp [hn]
      rw [circleNorm_of_hasSum hs fun z _ => ?_, tsum_eq_sum (s := S) fun n hn => by simp [hn]]
      · exact Finset.sum_congr rfl fun n hn => by simp [hn]
      · have : HasSum (fun n => (if n ∈ S then c n else 0) * z ^ n)
            (∑ n ∈ S, (if n ∈ S then c n else 0) * z ^ n) :=
          hasSum_sum_of_ne_finset_zero fun n hn => by simp [hn]
        convert this using 1
        simp only [mob_zero_left, poly]
        exact Finset.sum_congr rfl fun n hn => by simp [hn]
    rw [h3] at h2
    have := (abs_lt.1 h2).2
    linarith
  · intro w hw1 hw2
    have hwd := hKd ⟨hw1, hw2⟩
    have h2 := h1 w ⟨hw1, hw2⟩
    have hv : ‖w * conj ζ‖ = ‖w‖ := by rw [norm_mul, Complex.norm_conj, hζ, mul_one]
    have hw3 : ‖w‖ < 1 := hwd
    have b1 : ‖1 + w * conj ζ‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [hv, norm_one]; linarith
    have b2 : 1 / ((k : ℝ) + 1) ≤ ‖1 + w * conj ζ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(w * conj ζ))
      rw [norm_neg, hv, norm_one, sub_neg_eq_add] at this
      linarith
    have b0 : 0 < ‖1 + w * conj ζ‖ := lt_of_lt_of_le hkk b2
    have b3 : |(w * conj ζ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (by rw [hv]; exact hw3.le)
    have hr : |chirpRate ζ w| = 2 * |(w * conj ζ).im| / ‖1 + w * conj ζ‖ ^ 2 := by
      rw [chirpRate_eq hζ, abs_div, abs_neg, abs_mul, abs_two,
        abs_of_nonneg (by positivity : 0 ≤ ‖1 + w * conj ζ‖ ^ 2)]
    have h3 := hF3 (chirpRate ζ w) (by
      rw [hr, le_div_iff₀ (by positivity)]
      have : ‖1 + w * conj ζ‖ ^ 2 ≤ 4 := by nlinarith
      calc 1 / (2 * (k : ℝ) ^ 2) * ‖1 + w * conj ζ‖ ^ 2 ≤ 1 / (2 * (k : ℝ) ^ 2) * 4 := by gcongr
        _ = 2 * (1 / (k : ℝ) ^ 2) := by field_simp; norm_num
        _ ≤ _ := by gcongr) (by
      rw [hr, div_le_iff₀ (by positivity)]
      have h4 : (1 / ((k : ℝ) + 1)) ^ 2 ≤ ‖1 + w * conj ζ‖ ^ 2 := by gcongr
      calc 2 * |(w * conj ζ).im| ≤ 2 * 1 := by gcongr
        _ = 2 * ((k : ℝ) + 1) ^ 2 * (1 / ((k : ℝ) + 1)) ^ 2 := by field_simp
        _ ≤ _ := by gcongr)
    rw [hpw, circleNorm_comp_mob (differentiable_poly S c) hwd, Real.dist_eq] at h2
    have := (abs_lt.1 h2).1
    rw [pow_succ] at this h3
    linarith

/-! ### The series of packets -/

lemma hasSum_fiber {u : ℕ → ℕ → ℂ} (h : Summable fun x : ℕ × ℕ => u x.1 x.2) {g : ℕ → ℂ} {s : ℂ}
    (hs : ∑' k, ∑' n, u k n = s) (hg : ∀ n, HasSum (fun k => u k n) (g n)) : HasSum g s := by
  have h1 : HasSum (fun x : ℕ × ℕ => u x.1 x.2) s := by
    rw [← hs, ← h.tsum_prod]; exact h.hasSum
  have h2 : HasSum (fun x : ℕ × ℕ => u x.2 x.1) s := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 h1
  exact HasSum.prod_fiberwise (f := fun x : ℕ × ℕ => u x.2 x.1) h2 hg

/-- A series of functions whose coefficient norms have a finite total sum. -/
lemma mem_centers_of_series {f : ℂ → ℂ} {p : ℕ → ℂ → ℂ} {b : ℕ → ℕ → ℂ} {w : ℂ} (hw : w ∈ disc)
    (hp : ∀ k, ∀ z ∈ disc, HasSum (fun m => b k m * z ^ m) (p k (mob w z)))
    (hb : ∀ k, Summable fun m => ‖b k m‖) (hb' : Summable fun k => ∑' m, ‖b k m‖)
    (hf : ∀ u ∈ disc, f u = ∑' k, p k u) : w ∈ centers f := by
  have h1 : Summable fun x : ℕ × ℕ => ‖b x.1 x.2‖ :=
    (summable_prod_of_nonneg fun x => norm_nonneg _).2 ⟨hb, hb'⟩
  have h2 : Summable fun x : ℕ × ℕ => ‖b x.2 x.1‖ := (Equiv.prodComm ℕ ℕ).summable_iff.2 h1
  have h3 := (summable_prod_of_nonneg fun x : ℕ × ℕ => norm_nonneg (b x.2 x.1)).1 h2
  refine ⟨hw, fun m => ∑' k, b k m, ?_, fun z hz => ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => norm_tsum_le_tsum_norm (h3.1 m)) h3.2
  · have hz' : ‖z‖ ≤ 1 := le_of_lt hz
    have h4 : Summable fun x : ℕ × ℕ => b x.1 x.2 * z ^ x.2 := by
      refine Summable.of_norm_bounded h1 fun x => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz')
    refine hasSum_fiber (u := fun k m => b k m * z ^ m) h4 ?_ fun m => ?_
    · rw [hf _ (mob_mem_disc hw hz)]
      exact tsum_congr fun k => (hp k z hz).tsum_eq
    · have h7 : Summable fun k => b k m := Summable.of_norm (h3.1 m)
      exact h7.hasSum.mul_right _

lemma eventually_im_ge {w : ℂ} (hw : w ≠ 0) : ∀ᶠ k : ℕ in atTop,
    1 / (k : ℝ) ^ 2 ≤ |(w * conj (Complex.exp (Complex.I * ((1 / k : ℝ) : ℂ)))).im| := by
  have e : ∀ x : ℝ, (w * conj (Complex.exp (Complex.I * (x : ℂ)))).im =
      w.im * Real.cos x - w.re * Real.sin x := by
    intro x
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; ring
  simp only [e]
  have h0 : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  by_cases hi : w.im = 0
  · have hr : w.re ≠ 0 := fun h => hw (Complex.ext h hi)
    have hr' : 0 < |w.re| := abs_pos.2 hr
    filter_upwards [h0.eventually (gt_mem_nhds (by positivity : 0 < |w.re| / 2)),
      eventually_ge_atTop 1] with k h1 h2
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast h2
    set x := 1 / (k : ℝ) with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; exact hk
    have h3 : x / 2 ≤ Real.sin x := by
      have := Real.sin_gt_sub_cube hx0
      nlinarith [pow_le_one₀ hx0.le hx1 (n := 2)]
    have h4 : 1 / (k : ℝ) ^ 2 = x ^ 2 := by rw [hx]; ring
    rw [h4, hi, zero_mul, zero_sub, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sin x)]
    calc x ^ 2 ≤ |w.re| / 2 * x := by nlinarith
      _ = |w.re| * (x / 2) := by ring
      _ ≤ _ := by gcongr
  · have h1 : Tendsto (fun k : ℕ => |w.im * Real.cos (1 / (k : ℝ)) - w.re * Real.sin (1 / (k : ℝ))| -
        (1 / (k : ℝ)) ^ 2) atTop (𝓝 (|w.im * Real.cos 0 - w.re * Real.sin 0| - 0 ^ 2)) := by
      have hc : Continuous fun x : ℝ => |w.im * Real.cos x - w.re * Real.sin x| - x ^ 2 := by
        fun_prop
      exact (hc.tendsto 0).comp h0
    have h2 : 0 < |w.im * Real.cos 0 - w.re * Real.sin 0| - (0 : ℝ) ^ 2 := by
      simpa using hi
    filter_upwards [h1.eventually (lt_mem_nhds h2)] with k hk
    have : 1 / (k : ℝ) ^ 2 = (1 / (k : ℝ)) ^ 2 := by ring
    rw [this]; linarith

/-- The construction for the single exceptional point `0`. -/
theorem exists_single : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧ centers f = disc \ {0} := by
  classical
  choose S₀ c₀ h1 h2 h3 h4 using fun k : ℕ => exists_stage (k + 1) (by omega)
  let D : ℕ → ℕ := fun k => Nat.rec 0 (fun k d => max d ((S₀ k d).sup id)) k
  have hD : ∀ k, D (k + 1) = max (D k) ((S₀ k (D k)).sup id) := fun k => rfl
  set S : ℕ → Finset ℕ := fun k => S₀ k (D k) with hS
  set c : ℕ → ℕ → ℂ := fun k => c₀ k (D k) with hc
  have hmono : Monotone D := monotone_nat_of_le_succ fun k => by rw [hD]; exact le_max_left _ _
  have hlow : ∀ k, ∀ n ∈ S k, D k < n := fun k => h1 k (D k)
  have hup : ∀ k, ∀ n ∈ S k, n ≤ D (k + 1) := fun k n hn => by
    rw [hD]; exact le_max_of_le_right (Finset.le_sup (f := id) hn)
  have huniq : ∀ k l n, n ∈ S k → n ∈ S l → k = l := by
    intro k l n hk hl
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := (hup k n hk).trans (hmono (Nat.succ_le_of_lt h))
      exact absurd (hlow l n hl) (by omega)
    · have := (hup l n hl).trans (hmono (Nat.succ_le_of_lt h))
      exact absurd (hlow k n hk) (by omega)
  -- the coefficient of `z ^ n`
  set b : ℕ → ℕ → ℂ := fun k n => if n ∈ S k then c k n else 0 with hb
  have hbS : ∀ k n, n ∈ S k → ∀ l, l ≠ k → b l n = 0 := by
    intro k n hn l hl
    simp only [hb]
    rw [ite_eq_right]
    exact fun h => hl (huniq l k n h hn)
  have hbsum : ∀ n, HasSum (fun k => b k n) (∑' k, b k n) ∧ ‖∑' k, b k n‖ ≤ 1 := by
    intro n
    by_cases h : ∃ k, n ∈ S k
    · obtain ⟨k, hk⟩ := h
      have hsingle := hasSum_single k (hbS k n hk)
      refine ⟨hsingle.summable.hasSum, ?_⟩
      rw [hsingle.tsum_eq]
      simp only [hb, hk, ite_true]
      exact h2 k (D k) n
    · push Not at h
      have : (fun k => b k n) = fun _ => 0 := funext fun k => by simp [hb, h k]
      rw [this]; simp
  set A : ℕ → ℂ := fun n => ∑' k, b k n with hA
  have hAS : ∀ k n, n ∈ S k → A n = c k n := by
    intro k n hn
    rw [hA]; simp only
    rw [tsum_eq_single k (hbS k n hn)]
    simp [hb, hn]
  set f : ℂ → ℂ := fun z => ∑' k, poly (S k) (c k) z with hf
  have hpoly : ∀ k z, HasSum (fun n => b k n * z ^ n) (poly (S k) (c k) z) := by
    intro k z
    have : HasSum (fun n => b k n * z ^ n) (∑ n ∈ S k, b k n * z ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn => by simp [hb, hn]
    convert this using 1
    rw [poly]
    exact Finset.sum_congr rfl fun n hn => by simp [hb, hn]
  have hfsum : ∀ z ∈ disc, HasSum (fun n => A n * z ^ n) (f z) := by
    intro z hz
    have hz' : ‖z‖ < 1 := hz
    have s1 : Summable fun x : ℕ × ℕ => ‖b x.2 x.1 * z ^ x.1‖ := by
      refine (summable_prod_of_nonneg fun x => norm_nonneg _).2 ⟨fun n => ?_, ?_⟩
      · by_cases h : ∃ k, n ∈ S k
        · obtain ⟨k, hk⟩ := h
          exact (hasSum_single k fun l hl => by simp [hbS k n hk l hl]).summable
        · push Not at h
          have : (fun k => ‖b k n * z ^ n‖) = fun _ => 0 := funext fun k => by simp [hb, h k]
          change Summable fun k => ‖b k n * z ^ n‖
          rw [this]; exact summable_zero
      · refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _) (fun n => ?_)
          (summable_geometric_of_lt_one (norm_nonneg z) hz')
        by_cases h : ∃ k, n ∈ S k
        · obtain ⟨k, hk⟩ := h
          rw [tsum_eq_single k fun l hl => by simp [hbS k n hk l hl]]
          rw [norm_mul, norm_pow]
          refine mul_le_of_le_one_left (by positivity) ?_
          simp only [hb, hk, ite_true]
          exact h2 k (D k) n
        · push Not at h
          have : (fun k => ‖b k n * z ^ n‖) = fun _ => 0 := funext fun k => by simp [hb, h k]
          simp only [this, tsum_zero]; positivity
    have s2 : Summable fun x : ℕ × ℕ => b x.2 x.1 * z ^ x.1 := s1.of_norm
    have s3 : Summable fun x : ℕ × ℕ => b x.1 x.2 * z ^ x.2 := (Equiv.prodComm ℕ ℕ).summable_iff.2 s2
    exact hasSum_fiber (u := fun k n => b k n * z ^ n) s3
      (tsum_congr fun k => (hpoly k z).tsum_eq) fun n => (hbsum n).1.mul_right _
  refine ⟨f, ?_, ?_⟩
  · rw [disc_eq] at hfsum ⊢
    exact differentiableOn_of_hasSum one_pos hfsum
  ext w
  by_cases hw : w ∈ disc
  swap
  · simp only [Set.mem_sdiff, hw, false_and, iff_false]
    exact fun h => hw h.1
  simp only [Set.mem_sdiff, hw, true_and, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, a, ha, has⟩ rfl
    have h5 : ∀ n, a n = A n := by
      intro n
      have e1 := tc_eq_of_hasSum (g := f) one_pos (a := a) (by
        rw [← disc_eq]; intro z hz; have := has z hz; rwa [mob_zero_left] at this) n
      have e2 := tc_eq_of_hasSum (g := f) one_pos (a := A) (by rwa [← disc_eq]) n
      rw [← e1, e2]
    simp_rw [h5] at ha
    -- partial sums over the first `K` blocks
    have h6 : ∀ K : ℕ, (K : ℝ) / 2 ≤ ∑' n, ‖A n‖ := by
      intro K
      have hdis : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S := by
        intro k _ l _ hkl
        exact Finset.disjoint_left.2 fun n hk hl => hkl (huniq k l n hk hl)
      calc (K : ℝ) / 2 = ∑ _k ∈ Finset.range K, (1 / 2 : ℝ) := by simp; ring
        _ ≤ ∑ k ∈ Finset.range K, ∑ n ∈ S k, ‖A n‖ := by
            refine Finset.sum_le_sum fun k _ => (h3 k (D k)).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun n hn => by rw [hAS k n hn]
        _ = ∑ n ∈ (Finset.range K).biUnion S, ‖A n‖ := (Finset.sum_biUnion hdis).symm
        _ ≤ _ := ha.sum_le_tsum _ fun n _ => norm_nonneg _
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * ∑' n, ‖A n‖)
    linarith [h6 K]
  · intro hw0
    refine mem_centers_of_series (p := fun k => poly (S k) (c k))
      (b := fun k => tc fun z => poly (S k) (c k) (mob w z)) hw
      (fun k z hz => (tc_comp_mob (differentiable_poly _ _) hw).2 z (le_of_lt hz))
      (fun k => (tc_comp_mob (differentiable_poly _ _) hw).1) ?_ (fun u _ => rfl)
    have h7 : Tendsto (fun k : ℕ => 1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h8 : ∀ᶠ k : ℕ in atTop, ∑' m, ‖tc (fun z => poly (S k) (c k) (mob w z)) m‖ ≤
        (1 / 2) ^ (k + 1) := by
      filter_upwards [h7.eventually (lt_mem_nhds (by rw [sub_zero]; exact hw)),
        (tendsto_add_atTop_nat 1).eventually (eventually_im_ge hw0)] with k hk1 hk2
      exact h4 k (D k) w hk1.le hk2
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_nat_add_iff 1).2 (summable_geometric_two)) (h8.mono fun k hk => ?_)
    rwa [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]

/-- **Theorem 1.** For every nonempty finite set `E` in the disc there is an analytic function
`f` in the disc with `W_f = 𝔻 \ E`. -/
theorem exists_centers_eq_compl_finite (E : Finset ℂ) (hne : E.Nonempty)
    (hE : ∀ w ∈ E, w ∈ disc) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧ centers f = disc \ (↑E : Set ℂ) :=
  finite_of_single exists_single E hne hE

end

end TaylorSeriesCentre
