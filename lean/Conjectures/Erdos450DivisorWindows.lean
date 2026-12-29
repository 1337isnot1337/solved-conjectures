import Conjectures.Erdos450DivisorWindows.Density
import Conjectures.Erdos450DivisorWindows.Threshold

/-!
# Erdős #450: the uniform order of divisor-window density (partial: two inputs from Ford assumed)

Formalization of `results/erdos-450-divisor-windows/UNIFORM-WINDOW-ORDER.md`.
Let `D_n(y)` (`worstDensity`) be the supremum over natural `x` of the proportion of integers in
`(x, x+y)` with a divisor strictly between `n` and `2n`, `H = min(n, y/n)` (`windowScale`),
`δ = 1 - (1 + log log 2)/log 2` (`fordDelta`) and `F(H) = (log H)^{-δ} (log log H)^{-3/2}`
(`densityOrder`).

* `density_bounds`: (1), `c F(H) ≤ openDensity n 0 y ≤ D_n(y) ≤ C F(H)` for `H ≥ H₀`, together with
  the same upper bound for half-open windows `(x, x+y]` at every real `x ≥ 0`.
* `log_threshold_order`: (2), `a U(ε) ≤ log(Y_ε(n)/n) ≤ b U(ε)` for `ε ≤ ε₀` and `n ≥ N(ε)`,
  where `U(ε) = ε^{-1/δ} (log(1/ε))^{-3/(2δ)}` and `Y_ε(n)` is the least threshold.
* `log_threshold_order_uniform`: (2) for all `n ≥ 3` with `K F(n) ≤ ε ≤ ε₀`, also for the threshold
  with strict inequality.
* `uniform_density_and_log_threshold`: both, in exactly the form of the formalization goal
  `integrations/prove2me/missions/erdos-450-divisor-windows/goal.lean`.

These are conditional on the two published estimates of Ford stated in
`Erdos450DivisorWindows.Defs` as `FordDivisorLogSum` (the squarefree divisor-log sum, for the
upper bound) and `FordCorollary2Lower` (the lower half of Ford's Corollary 2, for the lower
bound).  Everything else is proved here: the rough-number sieve (from the Brun-type sieve of
`Erdos301Density`), the extension of the divisor-log sum to all smooth integers, inequalities
(4) and (5), the local bound (6), the adaptive decomposition, and the inversion to (2).
`density_upper` is the upper half of (1), which needs only `FordDivisorLogSum`.
-/

namespace Erdos450DivisorWindows

/-- **(2)**, assuming both inputs from Ford. -/
theorem log_threshold_order (hF : FordDivisorLogSum) (hL : FordCorollary2Lower) :
    ∃ a b ε₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
          ∃ Y : ℕ, IsWindowThreshold n ε Y ∧
            a * logThresholdOrder ε ≤ Real.log ((Y : ℝ) / (n : ℝ)) ∧
            Real.log ((Y : ℝ) / (n : ℝ)) ≤ b * logThresholdOrder ε := by
  obtain ⟨c, C, H₀, hc, hC, hH₀, hb⟩ := density_bounds hF hL
  have hH₀pos : 0 < H₀ := lt_trans (Real.exp_pos 1) hH₀
  have hℓ0 : 1 < Real.log H₀ := by
    rw [Real.lt_log_iff_exp_lt hH₀pos]; exact hH₀
  refine threshold_order hc hC hℓ0 (fun n y hn hy hℓ => ?_)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hH0 : 0 < windowScale n y := lt_min hnR (div_pos hyR hnR)
  have hH : H₀ ≤ windowScale n y := by
    rw [← Real.exp_log hH₀pos, ← Real.exp_log hH0]; exact Real.exp_le_exp.2 hℓ
  obtain ⟨h1, h2, h3, -⟩ := hb n y hn hy hH
  exact ⟨h1.trans h2, h3⟩

/-- **(1) and (2)**, assuming both inputs from Ford; the statement is the formalization goal
`Prove2MeErdos450DivisorWindows.uniform_density_and_log_threshold`, with the goal's
definitions copied in `Erdos450DivisorWindows.Defs`. -/
theorem uniform_density_and_log_threshold (hF : FordDivisorLogSum) (hL : FordCorollary2Lower) :
    (∃ c C H₀ : ℝ, 0 < c ∧ 0 < C ∧ Real.exp 1 < H₀ ∧
      ∀ n y : ℕ, 0 < n → 0 < y → H₀ ≤ windowScale n y →
        c * densityOrder (windowScale n y) ≤ openDensity n 0 y ∧
        openDensity n 0 y ≤ worstDensity n y ∧
        worstDensity n y ≤ C * densityOrder (windowScale n y) ∧
        ∀ x : ℝ, 0 ≤ x → halfOpenDensity n x y ≤ C * densityOrder (windowScale n y)) ∧
    (∃ a b ε₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
          ∃ Y : ℕ, IsWindowThreshold n ε Y ∧
            a * logThresholdOrder ε ≤ Real.log ((Y : ℝ) / (n : ℝ)) ∧
            Real.log ((Y : ℝ) / (n : ℝ)) ≤ b * logThresholdOrder ε) :=
  ⟨density_bounds hF hL, log_threshold_order hF hL⟩

/-! ## The simultaneous range, strict thresholds, and (3) for every `z ≥ 3` -/

/-- **(3)** for every integer `z ≥ 3`, assuming Ford's squarefree divisor-log sum. -/
theorem smooth_sum_le_three (hF : FordDivisorLogSum) : ∃ K : ℝ, 0 < K ∧
    ∀ z : ℕ, 3 ≤ z → ∀ A : Finset ℕ, (∀ a ∈ A, 1 ≤ a ∧ IsSmooth z a) →
      ∑ a ∈ A, divisorLogLength a / a ≤ K * fordPhi z := by
  obtain ⟨K₁, hK₁, z₀, hz₀, h⟩ := smooth_sum_le hF
  have hz₀R : (16 : ℝ) ≤ z₀ := by exact_mod_cast hz₀
  have hΦ₀ : 0 ≤ fordPhi z₀ := fordPhi_nonneg (exp_one_le_sixteen.trans hz₀R)
  set M := Real.log (Real.log z₀) ^ ((3 : ℝ) / 2) with hM
  have hll₀ : 0 < Real.log (Real.log z₀) := lt_of_lt_of_le one_pos (one_le_loglog hz₀R)
  have hM0 : 0 < M := Real.rpow_pos_of_pos hll₀ _
  refine ⟨K₁ + K₁ * fordPhi z₀ * M, by positivity, fun z hz A hA => ?_⟩
  have hz3 : (3 : ℝ) ≤ z := by exact_mod_cast hz
  have hl1 : 1 < Real.log z := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hll : 0 < Real.log (Real.log z) := Real.log_pos hl1
  have hΦ : 0 ≤ fordPhi z := by unfold fordPhi; positivity
  rcases le_total z₀ z with hc | hc
  · refine (h z hc A hA).trans (mul_le_mul_of_nonneg_right ?_ hΦ)
    have : 0 ≤ K₁ * fordPhi z₀ * M := by positivity
    linarith
  · have h1 := h z₀ le_rfl A (fun a ha => ⟨(hA a ha).1, (hA a ha).2.mono hc⟩)
    have hzz : (z : ℝ) ≤ z₀ := by exact_mod_cast hc
    have h2 : 1 ≤ M * fordPhi z := by
      have hn : 1 ≤ Real.log z ^ (2 - fordDelta) :=
        Real.one_le_rpow hl1.le (by linarith [fordDelta_lt_one])
      have hd : Real.log (Real.log z) ^ ((3 : ℝ) / 2) ≤ M :=
        Real.rpow_le_rpow hll.le
          (Real.log_le_log (by linarith) (Real.log_le_log (by linarith) hzz)) (by norm_num)
      have hd0 : 0 < Real.log (Real.log z) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hll _
      unfold fordPhi
      rw [mul_div_assoc', le_div_iff₀ hd0]
      nlinarith
    have h3 : K₁ * fordPhi z₀ * 1 ≤ K₁ * fordPhi z₀ * (M * fordPhi z) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 0 ≤ K₁ * fordPhi z := by positivity
    calc _ ≤ K₁ * fordPhi z₀ := h1
      _ ≤ _ := by linarith

/-- The threshold for one `n ≥ e^{b₀ U}`, for any test `Q` that holds when the density is at
most `ε/2` and fails when it exceeds `ε`. -/
theorem threshold_core_at {c C ℓ0 ε a b0 U : ℝ}
    (hD : ∀ n y : ℕ, 0 < n → 0 < y → ℓ0 ≤ Real.log (windowScale n y) →
      c * densityOrder (windowScale n y) ≤ worstDensity n y ∧
      worstDensity n y ≤ C * densityOrder (windowScale n y))
    (hc : 0 < c) (hC : 0 < C) (hℓ0 : 1 < ℓ0) (ha0 : 0 < a) (ha1 : a ≤ 1) (hb01 : 1 ≤ b0)
    (haU : ℓ0 + 1 ≤ a * U)
    (hup : C * Fl (b0 * U) ≤ ε / 2) (hlow : ε < c * Fl (a * U))
    {n : ℕ} (hn0 : 0 < n) (hnU : Real.exp (b0 * U) ≤ n) {Q : ℕ → Prop}
    (hQ : ∀ y, worstDensity n y ≤ ε / 2 → Q y) (hQ' : ∀ y, ε < worstDensity n y → ¬ Q y) :
    ∃ Y : ℕ, IsLeast {t : ℕ | 0 < t ∧ ∀ y : ℕ, t ≤ y → Q y} Y ∧
      a * U ≤ Real.log ((Y : ℝ) / (n : ℝ)) ∧
      Real.log ((Y : ℝ) / (n : ℝ)) ≤ (b0 + 1) * U := by
  classical
  have hU0 : 0 < U := by
    by_contra h
    have : a * U ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0.le (le_of_not_gt h)
    linarith
  have hU1 : ℓ0 + 1 ≤ U := le_trans haU (by nlinarith)
  have hbU : ℓ0 + 1 ≤ b0 * U := le_trans hU1 (by nlinarith)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnℓ : Real.exp ℓ0 ≤ n := (Real.exp_le_exp.2 (by linarith)).trans hnU
  have ht0 : 0 < ⌈(n : ℝ) * Real.exp (b0 * U)⌉₊ ∧
      ∀ y : ℕ, ⌈(n : ℝ) * Real.exp (b0 * U)⌉₊ ≤ y → Q y := by
    refine ⟨Nat.ceil_pos.2 (by positivity), fun y hy => hQ y ?_⟩
    exact worst_le_of_long hD hC (by linarith) (by linarith) hup hn0 hnU
      ((Nat.le_ceil _).trans (by exact_mod_cast hy))
  have hex : ∃ t : ℕ, 0 < t ∧ ∀ y : ℕ, t ≤ y → Q y := ⟨_, ht0⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun t ht => Nat.find_min' hex ht⟩, ?_, ?_⟩
  · have hfail := eps_lt_worst hD hc hℓ0 haU hlow hn0 hnℓ
    have hlt : ⌊(n : ℝ) * Real.exp (a * U)⌋₊ < Nat.find hex := by
      by_contra hc'
      exact hQ' _ hfail ((Nat.find_spec hex).2 _ (le_of_not_gt hc'))
    have hYR : (n : ℝ) * Real.exp (a * U) < (Nat.find hex : ℝ) := (Nat.floor_lt' (by omega)).1 hlt
    have hratio : Real.exp (a * U) < (Nat.find hex : ℝ) / n := by
      rw [lt_div_iff₀ hnR]; linarith
    rw [Real.le_log_iff_exp_le (lt_trans (Real.exp_pos _) hratio)]
    exact hratio.le
  · have hY0 : 0 < Nat.find hex := (Nat.find_spec hex).1
    have hYR : (Nat.find hex : ℝ) < (n : ℝ) * Real.exp (b0 * U) + 1 :=
      lt_of_le_of_lt (by exact_mod_cast Nat.find_min' hex ht0)
        (Nat.ceil_lt_add_one (by positivity))
    have hYpos : (0 : ℝ) < (Nat.find hex : ℝ) / n := by
      have : (0 : ℝ) < Nat.find hex := by exact_mod_cast hY0
      positivity
    rw [Real.log_le_iff_le_exp hYpos]
    have h2U : 2 ≤ Real.exp U := by linarith [Real.add_one_le_exp U]
    have hnE : 1 ≤ (n : ℝ) * Real.exp (b0 * U) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      have : 1 ≤ Real.exp (b0 * U) := Real.one_le_exp (by linarith)
      nlinarith
    have hexp : Real.exp ((b0 + 1) * U) = Real.exp (b0 * U) * Real.exp U := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, div_le_iff₀ hnR]
    have : (n : ℝ) * Real.exp (b0 * U) * 2 ≤ (n : ℝ) * Real.exp (b0 * U) * Real.exp U :=
      mul_le_mul_of_nonneg_left h2U (by positivity)
    nlinarith

/-- At scale `b₀ U` with `b₀ ≥ 1`, `F` is at least a fixed multiple of `ε`. -/
theorem eps_le_Fl {ε b0 : ℝ} (hε : 0 < ε) (h1 : 1 ≤ Real.log (1 / ε)) (hb01 : 1 ≤ b0) :
    ε ≤ b0 ^ fordDelta * (Real.log b0 + 1 / fordDelta) ^ ((3 : ℝ) / 2) *
      Fl (b0 * Real.exp (thrExp ε)) := by
  obtain ⟨hXL, hXu⟩ := thrExp_bounds h1
  have hδ := fordDelta_pos
  have hLpos : 0 < Real.log (1 / ε) := by linarith
  have hlb : 0 ≤ Real.log b0 := Real.log_nonneg hb01
  have hpos : 0 < Real.log b0 + thrExp ε := by linarith
  have hbδ : 0 < b0 ^ fordDelta := Real.rpow_pos_of_pos (by linarith) _
  have hG : 0 < Real.log b0 + 1 / fordDelta := by positivity
  rw [Fl_scale hε h1 (by linarith) hpos, mul_div_assoc', le_div_iff₀ (by positivity)]
  have hle : (Real.log b0 + thrExp ε) ^ ((3 : ℝ) / 2) ≤
      (Real.log b0 + 1 / fordDelta) ^ ((3 : ℝ) / 2) * Real.log (1 / ε) ^ ((3 : ℝ) / 2) := by
    rw [← Real.mul_rpow hG.le hLpos.le]
    apply Real.rpow_le_rpow hpos.le _ (by norm_num)
    have : Real.log (1 / ε) / fordDelta = 1 / fordDelta * Real.log (1 / ε) := by ring
    nlinarith
  calc ε * (b0 ^ fordDelta * (Real.log b0 + thrExp ε) ^ ((3 : ℝ) / 2))
      ≤ ε * (b0 ^ fordDelta * ((Real.log b0 + 1 / fordDelta) ^ ((3 : ℝ) / 2) *
          Real.log (1 / ε) ^ ((3 : ℝ) / 2))) := by gcongr
    _ = _ := by ring

/-- **(2) in the simultaneous range** `K F(n) ≤ ε ≤ ε₀`, assuming both inputs from Ford, for
the least threshold with `D_n(y) ≤ ε` and for the least threshold with `D_n(y) < ε`. -/
theorem log_threshold_order_uniform (hF : FordDivisorLogSum) (hL : FordCorollary2Lower) :
    ∃ a b K ε₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < K ∧ 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ, 3 ≤ n → K * densityOrder n ≤ ε →
        (∃ Y : ℕ, IsWindowThreshold n ε Y ∧
          a * logThresholdOrder ε ≤ Real.log ((Y : ℝ) / (n : ℝ)) ∧
          Real.log ((Y : ℝ) / (n : ℝ)) ≤ b * logThresholdOrder ε) ∧
        (∃ Y : ℕ, IsLeast {t : ℕ | 0 < t ∧ ∀ y : ℕ, t ≤ y → worstDensity n y < ε} Y ∧
          a * logThresholdOrder ε ≤ Real.log ((Y : ℝ) / (n : ℝ)) ∧
          Real.log ((Y : ℝ) / (n : ℝ)) ≤ b * logThresholdOrder ε) := by
  obtain ⟨c, C, H₀, hc, hC, hH₀, hb⟩ := density_bounds hF hL
  have hH₀pos : 0 < H₀ := lt_trans (Real.exp_pos 1) hH₀
  have hℓ0 : 1 < Real.log H₀ := by
    rw [Real.lt_log_iff_exp_lt hH₀pos]; exact hH₀
  set ℓ0 := Real.log H₀ with hℓ0def
  have hD : ∀ n y : ℕ, 0 < n → 0 < y → ℓ0 ≤ Real.log (windowScale n y) →
      c * densityOrder (windowScale n y) ≤ worstDensity n y ∧
      worstDensity n y ≤ C * densityOrder (windowScale n y) := by
    intro n y hn hy hℓ
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hyR : (0 : ℝ) < y := by exact_mod_cast hy
    have hH0 : 0 < windowScale n y := lt_min hnR (div_pos hyR hnR)
    obtain ⟨h1, h2, h3, -⟩ := hb n y hn hy ((Real.log_le_log_iff hH₀pos hH0).1 hℓ)
    exact ⟨h1.trans h2, h3⟩
  have hδ := fordDelta_pos
  obtain ⟨b0, hb01, hb0C⟩ : ∃ b0 : ℝ, 1 ≤ b0 ∧ 2 * C ≤ b0 ^ fordDelta := by
    refine ⟨max 1 ((2 * C) ^ (1 / fordDelta)), le_max_left _ _, ?_⟩
    calc 2 * C = ((2 * C) ^ (1 / fordDelta)) ^ fordDelta := by
          rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) (le_max_right _ _) hδ.le
  have hκ0 : 0 < c * fordDelta ^ ((3 : ℝ) / 2) / 2 := by
    have := Real.rpow_pos_of_pos hδ ((3 : ℝ) / 2); positivity
  obtain ⟨a, ha0, ha1, haκ⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      a ^ fordDelta ≤ c * fordDelta ^ ((3 : ℝ) / 2) / 2 := by
    refine ⟨min 1 ((c * fordDelta ^ ((3 : ℝ) / 2) / 2) ^ (1 / fordDelta)),
      lt_min one_pos (Real.rpow_pos_of_pos hκ0 _), min_le_left _ _, ?_⟩
    calc _ ≤ ((c * fordDelta ^ ((3 : ℝ) / 2) / 2) ^ (1 / fordDelta)) ^ fordDelta :=
          Real.rpow_le_rpow (le_of_lt (lt_min one_pos (Real.rpow_pos_of_pos hκ0 _)))
            (min_le_right _ _) hδ.le
      _ = _ := by rw [← Real.rpow_mul hκ0.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
  obtain ⟨L0, hL01, hL0a⟩ : ∃ L0 : ℝ, 1 ≤ L0 ∧ (ℓ0 + 1) / a ≤ L0 :=
    ⟨max 1 ((ℓ0 + 1) / a), le_max_left _ _, le_max_right _ _⟩
  set K0 := b0 ^ fordDelta * (Real.log b0 + 1 / fordDelta) ^ ((3 : ℝ) / 2) with hK0
  have hK0pos : 0 < K0 := by
    have hlb : 0 ≤ Real.log b0 := Real.log_nonneg hb01
    have : 0 < b0 ^ fordDelta := Real.rpow_pos_of_pos (by linarith) _
    positivity
  refine ⟨a, b0 + 1, 2 * K0, Real.exp (-L0), ha0, by linarith, by linarith, Real.exp_pos _,
    Real.exp_lt_one_iff.2 (by linarith), fun ε hε hεle n hn hKn => ?_⟩
  have hLge : L0 ≤ Real.log (1 / ε) := by
    have h := Real.log_le_log hε hεle
    rw [Real.log_exp] at h
    rw [one_div, Real.log_inv]; linarith
  have hL1 : 1 ≤ Real.log (1 / ε) := le_trans hL01 hLge
  have hLa' : ℓ0 + 1 ≤ a * Real.log (1 / ε) := by
    rw [div_le_iff₀ ha0] at hL0a; nlinarith
  obtain ⟨hXL, -⟩ := thrExp_bounds hL1
  have hUX : thrExp ε + 1 ≤ Real.exp (thrExp ε) := by linarith [Real.add_one_le_exp (thrExp ε)]
  have haU : ℓ0 + 1 ≤ a * Real.exp (thrExp ε) := by nlinarith
  have hpos : 0 < Real.log a + thrExp ε := by
    have h := Real.log_le_log (by linarith) haU
    rw [Real.log_mul ha0.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    have : 0 < Real.log (ℓ0 + 1) := Real.log_pos (by linarith)
    linarith
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hln : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  -- `K F(n) ≤ ε` forces `n ≥ e^{b₀ U}`
  have hnU : Real.exp (b0 * Real.exp (thrExp ε)) ≤ n := by
    rw [← Real.le_log_iff_exp_le (by linarith)]
    by_contra hlt
    have h1 := Fl_anti hln (le_of_not_ge hlt)
    have h2 := eps_le_Fl hε hL1 hb01
    rw [densityOrder_eq] at hKn
    have h3 := mul_le_mul_of_nonneg_left h1 hK0pos.le
    linarith
  have hup : C * Fl (b0 * Real.exp (thrExp ε)) ≤ ε / 2 := by
    have := upper_scale hε hL1 hb01 hb0C
    linarith
  have hlow := lower_scale hε hL1 hc ha0 ha1 haκ hpos
  rw [logThresholdOrder_eq hε (by linarith)]
  exact ⟨threshold_core_at hD hc hC hℓ0 ha0 ha1 hb01 haU hup hlow (by omega) hnU
      (fun y hy => by linarith) (fun y hy => not_le.2 hy),
    threshold_core_at hD hc hC hℓ0 ha0 ha1 hb01 haU hup hlow (by omega) hnU
      (fun y hy => by linarith) (fun y hy => not_lt.2 hy.le)⟩

end Erdos450DivisorWindows
