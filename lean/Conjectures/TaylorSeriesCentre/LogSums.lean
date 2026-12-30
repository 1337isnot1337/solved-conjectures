import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Logarithmic sums

Estimates for the coefficients of a stage. The weight `b / (1 + b)^(n+1)` with `b = P e^{-σ}` is
concentrated near `σ = log n`, and its integral over all `σ` is `1 / n`. So a slowly varying
amplitude can be frozen at `σ = log n`, and sums over `n` become logarithmic means.
-/

namespace TaylorSeriesCentre

open MeasureTheory ComplexConjugate Filter Topology
open scoped Real

noncomputable section

/-- The weight of the coefficient `n` at the height `σ`. -/
def weight (P : ℝ) (n : ℕ) (σ : ℝ) : ℝ :=
  P * Real.exp (-σ) / (1 + P * Real.exp (-σ)) ^ (n + 1)

lemma continuous_weight {P : ℝ} (hP : 0 < P) (n : ℕ) : Continuous (weight P n) := by
  unfold weight
  refine Continuous.div (by fun_prop) (by fun_prop) fun σ => ?_
  positivity

lemma weight_nonneg {P : ℝ} (hP : 0 < P) (n : ℕ) (σ : ℝ) : 0 ≤ weight P n σ := by
  unfold weight; positivity

lemma integral_weight {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 1 ≤ n) (s S : ℝ) :
    ∫ σ in s..S, weight P n σ =
      (1 / n) * (((1 + P * Real.exp (-S)) ^ n)⁻¹ - ((1 + P * Real.exp (-s)) ^ n)⁻¹) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hd : ∀ σ ∈ Set.uIcc s S, HasDerivAt
      (fun σ => (1 / n : ℝ) * ((1 + P * Real.exp (-σ)) ^ n)⁻¹) (weight P n σ) σ := by
    intro σ _
    have h0 : (1 + P * Real.exp (-σ)) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun σ => 1 + P * Real.exp (-σ)) (P * (Real.exp (-σ) * -1)) σ :=
      (((hasDerivAt_neg σ).exp).const_mul P).const_add 1
    have h2 := ((h1.fun_pow n).fun_inv (pow_ne_zero n h0)).const_mul (1 / n : ℝ)
    convert h2 using 1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [weight, Nat.add_sub_cancel]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_weight hP n).intervalIntegrable _ _)]
  ring

lemma quadratic_le_pow {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    1 + (n + 1) * b + n * (n + 1) / 2 * b ^ 2 ≤ (1 + b) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc _ ≤ (1 + (n + 1) * b + n * (n + 1) / 2 * b ^ 2) * (1 + b) := by
          push_cast
          nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
            (by positivity : (0 : ℝ) ≤ n + 1)) (pow_nonneg hb 3)]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith)

lemma two_mul_abs_le (t : ℝ) : 2 * |t| ≤ Real.exp t + Real.exp (-t) := by
  wlog h : 0 ≤ t generalizing t
  · have := this (-t) (by linarith)
    rwa [abs_neg, neg_neg, add_comm] at this
  rw [abs_of_nonneg h]
  have h1 := Real.quadratic_le_exp_of_nonneg h
  have h2 := Real.exp_pos (-t)
  nlinarith [sq_nonneg (t - 1)]

/-- The weight has a bounded logarithmic moment. -/
lemma integral_weight_log {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 1 ≤ n) {s S : ℝ} (hsS : s ≤ S) :
    ∫ σ in s..S, |σ - Real.log n| * weight P n σ ≤ (2 * π + |Real.log P|) / n := by
  have hn0 : (0 : ℝ) < n := by positivity
  set L := Real.log (n * P) with hL
  have hLe : L = Real.log n + Real.log P := Real.log_mul hn0.ne' hP.ne'
  set u : ℝ → ℝ := fun σ => Real.exp ((L - σ) / 2) with hu
  have hu2 : ∀ σ, u σ ^ 2 = n * (P * Real.exp (-σ)) := by
    intro σ
    simp only [hu]
    rw [← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * ((L - σ) / 2) = L + -σ := by push_cast; ring
    rw [this, Real.exp_add, hL, Real.exp_log (by positivity)]
    ring
  have hupos : ∀ σ, 0 < u σ := fun σ => Real.exp_pos _
  have hptw : ∀ σ, |σ - Real.log n| * weight P n σ ≤
      (1 / n) * (2 * (u σ / (1 + u σ ^ 2))) + |Real.log P| * weight P n σ := by
    intro σ
    have h1 : |σ - Real.log n| ≤ |L - σ| + |Real.log P| := by
      have : σ - Real.log n = -(L - σ) + Real.log P := by rw [hLe]; ring
      rw [this]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    have h2 : |L - σ| ≤ u σ + (u σ)⁻¹ := by
      have := two_mul_abs_le ((L - σ) / 2)
      rw [abs_div, abs_two, Real.exp_neg] at this
      simp only [hu]; linarith
    have h3 : |L - σ| * weight P n σ ≤ (1 / n) * (2 * (u σ / (1 + u σ ^ 2))) := by
      set b := P * Real.exp (-σ) with hb
      have hb0 : 0 < b := by positivity
      have hw : weight P n σ = (1 / n) * (u σ ^ 2 / (1 + b) ^ (n + 1)) := by
        rw [weight, hu2, ← hb]; field_simp
      have h4 : (1 + u σ ^ 2) ^ 2 / 2 ≤ (1 + b) ^ (n + 1) := by
        refine le_trans ?_ (quadratic_le_pow hb0.le n)
        rw [hu2, ← hb]
        nlinarith [mul_pos hn0 (sq_nonneg b |>.lt_of_ne' (by positivity))]
      have hup := hupos σ
      calc |L - σ| * weight P n σ
          ≤ (u σ + (u σ)⁻¹) * ((1 / n) * (u σ ^ 2 / ((1 + u σ ^ 2) ^ 2 / 2))) := by
            rw [hw]; gcongr
        _ = _ := by field_simp; ring
    calc |σ - Real.log n| * weight P n σ ≤ (|L - σ| + |Real.log P|) * weight P n σ :=
          mul_le_mul_of_nonneg_right h1 (weight_nonneg hP n σ)
      _ ≤ _ := by rw [add_mul]; linarith
  have hd : ∀ σ ∈ Set.uIcc s S, HasDerivAt (fun σ => -2 * Real.arctan (u σ))
      (u σ / (1 + u σ ^ 2)) σ := by
    intro σ _
    have h1 : HasDerivAt u (u σ * (-1 / 2)) σ :=
      (((hasDerivAt_id σ).const_sub L).div_const 2).exp
    convert (h1.arctan).const_mul (-2) using 1
    ring
  have hcu : Continuous fun σ => u σ / (1 + u σ ^ 2) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun σ => ?_
    positivity
  have hcw := continuous_weight hP n
  have i1 : ∫ σ in s..S, u σ / (1 + u σ ^ 2) ≤ π := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcu.intervalIntegrable _ _)]
    have a1 := Real.arctan_lt_pi_div_two (u s)
    have a2 := Real.arctan_pos.2 (hupos S)
    linarith
  have i2 : ∫ σ in s..S, weight P n σ ≤ 1 / n := by
    rw [integral_weight hP hn]
    refine mul_le_of_le_one_right (by positivity) ?_
    have a1 : ((1 + P * Real.exp (-S)) ^ n)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [mul_pos hP (Real.exp_pos (-S))]))
    have a2 : 0 ≤ ((1 + P * Real.exp (-s)) ^ n)⁻¹ := by positivity
    linarith
  calc ∫ σ in s..S, |σ - Real.log n| * weight P n σ
      ≤ ∫ σ in s..S, ((1 / n) * (2 * (u σ / (1 + u σ ^ 2))) + |Real.log P| * weight P n σ) := by
        refine intervalIntegral.integral_mono_on hsS ?_ ?_ fun σ _ => hptw σ
        · exact (Continuous.mul (by fun_prop) hcw).intervalIntegrable _ _
        · exact (Continuous.add (by fun_prop) (by fun_prop)).intervalIntegrable _ _
    _ = (1 / n) * (2 * ∫ σ in s..S, u σ / (1 + u σ ^ 2)) +
          |Real.log P| * ∫ σ in s..S, weight P n σ := by
        rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
    _ ≤ (1 / n) * (2 * π) + |Real.log P| * (1 / n) := by gcongr
    _ = _ := by ring

/-! ### Sums over `n` -/

lemma sum_inv_sq_le (N : ℕ) : ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
  have h : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 : 1 / ((N : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      push_cast
      linarith
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
    fun _ _ _ => by positivity).trans ((h N).trans ?_)
  linarith [(by positivity : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1))]

lemma sum_inv_eq (N : ℕ) : ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) = (harmonic N : ℝ) := by
  simp [harmonic]

/-- A bounded Lipschitz function. -/
def Tame (g : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ (∀ t, ‖g t‖ ≤ C) ∧ ∀ t t', ‖g t - g t'‖ ≤ C * |t - t'|

lemma Tame.mul {f g : ℝ → ℂ} (hf : Tame f) (hg : Tame g) : Tame fun t => f t * g t := by
  obtain ⟨C, hC, h1, h2⟩ := hf
  obtain ⟨D, hD, h3, h4⟩ := hg
  refine ⟨2 * (C * D), by positivity, fun t => ?_, fun t t' => ?_⟩
  · rw [norm_mul]
    calc _ ≤ C * D := by gcongr; exacts [h1 t, h3 t]
      _ ≤ _ := by linarith [mul_nonneg hC hD]
  · have e : f t * g t - f t' * g t' = f t * (g t - g t') + (f t - f t') * g t' := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc _ ≤ C * (D * |t - t'|) + C * |t - t'| * D := by
          gcongr; exacts [h1 t, h4 t t', h2 t t', h3 t']
      _ = _ := by ring

lemma Tame.conj {f : ℝ → ℂ} (hf : Tame f) : Tame fun t => conj (f t) := by
  obtain ⟨C, hC, h1, h2⟩ := hf
  exact ⟨C, hC, fun t => by rw [Complex.norm_conj]; exact h1 t,
    fun t t' => by rw [← map_sub, Complex.norm_conj]; exact h2 t t'⟩

lemma Tame.continuous {f : ℝ → ℂ} (hf : Tame f) : Continuous f := by
  obtain ⟨C, hC, h1, h2⟩ := hf
  have : LipschitzWith ⟨C, hC⟩ f := LipschitzWith.of_dist_le_mul fun t t' => by
    rw [dist_eq_norm, Real.dist_eq]; exact h2 t t'
  exact this.continuous

/-- The point at which the amplitude is frozen. -/
def frz (ω s : ℝ) (n : ℕ) : ℝ := ω * (Real.log n - s)

/-- The amplitude can be frozen at `σ = log n`. -/
lemma sum_freeze_le {P : ℝ} (hP : 0 < P) {v : ℝ → ℂ} (hv : Tame v) {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∀ N : ℕ, (N : ℝ) ≤ Real.exp (s + 1 / ω) →
      ∑ n ∈ Finset.range N, ‖ω * (∫ σ in s..s + 1 / ω, v (ω * (σ - s)) * weight P (n + 1) σ) -
        ω / (n + 1) * v (frz ω s (n + 1))‖ ≤ C * ω := by
  obtain ⟨K, hK, h1, h2⟩ := id hv
  have hvc := hv.continuous
  set M := 2 * π + |Real.log P| with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨K * M * (2 + s) + K * (P + 2 * (Real.exp s / P)), by positivity, fun ω hω hω1 N hN => ?_⟩
  set S := s + 1 / ω with hS
  have hsS : s ≤ S := by rw [hS]; linarith [one_div_pos.2 hω]
  have hterm : ∀ n : ℕ, ‖ω * (∫ σ in s..S, v (ω * (σ - s)) * weight P (n + 1) σ) -
        ω / (n + 1) * v (frz ω s (n + 1))‖ ≤ K * M * ω ^ 2 * (1 / ((n : ℝ) + 1)) +
        ω * K * (P * Real.exp (-S) + Real.exp s / P * (1 / ((n : ℝ) + 1) ^ 2)) := by
    intro n
    set m := n + 1 with hm
    have hm1 : 1 ≤ m := by omega
    have hmc : ((n : ℝ) + 1) = m := by rw [hm]; push_cast; ring
    have hmc' : ((n : ℂ) + 1) = m := by rw [hm]; push_cast; ring
    have hm0 : (0 : ℝ) < m := by positivity
    have hcw := continuous_weight hP m
    have hcw' : Continuous fun σ => (weight P m σ : ℂ) := Complex.continuous_ofReal.comp hcw
    have e : ω * (∫ σ in s..S, v (ω * (σ - s)) * weight P m σ) - ω / m * v (frz ω s m) =
        ω * (∫ σ in s..S, (v (ω * (σ - s)) - v (frz ω s m)) * weight P m σ) +
          ω * v (frz ω s m) * ((∫ σ in s..S, weight P m σ : ℝ) - 1 / m : ℝ) := by
      have : ∫ σ in s..S, (v (ω * (σ - s)) - v (frz ω s m)) * weight P m σ =
          (∫ σ in s..S, v (ω * (σ - s)) * weight P m σ) -
            v (frz ω s m) * ((∫ σ in s..S, weight P m σ : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub]
        · exact intervalIntegral.integral_congr fun σ _ => by ring
        · exact (by fun_prop : Continuous _).intervalIntegrable _ _
        · exact (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [this]; push_cast; ring
    rw [hmc, hmc', e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hω.le]
      have g1 : ‖∫ σ in s..S, (v (ω * (σ - s)) - v (frz ω s m)) * weight P m σ‖ ≤
          ∫ σ in s..S, K * ω * (|σ - Real.log m| * weight P m σ) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hsS (Eventually.of_forall fun σ _ => ?_)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg hP m σ)]
        have := h2 (ω * (σ - s)) (frz ω s m)
        have e2 : ω * (σ - s) - frz ω s m = ω * (σ - Real.log m) := by rw [frz]; ring
        rw [e2, abs_mul, abs_of_pos hω] at this
        calc _ ≤ K * (ω * |σ - Real.log m|) * weight P m σ :=
              mul_le_mul_of_nonneg_right this (weight_nonneg hP m σ)
          _ = _ := by ring
      rw [intervalIntegral.integral_const_mul] at g1
      calc _ ≤ ω * (K * ω * (M / m)) := by
            refine mul_le_mul_of_nonneg_left (g1.trans ?_) hω.le
            exact mul_le_mul_of_nonneg_left (integral_weight_log hP hm1 hsS) (by positivity)
        _ = _ := by ring
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hω.le, Complex.norm_real,
        integral_weight hP hm1, Real.norm_eq_abs]
      have g1 : |1 / (m : ℝ) * (((1 + P * Real.exp (-S)) ^ m)⁻¹ - ((1 + P * Real.exp (-s)) ^ m)⁻¹) -
          1 / m| ≤ P * Real.exp (-S) + Real.exp s / P * (1 / (m : ℝ) ^ 2) := by
        set b := P * Real.exp (-S)
        set b' := P * Real.exp (-s) with hb'
        have hb0 : 0 < b := by positivity
        have hb0' : 0 < b' := by positivity
        have k1 : 1 - ((1 + b) ^ m)⁻¹ ≤ m * b := by
          have hq : b / (1 + b) ≤ b := div_le_self hb0.le (by linarith)
          have hq1 : b / (1 + b) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          have k := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(b / (1 + b))) m
          have e4 : 1 + -(b / (1 + b)) = (1 + b)⁻¹ := by field_simp; ring
          rw [e4, inv_pow] at k
          have := mul_le_mul_of_nonneg_left hq hm0.le
          linarith
        have k2 : ((1 + b') ^ m)⁻¹ ≤ 1 / (m * b') := by
          have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ b') m
          rw [← one_div]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have k3 : ((1 + b) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
        have k4 : 0 ≤ ((1 + b') ^ m)⁻¹ := by positivity
        have e3 : 1 / (m : ℝ) * (((1 + b) ^ m)⁻¹ - ((1 + b') ^ m)⁻¹) - 1 / m =
            -(1 / m * ((1 - ((1 + b) ^ m)⁻¹) + ((1 + b') ^ m)⁻¹)) := by ring
        rw [e3, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
        calc _ ≤ 1 / (m : ℝ) * (m * b + 1 / (m * b')) := by gcongr
          _ = _ := by rw [hb', Real.exp_neg]; field_simp
      have g2 := h1 (frz ω s m)
      have := (abs_nonneg _).trans g1
      gcongr
  refine (Finset.sum_le_sum fun n _ => hterm n).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_inv_eq]
  have k1 : ω * (harmonic N : ℝ) ≤ 2 + s := by
    have h3 : (harmonic N : ℝ) ≤ 1 + S := by
      rcases Nat.eq_zero_or_pos N with rfl | hN0
      · simp; linarith
      · refine (harmonic_le_one_add_log N).trans ?_
        have := (Real.log_le_iff_le_exp (by exact_mod_cast hN0)).2 hN
        linarith
    have h4 : ω * S = ω * s + 1 := by rw [hS, mul_add, mul_one_div_cancel hω.ne']
    calc ω * (harmonic N : ℝ) ≤ ω * (1 + S) := by gcongr
      _ = ω + (ω * s + 1) := by rw [mul_add, h4, mul_one]
      _ ≤ _ := by nlinarith
  have k2 : (N : ℝ) * (P * Real.exp (-S)) ≤ P := by
    have : (N : ℝ) * Real.exp (-S) ≤ 1 := by
      calc _ ≤ Real.exp S * Real.exp (-S) := by gcongr
        _ = 1 := by rw [← Real.exp_add]; simp
    calc _ = P * ((N : ℝ) * Real.exp (-S)) := by ring
      _ ≤ P * 1 := by gcongr
      _ = P := mul_one P
  have k3 := sum_inv_sq_le N
  calc _ = K * M * ω * (ω * (harmonic N : ℝ)) + ω * K * ((N : ℝ) * (P * Real.exp (-S)) +
        Real.exp s / P * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 2) := by ring
    _ ≤ K * M * ω * (2 + s) + ω * K * (P + Real.exp s / P * 2) := by gcongr
    _ = _ := by ring

/-! ### Unimodular characters -/

lemma abel_identity (b : ℕ → ℂ) (χ : ℂ) (N : ℕ) :
    (1 - χ) * ∑ n ∈ Finset.range N, b n * χ ^ n =
      b 0 - b N * χ ^ N + ∑ n ∈ Finset.range N, (b (n + 1) - b n) * χ ^ (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]; ring

/-- A logarithmic sum of a nontrivial character with a slowly varying amplitude is small. -/
lemma sum_char_le {g : ℝ → ℂ} (hg : Tame g) {χ : ℂ} (hχ : ‖χ‖ = 1) (h1 : χ ≠ 1) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∀ N : ℕ,
      ‖∑ n ∈ Finset.range N, ω / (n + 1) * (g (frz ω s (n + 1)) * χ ^ (n + 1))‖ ≤ C * ω := by
  obtain ⟨K, hK, g1, g2⟩ := hg
  have hχ1 : 0 < ‖1 - χ‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h1))
  refine ⟨6 * K / ‖1 - χ‖, by positivity, fun ω hω hω1 N => ?_⟩
  set b : ℕ → ℂ := fun n => g (frz ω s (n + 1)) / ((n : ℝ) + 1 : ℝ) with hb
  have hbn : ∀ n, ‖b n‖ ≤ K := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [hb]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn.le]
    refine (div_le_self (norm_nonneg _) ?_).trans (g1 _)
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hdiff : ∀ n, ‖b (n + 1) - b n‖ ≤ 2 * K * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    have e : b (n + 1) - b n =
        (g (frz ω s (n + 1 + 1)) - g (frz ω s (n + 1))) / ((n : ℝ) + 1 + 1 : ℝ) -
          g (frz ω s (n + 1)) * ((1 / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1 + 1)) : ℝ) : ℂ) := by
      have hn' : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hn.ne'
      have hn2' : ((n : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast hn2.ne'
      simp only [hb]; push_cast; field_simp; ring
    have e1 : ‖g (frz ω s (n + 1 + 1)) - g (frz ω s (n + 1))‖ ≤ K * (1 / ((n : ℝ) + 1)) := by
      refine (g2 _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
      have e2 : frz ω s (n + 1 + 1) - frz ω s (n + 1) =
          ω * Real.log (((n : ℝ) + 1 + 1) / ((n : ℝ) + 1)) := by
        rw [Real.log_div hn2.ne' hn.ne', frz, frz]; push_cast; ring
      have e3 : 1 ≤ ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) := by rw [le_div_iff₀ hn]; linarith
      have e4 : Real.log (((n : ℝ) + 1 + 1) / ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
        field_simp; ring
      have e5 := Real.log_nonneg e3
      rw [e2, abs_of_nonneg (by positivity)]
      nlinarith
    have e6 : 1 / ((n : ℝ) + 1 + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le hn (by linarith)
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hn2.le,
      Real.norm_of_nonneg (by positivity)]
    calc _ ≤ K * (1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) +
          K * (1 / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1))) := by
          rw [div_eq_mul_one_div]
          have := g1 (frz ω s (n + 1))
          gcongr
      _ = _ := by field_simp; ring
  have hsum : ‖(1 - χ) * ∑ n ∈ Finset.range N, b n * χ ^ n‖ ≤ 6 * K := by
    rw [abel_identity]
    have t1 : ‖∑ n ∈ Finset.range N, (b (n + 1) - b n) * χ ^ (n + 1)‖ ≤ 2 * K * 2 := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ n ∈ Finset.range N, 2 * K * (1 / ((n : ℝ) + 1) ^ 2) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [norm_mul, norm_pow, hχ, one_pow, mul_one]; exact hdiff n
        _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_inv_sq_le N) (by positivity)
    have t2 : ‖b N * χ ^ N‖ ≤ K := by
      rw [norm_mul, norm_pow, hχ, one_pow, mul_one]; exact hbn N
    have := norm_add_le (b 0 - b N * χ ^ N)
      (∑ n ∈ Finset.range N, (b (n + 1) - b n) * χ ^ (n + 1))
    have := norm_sub_le (b 0) (b N * χ ^ N)
    linarith [hbn 0]
  have e : ∑ n ∈ Finset.range N, (ω : ℂ) / (n + 1) * (g (frz ω s (n + 1)) * χ ^ (n + 1)) =
      ω * χ * ∑ n ∈ Finset.range N, b n * χ ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hb]; push_cast; ring
  rw [e, norm_mul, norm_mul, hχ, mul_one, Complex.norm_real, Real.norm_of_nonneg hω.le]
  rw [norm_mul] at hsum
  have : ‖∑ n ∈ Finset.range N, b n * χ ^ n‖ ≤ 6 * K / ‖1 - χ‖ := by
    rw [le_div_iff₀ hχ1]; linarith
  calc _ ≤ ω * (6 * K / ‖1 - χ‖) := by gcongr
    _ = _ := by ring

/-- In a logarithmic sum of finitely many characters only the trivial ones count. -/
lemma sum_chars_le {κ : Type*} [Fintype κ] {g : κ → ℝ → ℂ} (hg : ∀ k, Tame (g k)) {χ : κ → ℂ}
    (hχ : ∀ k, ‖χ k‖ = 1) (s : ℝ) [DecidablePred fun k => χ k = 1] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∀ N : ℕ,
      ‖∑ n ∈ Finset.range N, ω / (n + 1) * (∑ k, g k (frz ω s (n + 1)) * χ k ^ (n + 1) -
        ∑ k with χ k = 1, g k (frz ω s (n + 1)))‖ ≤ C * ω := by
  choose C hC h using fun k : {k // χ k ≠ 1} => sum_char_le (hg k) (hχ k) k.2 s
  refine ⟨∑ k, C k, Finset.sum_nonneg fun k _ => hC k, fun ω hω hω1 N => ?_⟩
  have e : ∀ n : ℕ, ∑ k, g k (frz ω s (n + 1)) * χ k ^ (n + 1) -
      ∑ k with χ k = 1, g k (frz ω s (n + 1)) =
      ∑ k : {k // χ k ≠ 1}, g k (frz ω s (n + 1)) * χ k ^ (n + 1) := by
    intro n
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => χ k = 1)
      (fun k => g k (frz ω s (n + 1)) * χ k ^ (n + 1))]
    have e1 : ∑ k with χ k = 1, g k (frz ω s (n + 1)) * χ k ^ (n + 1) =
        ∑ k with χ k = 1, g k (frz ω s (n + 1)) :=
      Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2, one_pow, mul_one]
    rw [e1, add_sub_cancel_left]
    exact Finset.sum_subtype _ (fun k => by simp)
      (fun k => g k (frz ω s (n + 1)) * χ k ^ (n + 1))
  simp_rw [e, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => h k ω hω hω1 N)

end

end TaylorSeriesCentre
