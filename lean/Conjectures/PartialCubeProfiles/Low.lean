import Conjectures.PartialCubeProfiles.Blocks

/-! # Scanning disjoint blocks at dyadic horizons -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

/-- The length of a block. -/
noncomputable def len (d : ℕ) (τ r : ℝ) : ℕ := ⌈τ * r ^ d⌉₊ + 1

lemma exp_scale (k : ℕ) : Real.exp (k * Real.log 2) = 2 ^ k := by
  rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]

lemma s_tendsto : Tendsto (fun k : ℕ => (k : ℝ) * Real.log 2) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two)

omit [NeZero d] in
/-- Blocks are short in comparison with every exponential. -/
lemma len_small (hd : 3 ≤ d) {τ : ℝ} (hτ : 0 ≤ τ) (C : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ k : ℕ in atTop, C * (len d τ (dy d k) : ℝ) ≤ Real.exp (γ * (k * Real.log 2)) := by
  have h1 : Tendsto (fun s : ℝ => |C| * (τ + 2) * (s ^ d * Real.exp (-(γ * s)))) atTop (𝓝 0) := by
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp (tendsto_id.const_mul_atTop hγ)
    have h3 := h2.const_mul (|C| * (τ + 2) * (γ ^ d)⁻¹)
    rw [mul_zero] at h3
    refine h3.congr fun s => ?_
    simp only [Function.comp, id, mul_pow]; field_simp
  filter_upwards [s_tendsto.eventually (h1.eventually_le_const zero_lt_one), s_tendsto.eventually_ge_atTop 1] with k h2 h3
  set s := (k : ℝ) * Real.log 2
  have hr : dy d k ≤ s := scl_le hd h3
  have hr0 : 0 ≤ dy d k := scl_nonneg (by linarith)
  have h4 : (len d τ (dy d k) : ℝ) ≤ (τ + 2) * s ^ d := by
    have h5 := (Nat.ceil_lt_add_one (a := τ * dy d k ^ d) (by positivity)).le
    have h6 : dy d k ^ d ≤ s ^ d := pow_le_pow_left₀ hr0 hr d
    have h7 : 1 ≤ s ^ d := one_le_pow₀ h3
    rw [len]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left h6 hτ]
  have h5 : |C| * (τ + 2) * s ^ d ≤ Real.exp (γ * s) := by
    have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (γ * s)).le
    have e : |C| * (τ + 2) * (s ^ d * Real.exp (-(γ * s))) * Real.exp (γ * s) = |C| * (τ + 2) * s ^ d := by
      rw [mul_assoc, mul_assoc (s ^ d), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [e, one_mul] at this; exact this
  calc _ ≤ |C| * (len d τ (dy d k) : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg _)
    _ ≤ |C| * ((τ + 2) * s ^ d) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; exact h5

omit [NeZero d] in
lemma summable_exp {δ : ℝ} (hδ : 0 < δ) (C : ℝ) : Summable fun k : ℕ => C * Real.exp (-(δ * (k * Real.log 2))) := by
  have h1 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2 := (Real.summable_exp_nat_mul_iff (a := -(δ * Real.log 2))).2 (by nlinarith)
  refine (h2.mul_left C).congr fun k => ?_
  congr 2; ring

/-- **Scanning.** An event of probability `n^{-θ}`, `θ < 1`, of a block of length of the order of `r^d` occurs before time `n`
in a block with few other visits near its start. -/
theorem scan_low (hd : 3 ≤ d) {θ τ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hτ : 0 < τ) (A : ℝ → Set (Steps d)) (hA : ∀ r, Dep (len d τ r) (· ∈ A r))
    (hp : ∀ᶠ r : ℝ in atTop, Real.exp (-(θ * r ^ (d - 2))) ≤ Pr (A r)) {H η : ℝ} (hH : 1 ≤ H) (hη : 0 < η) :
    ∀ᵐ ω ∂(W d), ∀ᶠ k : ℕ in atTop, ∃ t, 1 ≤ t ∧ t + len d τ (dy d k) ≤ 2 ^ k ∧ shift t ω ∈ A (dy d k) ∧
      ¬ PastBad (dy d k) H η t ω ∧ ¬ FutBad (dy d k) H η (len d τ (dy d k)) (shift t ω) := by
  obtain ⟨c, hc, hq⟩ := quiet (d := d) hd hH hη
  set δ := min (c / 2) ((1 - θ) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by linarith)
  have hδc : δ ≤ c / 2 := min_le_left _ _
  have hδθ : δ ≤ (1 - θ) / 2 := min_le_right _ _
  let M : ℕ → ℕ := fun k => ⌈Real.exp (δ * (k * Real.log 2)) / Pr (A (dy d k))⌉₊
  let E : ℕ → Set (Steps d) := fun k => {ω | ¬ ∃ m < M k, shift (len d τ (dy d k) + m * len d τ (dy d k)) ω ∈ A (dy d k) ∧
    ¬ PastBad (dy d k) H η (len d τ (dy d k) + m * len d τ (dy d k)) ω ∧
    ¬ FutBad (dy d k) H η (len d τ (dy d k)) (shift (len d τ (dy d k) + m * len d τ (dy d k)) ω)}
  have hdy := dy_tendsto hd
  have hsum : Summable fun k => Pr (E k) := by
    refine (summable_exp hδ0 9).of_norm_bounded_eventually_nat ?_
    filter_upwards [hdy.eventually hp, hdy.eventually hq, hdy.eventually_gt_atTop 0, s_tendsto.eventually_gt_atTop 0] with k h1 h2 h3 h4
    set s := (k : ℝ) * Real.log 2 with hs
    have hrs : dy d k ^ (d - 2) = s := scl_pow hd h4.le
    rw [hrs] at h1 h2
    set p := Pr (A (dy d k))
    have hp0 : 0 < p := (Real.exp_pos _).trans_le h1
    have hp1 : p ≤ 1 := Pr_le_one _
    have hM1 : Real.exp (δ * s) ≤ p * M k := by
      have := Nat.le_ceil (Real.exp (δ * s) / p)
      rw [div_le_iff₀ hp0] at this; exact this.trans (mul_comm _ _).le
    have hM2 : M k * p ≤ Real.exp (δ * s) + 1 := by
      have := (Nat.ceil_lt_add_one (a := Real.exp (δ * s) / p) (by positivity)).le
      calc _ ≤ (Real.exp (δ * s) / p + 1) * p := mul_le_mul_of_nonneg_right this hp0.le
        _ = Real.exp (δ * s) + p := by field_simp
        _ ≤ _ := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (Pr_nonneg _)]
    refine (one_good (hA _) h3 h2 _ _).trans ?_
    have hexp1 : 1 ≤ Real.exp (δ * s) := Real.one_le_exp (by positivity)
    have g1 : Real.exp (-(p * M k)) ≤ Real.exp (-(δ * s)) := Real.exp_le_exp.2 (by linarith [Real.add_one_le_exp (δ * s)])
    have g2 : 2 * (M k * p * (2 * Real.exp (-(c * s)))) ≤ 8 * Real.exp (-(δ * s)) := by
      calc _ ≤ 2 * ((2 * Real.exp (δ * s)) * (2 * Real.exp (-(c * s)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by norm_num)
        _ = 8 * (Real.exp (δ * s) * Real.exp (-(c * s))) := by ring
        _ ≤ _ := by rw [← Real.exp_add]; gcongr; nlinarith
    linarith
  have hlen := len_small hd hτ.le 3 (γ := (1 - θ) / 2) (by linarith)
  filter_upwards [bc hsum] with ω hω
  filter_upwards [hω, hlen, hdy.eventually hp, hdy.eventually_gt_atTop 0, s_tendsto.eventually_gt_atTop 0] with k h1 h2 h3 h4 h5
  simp only [E, mem_ofPred_eq, not_not] at h1
  obtain ⟨m, hm, a1, a2, a3⟩ := h1
  set L := len d τ (dy d k) with hL
  set s := (k : ℝ) * Real.log 2 with hs
  have hrs : dy d k ^ (d - 2) = s := scl_pow hd h5.le
  rw [hrs] at h3
  have hL1 : 1 ≤ L := by rw [hL, len]; omega
  refine ⟨L + m * L, le_add_right hL1, ?_, a1, a2, a3⟩
  have hp0 : 0 < Pr (A (dy d k)) := (Real.exp_pos _).trans_le h3
  have g1 : (M k : ℝ) ≤ Real.exp ((δ + θ) * s) + 1 := by
    refine (Nat.ceil_lt_add_one (a := Real.exp (δ * s) / Pr (A (dy d k))) (by positivity)).le.trans ?_
    have : Real.exp (δ * s) / Pr (A (dy d k)) ≤ Real.exp ((δ + θ) * s) := by
      rw [div_le_iff₀ hp0]
      calc Real.exp (δ * s) ≤ Real.exp ((δ + θ) * s) * Real.exp (-(θ * s)) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    linarith
  have g2 : Real.exp ((δ + θ) * s) ≤ Real.exp ((1 + θ) / 2 * s) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) h5.le)
  have g3 : 1 ≤ Real.exp ((1 + θ) / 2 * s) := Real.one_le_exp (by positivity)
  have g4 : ((M k : ℝ) + 1) * L ≤ 2 ^ k := by
    calc _ ≤ (3 * Real.exp ((1 + θ) / 2 * s)) * L := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = Real.exp ((1 + θ) / 2 * s) * (3 * L) := by ring
      _ ≤ Real.exp ((1 + θ) / 2 * s) * Real.exp ((1 - θ) / 2 * s) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = 2 ^ k := by rw [← Real.exp_add, ← exp_scale]; congr 1; ring
  have g5 : (M k + 1) * L ≤ 2 ^ k := by exact_mod_cast g4
  calc L + m * L + L = (m + 1 + 1) * L := by ring
    _ ≤ (M k + 1) * L := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := g5

end PartialCubeProfiles
