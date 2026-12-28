-- SPDX-License-Identifier: MIT
-- Deterministic reduction from the random power series proof of OpenAI Codex and Cinna Davis.
-- The imported signed Fourier series proof is by Jaaaayden using Claude Opus 5.6.
import distinct_integer_frequencies

open Filter Topology Prove2MeDvoretzkyErdosSeries

namespace Prove2MeDvoretzkyErdosSeries.MajorantProof

/-- For a decreasing positive sequence the logarithmic condition can be
tested against the index. The forward implication does not need monotonicity. -/
theorem sublog_iff (b : ℕ → ℝ) (hp : ∀ k, 0 < b k) (hm : Antitone b) :
    sublogEnergy b ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      prefixEnergy b k ≤ ε * Real.log ((k : ℝ) + 1) := by
  constructor
  · intro h ε hε
    obtain ⟨K, hK⟩ := h (ε / 2) (half_pos hε)
    have ht : Tendsto (fun k : ℕ => ε / 2 * Real.log ((k : ℝ) + 1)) atTop atTop :=
      (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_mul_atTop
          (half_pos hε)
    filter_upwards [eventually_ge_atTop K, ht.eventually (eventually_ge_atTop (prefixEnergy b K)),
      ht.eventually (eventually_ge_atTop 1)] with k hk hbase hone
    let x := (k : ℝ) + 1
    have hx : 0 < x := by unfold x; positivity
    -- A term above the cutoff 1/x bounds the whole prefix. Every smaller
    -- term adds at most 1/x to the previous bound.
    have bound : ∀ j : ℕ, K ≤ j →
        prefixEnergy b j ≤ ε / 2 * Real.log x + (j : ℝ) / x := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact hbase.trans (le_add_of_nonneg_right (by positivity))
      | succ j hj ih =>
        have hb := hp (j + 1)
        rcases le_total (1 / b (j + 1)) x with hbig | htiny
        · exact (hK (j + 1) (by omega) hb.ne').trans
            ((mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hbig)
              (half_pos hε).le).trans (le_add_of_nonneg_right (by positivity)))
        · have hmul := (le_div_iff₀ hb).mp htiny
          have hle : b (j + 1) ≤ 1 := by
            unfold x at hmul
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hb.le]
          have hsq : b (j + 1) ^ 2 ≤ 1 / x := by
            apply (le_div_iff₀ hx).mpr
            nlinarith [mul_le_mul_of_nonneg_left hmul hb.le]
          rw [prefixEnergy, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_div]
          unfold prefixEnergy at ih
          linarith
    have htail : (k : ℝ) / x ≤ 1 := by
      apply (div_le_iff₀ hx).mpr
      unfold x
      linarith
    change 1 ≤ ε / 2 * Real.log x at hone
    change prefixEnergy b k ≤ ε * Real.log x
    linarith [bound k hk]
  · intro h ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.1
      ((h (1 / 2) (by norm_num)).and (h (ε / 4) (by positivity)))
    refine ⟨K, fun k hk _ => ?_⟩
    obtain ⟨hhalf, hsmall⟩ := hK k hk
    have hlast : ((k : ℝ) + 1) * b k ^ 2 ≤ prefixEnergy b k := by
      calc
        _ = ∑ _j ∈ Finset.range (k + 1), b k ^ 2 := by simp
        _ ≤ prefixEnergy b k := by
          apply Finset.sum_le_sum
          intro j hj
          exact pow_le_pow_left₀ (hp k).le (hm (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) _
    -- log (x b²) ≤ x b² ≤ (log x)/2 gives log x ≤ 4 log (1/b).
    have hlog := (Real.log_le_self (by positivity)).trans (hlast.trans hhalf)
    rw [Real.log_mul (by positivity) (pow_ne_zero 2 (hp k).ne'), Real.log_pow,
      Nat.cast_ofNat] at hlog
    have hcomp : Real.log ((k : ℝ) + 1) ≤ 4 * Real.log (1 / b k) := by
      rw [one_div, Real.log_inv]
      linarith
    linarith [mul_le_mul_of_nonneg_left hcomp hε.le]

end Prove2MeDvoretzkyErdosSeries.MajorantProof

namespace Prove2MeDvoretzkyErdosSeries.MajorantProof

/-- The extra energy at index `k`, corresponding to power `k + 1`. -/
noncomputable def weight (k : ℕ) : ℝ :=
  1 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2))

private lemma weight_log_pos (k : ℕ) : 0 < Real.log ((k : ℝ) + 2) :=
  Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])

lemma weight_pos (k : ℕ) : 0 < weight k :=
  div_pos one_pos (mul_pos (by positivity) (weight_log_pos k))

lemma weight_anti : StrictAnti weight := by
  intro i j hij
  have h : (i : ℝ) < j := by exact_mod_cast hij
  apply one_div_lt_one_div_of_lt (mul_pos (by positivity) (weight_log_pos i))
  exact (mul_lt_mul_of_pos_right (add_lt_add_left h 1) (weight_log_pos i)).trans_le
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (add_le_add_left h.le 2)) (by positivity))

private lemma weight_log_tendsto (x : ℝ) :
    Tendsto (fun k : ℕ => Real.log ((k : ℝ) + x)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ x tendsto_natCast_atTop_atTop)

lemma weight_zero : Tendsto weight atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_atTop₀
      (weight_log_tendsto 2))

private lemma log_increment_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y - Real.log x ≤ (y - x) / x := by
  rw [← Real.log_div hy.ne' hx.ne', sub_div, div_self hx.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hy hx)

/-- Apply the log increment bound twice, then telescope the resulting lower bound. -/
lemma weight_div :
    Tendsto (fun k : ℕ => ∑ j ∈ Finset.range (k + 1), weight j) atTop atTop := by
  let L (k : ℕ) := Real.log (Real.log ((k : ℝ) + 2))
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp (weight_log_tendsto 2)
  have hstep (j : ℕ) : L (j + 1) - L j ≤ weight j := by
    refine (log_increment_le (weight_log_pos j) (weight_log_pos (j + 1))).trans ?_
    rw [weight, div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (weight_log_pos j).le
    refine (log_increment_le (by positivity) (by positivity)).trans ?_
    rw [show (((j + 1 : ℕ) : ℝ) + 2) - (j + 2) = 1 by push_cast; ring]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have ht : Tendsto (fun k : ℕ => L (k + 1) - L 0) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ (hL.comp (tendsto_add_atTop_nat 1))
  refine tendsto_atTop_mono (fun k => ?_) ht
  rw [← Finset.sum_range_sub L]
  exact Finset.sum_le_sum fun j _ => hstep j

/-- Beyond a fixed prefix, the extra energy is at most an arbitrarily small
multiple of the harmonic sum. -/
lemma weight_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (∑ j ∈ Finset.range (k + 1), weight j) ≤
      ε * Real.log ((k : ℝ) + 1) := by
  have hlim : Tendsto (fun j : ℕ => 1 / Real.log ((j : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (weight_log_tendsto 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (half_pos hε)))
  let C := (∑ j ∈ Finset.range N, weight j) - ε / 2 * (harmonic N : ℝ)
  have hbound (n : ℕ) (hn : N ≤ n) :
      (∑ j ∈ Finset.range n, weight j) ≤ C + ε / 2 * (harmonic n : ℝ) := by
    induction n, hn using Nat.le_induction with
    | base => exact le_of_eq (sub_add_cancel _ _).symm
    | succ n hn ih =>
      rw [Finset.sum_range_succ, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
        Nat.cast_add_one, mul_add, ← add_assoc]
      apply add_le_add ih
      rw [weight, div_mul_eq_div_div_swap, div_eq_mul_inv _ ((n : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_right (le_of_lt (hN n hn)) (by positivity)
  filter_upwards [eventually_ge_atTop N,
    ((weight_log_tendsto 1).const_mul_atTop (half_pos hε)).eventually_ge_atTop (C + ε / 2)]
    with k hk hlarge
  have hh := harmonic_le_one_add_log (k + 1)
  rw [Nat.cast_add_one] at hh
  have h := (hbound (k + 1) (by omega)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hh (half_pos hε).le) C)
  linarith only [h, hlarge]

end Prove2MeDvoretzkyErdosSeries.MajorantProof

namespace Prove2MeDvoretzkyErdosSeries.MajorantProof

lemma energy_eq (c : ℕ → ℝ) (k : ℕ) :
    prefixEnergy (majorant c) k =
      prefixEnergy c k + ∑ j ∈ Finset.range (k + 1), weight j := by
  unfold prefixEnergy
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (add_nonneg (sq_nonneg _) (weight_pos j).le)

/-- Deterministic part of the reduction, before drawing any signs. -/
theorem majorant_bounds (c : ℕ → ℝ) (hp : ∀ k, 0 < c k) (hm : Antitone c)
    (hz : Tendsto c atTop (𝓝 0)) (hs : sublogEnergy c) :
    (∀ k, c k < majorant c k) ∧ StrictAnti (majorant c) ∧
    Tendsto (majorant c) atTop (𝓝 0) ∧
    Tendsto (prefixEnergy (majorant c)) atTop atTop ∧ sublogEnergy (majorant c) := by
  have hgt (k : ℕ) : c k < majorant c k := by
    calc
      c k = Real.sqrt (c k ^ 2) := (Real.sqrt_sq (hp k).le).symm
      _ < majorant c k := Real.sqrt_lt_sqrt (sq_nonneg _)
        (lt_add_of_pos_right _ (weight_pos k))
  have hanti : StrictAnti (majorant c) := by
    intro i j hij
    apply Real.sqrt_lt_sqrt (add_nonneg (sq_nonneg _) (weight_pos j).le)
    exact add_lt_add_of_le_of_lt (pow_le_pow_left₀ (hp j).le (hm hij.le) 2) (weight_anti hij)
  refine ⟨hgt, hanti, ?_, ?_, ?_⟩
  · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_zero] using!
      ((hz.pow 2).add weight_zero).sqrt
  · refine tendsto_atTop_mono (fun k => ?_) weight_div
    rw [energy_eq]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => sq_nonneg (c i))
  · apply (sublog_iff _ (fun k => (hp k).trans (hgt k)) hanti.antitone).2
    intro ε hε
    filter_upwards [(sublog_iff c hp hm).1 hs (ε / 2) (half_pos hε),
      weight_small (ε / 2) (half_pos hε)] with k hc hw
    rw [energy_eq]
    linarith

/-- Specialize the distinct-frequency theorem to positive real coefficients
and exponents 1, 2, …, keeping the original fair product measure. -/
lemma power_fibers (b : ℕ → ℝ) (hp : ∀ k, 0 < b k)
    (hz : Tendsto b atTop (𝓝 0)) (hd : Tendsto (prefixEnergy b) atTop atTop)
    (hs : sublogEnergy b) :
    ∀ᵐ ω ∂fairBits, fullFibers (fun k => (b k : ℂ)) positivePowers ω := by
  have hinj : Function.Injective positivePowers := by
    intro i j h
    unfold positivePowers at h
    omega
  have hnorm : (fun k => ‖(b k : ℂ)‖) = b := by
    funext k
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp k)]
  apply distinct_integer_frequencies _ _ hinj
  · simpa only [Complex.ofReal_zero] using! (Complex.continuous_ofReal.tendsto 0).comp hz
  · rwa [hnorm]
  · rwa [hnorm]

end Prove2MeDvoretzkyErdosSeries.MajorantProof

open Prove2MeDvoretzkyErdosSeries.MajorantProof

theorem Prove2MeDvoretzkyErdosSeries.explicit_majorant
    (c : ℕ → ℝ) (hpos : ∀ k, 0 < c k) (hmono : Antitone c)
    (hzero : Tendsto c atTop (𝓝 0)) (hsmall : sublogEnergy c) :
    (∀ k, c k < majorant c k) ∧ StrictAnti (majorant c) ∧
    Tendsto (majorant c) atTop (𝓝 0) ∧
    Tendsto (prefixEnergy (majorant c)) atTop atTop ∧
    (∀ᵐ ω ∂fairBits,
      fullFibers (fun k => (majorant c k : ℂ)) positivePowers ω ∧
      (Tendsto (prefixEnergy c) atTop atTop →
        fullFibers (fun k => (c k : ℂ)) positivePowers ω)) := by
  obtain ⟨hgt, ha, hz, hd, hs⟩ := majorant_bounds c hpos hmono hzero hsmall
  refine ⟨hgt, ha, hz, hd, ?_⟩
  have hm := power_fibers _ (fun k => (hpos k).trans (hgt k)) hz hd hs
  by_cases h : Tendsto (prefixEnergy c) atTop atTop
  · filter_upwards [hm, power_fibers c hpos hzero h hsmall] with ω hω hc
    exact ⟨hω, fun _ => hc⟩
  · filter_upwards [hm] with ω hω
    exact ⟨hω, fun hc => (h hc).elim⟩
