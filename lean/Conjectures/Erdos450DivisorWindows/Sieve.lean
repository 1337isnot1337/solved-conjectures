import Conjectures.Erdos301Density.Sieve
import Conjectures.Erdos301Density.Mertens

/-!
# The uniform rough-number sieve

`rough_count_le` is input 1 of the written proof: an interval of length `M ≥ z^100` contains
`O(M / log z)` integers without prime factors at most `z`, with an absolute constant.  It is
deduced from the elementary Brun-type upper-bound sieve `Erdos301Density.sieve_upper` and the
bound `∏_{p ≤ z} (1 - 1/p) ≤ e / log z` (`dprod_le`).
-/

namespace Erdos450DivisorWindows

open Erdos301Density Finset

theorem log_succ_le_harm (N : ℕ) : Real.log (N + 1) ≤ ∑ m ∈ Finset.Icc 1 N, 1 / (m : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : (0 : ℝ) < N + 1 := by positivity
    have h2 : Real.log ((N + 1 + 1 : ℕ) : ℝ) - Real.log (N + 1) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by positivity) h1.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      push_cast
      field_simp
      ring
    push_cast at h2 ⊢
    linarith

theorem dprod_pos (z : ℕ) : 0 < dprod z := by
  unfold dprod
  apply Finset.prod_pos
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
  have : (1 : ℝ) / p ≤ 1 / 2 := by gcongr
  linarith

/-- `∏_{p ≤ z} (1 - 1/p) ≤ e / log z`. -/
theorem dprod_le {z : ℕ} (hz : 2 ≤ z) : dprod z ≤ Real.exp 1 / Real.log z := by
  have hz' : (1 : ℝ) < z := by exact_mod_cast hz
  have hL : 0 < Real.log z := Real.log_pos hz'
  set σ : ℝ := 1 + 1 / Real.log z with hσ
  have hσ1 : 1 < σ := by have : 0 < 1 / Real.log z := by positivity
                         linarith
  have hF : ∀ b ∈ Finset.Icc 1 z, b ∈ Nat.factoredNumbers (Finset.range (z + 1)) := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    rw [Nat.mem_factoredNumbers]
    refine ⟨by omega, fun p hp => ?_⟩
    have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hp)
    rw [Finset.mem_range]; omega
  have h1 := sum_factored_rpow_le (Finset.range (z + 1)) hσ1 (Finset.Icc 1 z) hF
  -- lower bound for the left side
  have h2 : ∀ b ∈ Finset.Icc 1 z, (1 / Real.exp 1) * (1 / (b : ℝ)) ≤ (b : ℝ) ^ (-σ) := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hbz : Real.log b ≤ Real.log z := Real.log_le_log hb0 (by exact_mod_cast hb.2)
    have hb1 : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb.1)
    rw [Real.rpow_neg hb0.le, hσ, Real.rpow_add hb0, Real.rpow_one, Real.rpow_def_of_pos hb0]
    have he : Real.exp (Real.log b * (1 / Real.log z)) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.2
      rw [mul_one_div, div_le_one hL]; exact hbz
    rw [div_mul_div_comm, one_mul, one_div, mul_comm (Real.exp 1)]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left he hb0.le)
  have h3 : ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      (dprod z)⁻¹ := by
    unfold dprod
    rw [← Finset.prod_inv_distrib, Nat.primesLE_eq_filter_range]
    apply Finset.prod_le_prod₀
    · intro p hp
      have hp2 := (Finset.mem_filter.1 hp).2.two_le
      have hp' : (1 : ℝ) < p := by exact_mod_cast hp2
      have : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp' (by linarith)
      exact inv_nonneg.2 (by linarith)
    · intro p hp
      have hp2 := (Finset.mem_filter.1 hp).2.two_le
      have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      have hle : (p : ℝ) ^ (-σ) ≤ 1 / p := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hp' (by linarith)
      have h2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      have : (1 : ℝ) / p ≤ 1 / 2 := by gcongr
      exact inv_anti₀ (by linarith) (by linarith)
  have h4 := log_succ_le_harm z
  have h5 : Real.log z ≤ Real.log (z + 1) := Real.log_le_log (by positivity) (by linarith)
  have key : (1 / Real.exp 1) * Real.log z ≤ (dprod z)⁻¹ := by
    calc (1 / Real.exp 1) * Real.log z
        ≤ (1 / Real.exp 1) * ∑ m ∈ Finset.Icc 1 z, 1 / (m : ℝ) := by gcongr; linarith
      _ = ∑ m ∈ Finset.Icc 1 z, (1 / Real.exp 1) * (1 / (m : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ ∑ b ∈ Finset.Icc 1 z, (b : ℝ) ^ (-σ) := Finset.sum_le_sum h2
      _ ≤ _ := h1.trans h3
  have hd := dprod_pos z
  rw [le_inv_comm₀ (by positivity) hd] at key
  calc dprod z ≤ (1 / Real.exp 1 * Real.log z)⁻¹ := key
    _ = Real.exp 1 / Real.log z := by field_simp

/-- **Uniform rough-number sieve.** -/
theorem rough_count_le : ∃ Cr : ℝ, 0 < Cr ∧ ∀ z : ℕ, 2 ≤ z → ∀ u v : ℕ, u + z ^ 100 ≤ v →
    (((Finset.Ioc u v).filter (rough z)).card : ℝ) ≤ Cr * ((v : ℝ) - u) / Real.log z := by
  set E : ℝ := Real.exp (Real.exp 16 / ((23 : ℕ) + 1)) with hE
  refine ⟨Real.exp 1 * E + 1, by positivity, fun z hz u v huv => ?_⟩
  have hz' : (1 : ℝ) < z := by exact_mod_cast hz
  have hL : 0 < Real.log z := Real.log_pos hz'
  have h := sieve_upper z 23 u v (by omega) (by omega)
  have hvu : (z : ℝ) ^ 100 ≤ (v : ℝ) - u := by
    have : ((u + z ^ 100 : ℕ) : ℝ) ≤ v := by exact_mod_cast huv
    push_cast at this; linarith
  have hd := dprod_le hz
  have hd0 := (dprod_pos z).le
  have hvu0 : 0 ≤ (v : ℝ) - u := le_trans (by positivity) hvu
  have h1 : ((v : ℝ) - u) * (dprod z * E) ≤ ((v : ℝ) - u) * (Real.exp 1 * E) / Real.log z := by
    have hE0 : 0 ≤ E := by positivity
    calc ((v : ℝ) - u) * (dprod z * E) ≤ ((v : ℝ) - u) * (Real.exp 1 / Real.log z * E) := by
          gcongr
      _ = _ := by ring
  have hlog : Real.log z ≤ (z : ℝ) ^ 4 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < z)
    have : (z : ℝ) ≤ (z : ℝ) ^ 4 := by
      calc (z : ℝ) = (z : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (z : ℝ) ^ 4 := pow_le_pow_right₀ hz'.le (by norm_num)
    linarith
  have h2 : (z : ℝ) ^ (4 * 23 + 4) ≤ ((v : ℝ) - u) / Real.log z := by
    rw [le_div_iff₀ hL]
    calc (z : ℝ) ^ (4 * 23 + 4) * Real.log z ≤ (z : ℝ) ^ 96 * (z : ℝ) ^ 4 := by
          norm_num; gcongr
      _ = (z : ℝ) ^ 100 := by rw [← pow_add]
      _ ≤ _ := hvu
  calc (((Finset.Ioc u v).filter (rough z)).card : ℝ)
      ≤ ((v : ℝ) - u) * (dprod z * E) + (z : ℝ) ^ (4 * 23 + 4) := h
    _ ≤ ((v : ℝ) - u) * (Real.exp 1 * E) / Real.log z + ((v : ℝ) - u) / Real.log z := by
        gcongr
    _ = (Real.exp 1 * E + 1) * ((v : ℝ) - u) / Real.log z := by ring

/-- Reciprocal sums of rough integers over a dyadic window `[R, 2R]`. -/
theorem window_sum_le : ∃ Cw : ℝ, 0 < Cw ∧ ∀ z : ℕ, 2 ≤ z → ∀ R : ℝ, 2 * (z : ℝ) ^ 100 ≤ R →
    ∀ S : Finset ℕ, (∀ D ∈ S, rough z D ∧ R ≤ D ∧ (D : ℝ) ≤ 2 * R) →
      ∑ D ∈ S, 1 / (D : ℝ) ≤ Cw / Real.log z := by
  obtain ⟨Cr, hCr, hrc⟩ := rough_count_le
  refine ⟨2 * Cr, by positivity, fun z hz R hR S hS => ?_⟩
  have hz' : (1 : ℝ) < z := by exact_mod_cast hz
  have hL : 0 < Real.log z := Real.log_pos hz'
  have hz100 : (1 : ℝ) ≤ (z : ℝ) ^ 100 := one_le_pow₀ hz'.le
  have hR0 : 0 < R := by linarith
  set u := ⌈R⌉₊ - 1 with hu
  set v := ⌊2 * R⌋₊ with hv
  have hc1 : 1 ≤ ⌈R⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hcu : (u : ℝ) = ⌈R⌉₊ - 1 := by rw [hu, Nat.cast_sub hc1, Nat.cast_one]
  have hceil : (⌈R⌉₊ : ℝ) < R + 1 := Nat.ceil_lt_add_one hR0.le
  have hceil' : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  have hfloor : 2 * R - 1 < (v : ℝ) := Nat.sub_one_lt_floor _
  have hfloor' : (v : ℝ) ≤ 2 * R := Nat.floor_le (by linarith)
  have huv : u + z ^ 100 ≤ v := by
    have : ((u + z ^ 100 : ℕ) : ℝ) < v + 1 := by push_cast; linarith
    exact_mod_cast (show u + z ^ 100 < v + 1 by exact_mod_cast this) |> Nat.lt_succ_iff.1
  have hsub : S ⊆ (Finset.Ioc u v).filter (rough z) := by
    intro D hD
    obtain ⟨hr, h1, h2⟩ := hS D hD
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, Nat.le_floor h2⟩, hr⟩
    have : ⌈R⌉₊ ≤ D := Nat.ceil_le.2 h1
    omega
  have hcard := hrc z hz u v huv
  have hlen : (v : ℝ) - u ≤ 2 * R := by rw [hcu]; linarith
  calc ∑ D ∈ S, 1 / (D : ℝ) ≤ ∑ _D ∈ S, 1 / R := by
        apply Finset.sum_le_sum
        intro D hD
        exact one_div_le_one_div_of_le hR0 (hS D hD).2.1
    _ = S.card / R := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (((Finset.Ioc u v).filter (rough z)).card : ℝ) / R := by
        gcongr
    _ ≤ (Cr * ((v : ℝ) - u) / Real.log z) / R := by gcongr
    _ ≤ (Cr * (2 * R) / Real.log z) / R := by gcongr
    _ = 2 * Cr / Real.log z := by field_simp

/-- At most `y/Q + 1` multiples of `Q` in `(u, u+y]`. -/
theorem card_multiples_le (u y Q : ℕ) (hQ : 0 < Q) :
    (((Finset.Ioc u (u + y)).filter (Q ∣ ·)).card : ℝ) ≤ (y : ℝ) / Q + 1 := by
  have h := card_Ioc_dvd_near u (u + y) Q (by omega) hQ
  rw [abs_le] at h
  push_cast at h
  have : ((u : ℝ) + y - u) = y := by ring
  rw [this] at h
  linarith [h.2]

end Erdos450DivisorWindows
