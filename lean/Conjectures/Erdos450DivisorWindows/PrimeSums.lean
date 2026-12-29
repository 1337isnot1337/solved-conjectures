import Conjectures.Erdos450DivisorWindows.Defs
import Conjectures.Erdos301Density.Mertens

/-!
# Prime sums with logarithmic weights

With `θ = 1 - δ`:

* `band_sum_inv_le`: over primes with `s/2 < log p ≤ s`, `∑ 1/p ≤ 4` (from Chebyshev's bound
  `∑_{p ≤ N} log p / p ≤ 2 log N`);
* `sum_logpow_le`: over primes with `log p ≤ T`, `∑ (log p)^θ / p ≤ C_A T^θ`, by halving `T`;
* `sum_logpow_loglog_le`: over primes `p ≥ 16` with `log p ≤ T`,
  `∑ (log p)^θ / (p (log log p)^{3/2}) ≤ C_B T^θ / (log T)^{3/2}` for `T > 1`, splitting at
  `log p = √T`.
-/

namespace Erdos450DivisorWindows

open Finset

/-- `θ = 1 - δ`. -/
noncomputable def theta : ℝ := 1 - fordDelta

theorem theta_pos : 0 < theta := by unfold theta; linarith [fordDelta_lt_one]

theorem theta_ge : 3 / 4 < theta := by unfold theta; linarith [fordDelta_lt_quarter]

theorem band_sum_inv_le {s : ℝ} (hs : 0 < s) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ s / 2 < Real.log p ∧ Real.log p ≤ s) :
    ∑ p ∈ S, 1 / (p : ℝ) ≤ 4 := by
  set N := ⌊Real.exp s⌋₊ with hN
  have hsub : S ⊆ Nat.primesLE N := by
    intro p hp
    obtain ⟨hpp, -, hps⟩ := hS p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [Nat.mem_primesLE]
    refine ⟨Nat.le_floor ?_, hpp⟩
    rw [← Real.exp_log hp0]
    exact Real.exp_le_exp.2 hps
  have hlogN : Real.log N ≤ s := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; exact hs.le
    · have hN0 : (0 : ℝ) < N := by exact_mod_cast h
      calc Real.log N ≤ Real.log (Real.exp s) :=
            Real.log_le_log hN0 (Nat.floor_le (Real.exp_pos s).le)
        _ = s := Real.log_exp s
  have hterm : ∀ p ∈ S, 1 / (p : ℝ) ≤ (2 / s) * (Real.log p / p) := by
    intro p hp
    obtain ⟨hpp, hlo, -⟩ := hS p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hp0, div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith
  have hnn : ∀ p ∈ Nat.primesLE N, 0 ≤ Real.log p / p := fun p _ =>
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  calc ∑ p ∈ S, 1 / (p : ℝ) ≤ ∑ p ∈ S, (2 / s) * (Real.log p / p) := Finset.sum_le_sum hterm
    _ = (2 / s) * ∑ p ∈ S, Real.log p / p := by rw [Finset.mul_sum]
    _ ≤ (2 / s) * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
        gcongr
    _ ≤ (2 / s) * (2 * Real.log N) := by gcongr; exact Erdos301Density.sum_log_div_le N
    _ ≤ (2 / s) * (2 * s) := by gcongr
    _ = 4 := by field_simp; norm_num

theorem sum_logpow_le : ∃ CA : ℝ, 0 < CA ∧ ∀ T : ℝ, 0 < T → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ Real.log p ≤ T) →
      ∑ p ∈ S, Real.log p ^ theta / p ≤ CA * T ^ theta := by
  have hr1 : ((1 : ℝ) / 2) ^ theta < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) theta_pos
  set c := 4 / (1 - ((1 : ℝ) / 2) ^ theta) with hc
  have hc0 : 0 < c := div_pos (by norm_num) (by linarith)
  have hceq : c * ((1 : ℝ) / 2) ^ theta + 4 = c := by
    rw [hc]; field_simp; ring
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : ∀ k : ℕ, ∀ T : ℝ, 0 < T → T < 2 ^ k * Real.log 2 → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ Real.log p ≤ T) → ∑ p ∈ S, Real.log p ^ theta / p ≤ c * T ^ theta := by
    intro k
    induction k with
    | zero =>
      intro T hT hTk S hS
      have hSe : S = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨hpp, hpT⟩ := hS p hp
        have : Real.log 2 ≤ Real.log p :=
          Real.log_le_log two_pos (by exact_mod_cast hpp.two_le)
        rw [pow_zero, one_mul] at hTk
        linarith
      rw [hSe, Finset.sum_empty]
      exact mul_nonneg hc0.le (Real.rpow_nonneg hT.le _)
    | succ k ih =>
      intro T hT hTk S hS
      rw [← Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => Real.log (p : ℝ) ≤ T / 2)]
      have h1 : ∑ p ∈ S.filter (fun p : ℕ => Real.log (p : ℝ) ≤ T / 2), Real.log p ^ theta / p ≤
          c * (T / 2) ^ theta := by
        apply ih (T / 2) (by positivity) (by rw [pow_succ] at hTk; linarith)
        intro p hp
        rw [Finset.mem_filter] at hp
        exact ⟨(hS p hp.1).1, hp.2⟩
      have h2 : ∑ p ∈ S.filter (fun p : ℕ => ¬ Real.log (p : ℝ) ≤ T / 2), Real.log p ^ theta / p ≤
          4 * T ^ theta := by
        have hband := band_sum_inv_le hT (S.filter (fun p : ℕ => ¬ Real.log (p : ℝ) ≤ T / 2)) (by
          intro p hp
          rw [Finset.mem_filter] at hp
          exact ⟨(hS p hp.1).1, lt_of_not_ge hp.2, (hS p hp.1).2⟩)
        calc ∑ p ∈ S.filter (fun p : ℕ => ¬ Real.log (p : ℝ) ≤ T / 2), Real.log p ^ theta / p
            ≤ ∑ p ∈ S.filter (fun p : ℕ => ¬ Real.log (p : ℝ) ≤ T / 2), T ^ theta * (1 / (p : ℝ)) := by
              apply Finset.sum_le_sum
              intro p hp
              rw [Finset.mem_filter] at hp
              rw [mul_one_div]
              apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
              exact Real.rpow_le_rpow (Real.log_natCast_nonneg p) (hS p hp.1).2 theta_pos.le
          _ = T ^ theta * ∑ p ∈ S.filter (fun p : ℕ => ¬ Real.log (p : ℝ) ≤ T / 2), 1 / (p : ℝ) := by
              rw [Finset.mul_sum]
          _ ≤ T ^ theta * 4 := by gcongr
          _ = 4 * T ^ theta := by ring
      have h3 : (T / 2) ^ theta = ((1 : ℝ) / 2) ^ theta * T ^ theta := by
        rw [← Real.mul_rpow (by norm_num) hT.le]; ring_nf
      calc _ ≤ c * (T / 2) ^ theta + 4 * T ^ theta := add_le_add h1 h2
        _ = (c * ((1 : ℝ) / 2) ^ theta + 4) * T ^ theta := by rw [h3]; ring
        _ = c * T ^ theta := by rw [hceq]
  refine ⟨c, hc0, fun T hT S hS => ?_⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (T / Real.log 2) one_lt_two
  exact key k T hT (by rwa [div_lt_iff₀ hl2] at hk) S hS

theorem log_sixteen_ge : 2.77 < Real.log 16 := by
  have h : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  rw [h]; linarith [Real.log_two_gt_d9]

theorem one_le_loglog {p : ℝ} (hp : 16 ≤ p) : 1 ≤ Real.log (Real.log p) := by
  have h16 : Real.log 16 ≤ Real.log p := Real.log_le_log (by norm_num) hp
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  rw [Real.le_log_iff_exp_le (by linarith [log_sixteen_ge])]
  linarith [log_sixteen_ge]

theorem log_rpow_le_eight {T : ℝ} (hT : 1 ≤ T) :
    Real.log T ^ ((3 : ℝ) / 2) * T ^ (theta / 2) ≤ 8 * T ^ theta := by
  have hT0 : 0 < T := by linarith
  have hl0 : 0 ≤ Real.log T := Real.log_nonneg hT
  have h1 : Real.log T ≤ 4 * T ^ ((1 : ℝ) / 4) := by
    have := Real.log_le_rpow_div hT0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    linarith
  have h2 : Real.log T ^ ((3 : ℝ) / 2) ≤ 8 * T ^ ((3 : ℝ) / 8) := by
    calc Real.log T ^ ((3 : ℝ) / 2) ≤ (4 * T ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow hl0 h1 (by norm_num)
      _ = 4 ^ ((3 : ℝ) / 2) * T ^ ((3 : ℝ) / 8) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hT0.le _), ← Real.rpow_mul hT0.le]
          norm_num
      _ = 8 * T ^ ((3 : ℝ) / 8) := by
          congr 1
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  have h3 : T ^ ((3 : ℝ) / 8) * T ^ (theta / 2) ≤ T ^ theta := by
    rw [← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith [theta_ge])
  calc Real.log T ^ ((3 : ℝ) / 2) * T ^ (theta / 2) ≤ 8 * T ^ ((3 : ℝ) / 8) * T ^ (theta / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hT0.le _)
    _ ≤ 8 * T ^ theta := by rw [mul_assoc]; gcongr

theorem sum_logpow_loglog_le : ∃ CB : ℝ, 0 < CB ∧ ∀ T : ℝ, 1 < T → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 16 ≤ p ∧ Real.log p ≤ T) →
      ∑ p ∈ S, Real.log p ^ theta / (p * Real.log (Real.log p) ^ ((3 : ℝ) / 2)) ≤
        CB * T ^ theta / Real.log T ^ ((3 : ℝ) / 2) := by
  obtain ⟨CA, hCA, hA⟩ := sum_logpow_le
  refine ⟨12 * CA, by positivity, fun T hT S hS => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlT : 0 < Real.log T := Real.log_pos hT
  have hlT32 : 0 < Real.log T ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlT _
  set R := T ^ ((1 : ℝ) / 2) with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos hT0 _
  have hRθ : R ^ theta = T ^ (theta / 2) := by
    rw [hR, ← Real.rpow_mul hT0.le]; ring_nf
  have hlogR : Real.log R = Real.log T / 2 := by
    rw [hR, Real.log_rpow hT0]; ring
  have hf : ∀ p ∈ S, 0 ≤ Real.log p ^ theta / p := fun p _ =>
    div_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg p) _) (Nat.cast_nonneg p)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => Real.log (p : ℝ) ≤ R)]
  -- the small primes
  have h1 : ∑ p ∈ S.filter (fun p : ℕ => Real.log (p : ℝ) ≤ R),
      Real.log p ^ theta / (p * Real.log (Real.log p) ^ ((3 : ℝ) / 2)) ≤
        8 * CA * T ^ theta / Real.log T ^ ((3 : ℝ) / 2) := by
    calc _ ≤ ∑ p ∈ S.filter (fun p : ℕ => Real.log (p : ℝ) ≤ R), Real.log p ^ theta / p := by
          apply Finset.sum_le_sum
          intro p hp
          rw [Finset.mem_filter] at hp
          have h16 : (16 : ℝ) ≤ p := by exact_mod_cast (hS p hp.1).2.1
          have hll : 1 ≤ Real.log (Real.log p) ^ ((3 : ℝ) / 2) :=
            Real.one_le_rpow (one_le_loglog h16) (by norm_num)
          have hp0 : (0 : ℝ) < p := by linarith
          rw [← div_div]
          exact div_le_self (div_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg p) _) hp0.le) hll
      _ ≤ CA * R ^ theta := by
          apply hA R hR0
          intro p hp
          rw [Finset.mem_filter] at hp
          exact ⟨(hS p hp.1).1, hp.2⟩
      _ = CA * T ^ (theta / 2) := by rw [hRθ]
      _ ≤ 8 * CA * T ^ theta / Real.log T ^ ((3 : ℝ) / 2) := by
          rw [le_div_iff₀ hlT32]
          have := log_rpow_le_eight hT.le
          nlinarith
  -- the large primes
  have h2 : ∑ p ∈ S.filter (fun p : ℕ => ¬ Real.log (p : ℝ) ≤ R),
      Real.log p ^ theta / (p * Real.log (Real.log p) ^ ((3 : ℝ) / 2)) ≤
        4 * CA * T ^ theta / Real.log T ^ ((3 : ℝ) / 2) := by
    have hq : ((1 : ℝ) / 4) ≤ ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2) := by
      have := Real.rpow_le_rpow_of_exponent_ge (x := (1 : ℝ) / 2) (by norm_num) (by norm_num)
        (show (3 : ℝ) / 2 ≤ 2 by norm_num)
      rw [show ((1 : ℝ) / 2) ^ (2 : ℝ) = 1 / 4 by norm_num] at this
      exact this
    calc _ ≤ ∑ p ∈ S.filter (fun p : ℕ => ¬ Real.log (p : ℝ) ≤ R),
            (4 / Real.log T ^ ((3 : ℝ) / 2)) * (Real.log p ^ theta / p) := by
          apply Finset.sum_le_sum
          intro p hp
          rw [Finset.mem_filter] at hp
          have hpR : R < Real.log p := lt_of_not_ge hp.2
          have hp0 : (0 : ℝ) < p := by exact_mod_cast (hS p hp.1).1.pos
          have hll : Real.log T / 2 < Real.log (Real.log p) := by
            rw [← hlogR]; exact Real.log_lt_log hR0 hpR
          have hll' : (1 / 4) * Real.log T ^ ((3 : ℝ) / 2) ≤
              Real.log (Real.log p) ^ ((3 : ℝ) / 2) := by
            calc (1 / 4) * Real.log T ^ ((3 : ℝ) / 2)
                ≤ ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2) * Real.log T ^ ((3 : ℝ) / 2) := by gcongr
              _ = (Real.log T / 2) ^ ((3 : ℝ) / 2) := by
                  rw [← Real.mul_rpow (by norm_num) hlT.le]; ring_nf
              _ ≤ Real.log (Real.log p) ^ ((3 : ℝ) / 2) :=
                  Real.rpow_le_rpow (by positivity) hll.le (by norm_num)
          have hnum : 0 ≤ Real.log p ^ theta := Real.rpow_nonneg (Real.log_natCast_nonneg p) _
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hp0 (lt_of_lt_of_le (by positivity) hll'))
            (by positivity)]
          calc Real.log p ^ theta * (Real.log T ^ ((3 : ℝ) / 2) * p)
              = 4 * Real.log p ^ theta * p * ((1 / 4) * Real.log T ^ ((3 : ℝ) / 2)) := by ring
            _ ≤ 4 * Real.log p ^ theta * p * Real.log (Real.log p) ^ ((3 : ℝ) / 2) := by
                gcongr
            _ = 4 * Real.log p ^ theta * (p * Real.log (Real.log p) ^ ((3 : ℝ) / 2)) := by ring
      _ = (4 / Real.log T ^ ((3 : ℝ) / 2)) *
            ∑ p ∈ S.filter (fun p : ℕ => ¬ Real.log (p : ℝ) ≤ R), Real.log p ^ theta / p := by
          rw [Finset.mul_sum]
      _ ≤ (4 / Real.log T ^ ((3 : ℝ) / 2)) * (CA * T ^ theta) := by
          gcongr
          apply hA T hT0
          intro p hp
          rw [Finset.mem_filter] at hp
          exact ⟨(hS p hp.1).1, (hS p hp.1).2.2⟩
      _ = 4 * CA * T ^ theta / Real.log T ^ ((3 : ℝ) / 2) := by ring
  calc _ ≤ 8 * CA * T ^ theta / Real.log T ^ ((3 : ℝ) / 2) +
        4 * CA * T ^ theta / Real.log T ^ ((3 : ℝ) / 2) := add_le_add h1 h2
    _ = 12 * CA * T ^ theta / Real.log T ^ ((3 : ℝ) / 2) := by ring

end Erdos450DivisorWindows
