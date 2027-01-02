import Conjectures.Erdos295UnitFractionLength.Exact
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-!
# Heights of reciprocal sums (for display (10))

* `den_sub_dvd_lcm`: the denominator of `s(B) - s(B')` divides the lcm of `B △ B'`.
* `log_lcm_Ioc_le`: the lcm of `m` consecutive integers ending at `b` has logarithm at most
  `m log(e b/m) + (log 4 + 4) m` (binomial estimate and Chebyshev's bound
  `Chebyshev.psi_le_const_mul_self` from Mathlib).
* `log_lcm_interval_le`: the same, bounded by `v log(K/v) + (log 4 + 5) v` for `m ≤ v ≤ K`,
  `e b ≤ K`.
-/

namespace Erdos295UnitFractionLength

open Finset Real

lemma den_dvd_of_mul_eq {q : ℚ} {L : ℕ} (hL : 0 < L) {z : ℤ} (hz : q * L = z) :
    q.den ∣ L := by
  have hq : q = Rat.divInt z L := by
    rw [Rat.divInt_eq_div, ← hz]; push_cast
    field_simp
  have h := Rat.den_dvd z L
  rw [← hq] at h
  exact_mod_cast h

lemma recip_mul_eq_int {L : ℕ} :
    ∀ S : Finset ℕ, (∀ b ∈ S, 0 < b ∧ b ∣ L) → ∃ z : ℤ, recip S * L = z := by
  intro S hS
  refine ⟨((∑ b ∈ S, L / b : ℕ) : ℤ), ?_⟩
  unfold recip
  rw [sum_mul, Int.cast_natCast, Nat.cast_sum]
  apply sum_congr rfl
  intro b hb
  obtain ⟨hb0, hbL⟩ := hS b hb
  rw [Nat.cast_div hbL (by exact_mod_cast hb0.ne')]
  field_simp

/-- The denominator of `s(B) - s(B')` divides the lcm of the symmetric difference. -/
theorem den_sub_dvd_lcm {B B' : Finset ℕ} (hB : ∀ b ∈ B, 0 < b) (hB' : ∀ b ∈ B', 0 < b) :
    (recip B - recip B').den ∣ (B \ B' ∪ B' \ B).lcm id := by
  set U := B \ B' ∪ B' \ B with hU
  have hpos : ∀ b ∈ U, 0 < b := by
    intro b hb
    rcases mem_union.1 hb with h | h
    · exact hB b (mem_sdiff.1 h).1
    · exact hB' b (mem_sdiff.1 h).1
  have hL : 0 < U.lcm id := by
    rcases Nat.eq_zero_or_pos (U.lcm id) with h | h
    · obtain ⟨x, hx, hx0⟩ := (Finset.lcm_eq_zero_iff).1 h
      exact absurd hx0 (hpos x hx).ne'
    · exact h
  have hdiff : recip B - recip B' = recip (B \ B') - recip (B' \ B) := by
    unfold recip; rw [Finset.sum_sdiff_sub_sum_sdiff]
  obtain ⟨z1, hz1⟩ := recip_mul_eq_int (L := U.lcm id) (B \ B') fun b hb =>
    ⟨hB b (mem_sdiff.1 hb).1, Finset.dvd_lcm (f := id) (mem_union_left _ hb)⟩
  obtain ⟨z2, hz2⟩ := recip_mul_eq_int (L := U.lcm id) (B' \ B) fun b hb =>
    ⟨hB' b (mem_sdiff.1 hb).1, Finset.dvd_lcm (f := id) (mem_union_right _ hb)⟩
  apply den_dvd_of_mul_eq hL (z := z1 - z2)
  rw [hdiff, sub_mul, hz1, hz2]; push_cast; ring

lemma log_le_log_of_dvd {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · rw [ha, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast Nat.le_of_dvd hb h)

/-- `log C(b, m) ≤ m log(e b/m)`. -/
lemma log_choose_le {m b : ℕ} (hm : 0 < m) (hmb : m ≤ b) :
    Real.log (b.choose m) ≤ m * Real.log (Real.exp 1 * b / m) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hc : (0 : ℝ) < b.choose m := by exact_mod_cast Nat.choose_pos hmb
  · have h1 : ((b.choose m : ℕ) : ℝ) ≤ (b : ℝ) ^ m / m.factorial := Nat.choose_le_pow_div (α := ℝ) m b
    have h2 : (m : ℝ) ^ m / m.factorial ≤ Real.exp m := Real.pow_div_factorial_le_exp _ hmR.le m
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have h3 : (b : ℝ) ^ m / m.factorial ≤ (Real.exp 1 * b / m) ^ m := by
      rw [div_pow, mul_pow, Real.exp_one_pow, div_le_div_iff₀ hf (by positivity)]
      rw [div_le_iff₀ hf] at h2
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (b : ℝ) ^ m)
      nlinarith
    calc Real.log (b.choose m) ≤ Real.log ((Real.exp 1 * b / m) ^ m) :=
          Real.log_le_log hc (h1.trans h3)
      _ = m * Real.log (Real.exp 1 * b / m) := by rw [Real.log_pow]

/-- **The lcm of an interval.** `log lcm(b-m+1, …, b) ≤ m log(e b/m) + (log 4 + 4) m`. -/
theorem log_lcm_Ioc_le {m b : ℕ} (hmb : m ≤ b) :
    Real.log (((Ioc (b - m) b).lcm id : ℕ) : ℝ) ≤
      m * Real.log (Real.exp 1 * b / m) + (Real.log 4 + 4) * m := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hdvd := lcm_Ioc_dvd hmb
  have hc : 0 < b.choose m := Nat.choose_pos hmb
  have hU : 0 < (Icc 1 m).lcm id := Nat.lcmUpto_pos m
  have h1 := log_le_log_of_dvd (Nat.mul_pos hc hU) hdvd
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hc.ne') (by exact_mod_cast hU.ne')] at h1
  have h2 := log_choose_le hm hmb
  have h3 : Real.log ((Icc 1 m).lcm id : ℕ) ≤ (Real.log 4 + 4) * m := by
    have := Chebyshev.psi_le_const_mul_self (x := (m : ℝ)) (Nat.cast_nonneg m)
    rw [Chebyshev.psi_eq_log_lcmUpto] at this
    exact this
  linarith

/-- `u log(K/u) ≤ u log(K/v) + (v - u)` for `0 < u`, `0 < v`, `0 < K`. -/
lemma mul_log_div_le {u v K : ℝ} (hu : 0 < u) (hv : 0 < v) (hK : 0 < K) :
    u * Real.log (K / u) ≤ u * Real.log (K / v) + (v - u) := by
  have e : K / u = (K / v) * (v / u) := by field_simp
  rw [e, Real.log_mul (by positivity) (by positivity), mul_add]
  have h := Real.log_le_sub_one_of_pos (x := v / u) (by positivity)
  have h2 : u * Real.log (v / u) ≤ u * (v / u - 1) := mul_le_mul_of_nonneg_left h hu.le
  have e2 : u * (v / u - 1) = v - u := by field_simp
  linarith

/-- The lcm of `m ≤ v` consecutive integers ending at `b`, with `e b ≤ K` and `v ≤ K`, has
logarithm at most `v log(K/v) + (log 4 + 5) v`. -/
theorem log_lcm_interval_le {m b : ℕ} {v K : ℝ} (hmb : m ≤ b) (hm : (m : ℝ) ≤ v) (hv : 0 < v)
    (hvK : v ≤ K) (hbK : Real.exp 1 * b ≤ K) :
    Real.log (((Ioc (b - m) b).lcm id : ℕ) : ℝ) ≤ v * Real.log (K / v) + (Real.log 4 + 5) * v := by
  have hK : 0 < K := lt_of_lt_of_le hv hvK
  have hlogKv : 0 ≤ Real.log (K / v) := Real.log_nonneg (by rw [le_div_iff₀ hv]; linarith)
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h := log_lcm_Ioc_le hmb
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] at h
    have : 0 ≤ v * Real.log (K / v) := mul_nonneg hv.le hlogKv
    nlinarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have h1 : (m : ℝ) * Real.log (Real.exp 1 * b / m) ≤ m * Real.log (K / m) := by
    apply mul_le_mul_of_nonneg_left _ hmR.le
    rcases Nat.eq_zero_or_pos b with hb | hb
    · omega
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hbK hmR.le)
  have h2 := mul_log_div_le hmR hv hK
  have h3 : (m : ℝ) * Real.log (K / v) ≤ v * Real.log (K / v) :=
    mul_le_mul_of_nonneg_right hm hlogKv
  have h4 : (Real.log 4 + 4) * m ≤ (Real.log 4 + 4) * v :=
    mul_le_mul_of_nonneg_left hm (by linarith)
  linarith

end Erdos295UnitFractionLength
