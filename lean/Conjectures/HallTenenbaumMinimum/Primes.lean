import Conjectures.Erdos301Density.Mertens
import Conjectures.Erdos450DivisorWindows.Sieve
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hall–Tenenbaum minimum: prime sums

The Mertens estimates in the form needed here, for the primes `p` with `P < p ≤ Y`:
the reciprocal sum is `log log Y + O_P(1)`, the sum of `log p / p` is at most `2 log Y`, and
`∏ (1 - k / p)` is comparable to `exp (- k ∑ 1 / p)`. They are deduced from the elementary
product bounds in `Conjectures.Erdos301Density.Mertens`.
-/

namespace HallTenenbaumMinimum

open Finset
open Erdos301Density (dprod prod_inv_le sum_log_div_le group_sum_le)

/-- The primes `p` with `P < p ≤ Y`. -/
noncomputable def pool (P : ℕ) (Y : ℝ) : Finset ℕ := (Nat.primesLE ⌊Y⌋₊).filter (P < ·)

theorem mem_pool {P p : ℕ} {Y : ℝ} (hY : 0 ≤ Y) :
    p ∈ pool P Y ↔ p.Prime ∧ P < p ∧ (p : ℝ) ≤ Y := by
  simp only [pool, mem_filter, Nat.mem_primesLE, Nat.le_floor_iff hY]; tauto

theorem sum_inv_sq_le {P : ℕ} (hP : 1 ≤ P) (S : Finset ℕ) (hS : ∀ n ∈ S, P < n) :
    ∑ n ∈ S, 1 / (n : ℝ) ^ 2 ≤ 1 / (P : ℝ) := by
  have hsub : S ⊆ Ioc P (S.sup id + P) := by
    intro n hn
    have := le_sup (f := id) hn
    simp only [id, mem_Ioc] at *
    exact ⟨hS n hn, by omega⟩
  calc ∑ n ∈ S, 1 / (n : ℝ) ^ 2 ≤ ∑ n ∈ Ioc P (S.sup id + P), 1 / (n : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ n ∈ Ioc P (S.sup id + P), ((n : ℝ) ^ 2)⁻¹ := by simp_rw [one_div]
    _ ≤ (P : ℝ)⁻¹ - ((S.sup id + P : ℕ) : ℝ)⁻¹ :=
        sum_Ioc_inv_sq_le_sub (by omega) (by omega)
    _ ≤ 1 / P := by
        have : (0 : ℝ) ≤ ((S.sup id + P : ℕ) : ℝ)⁻¹ := by positivity
        rw [one_div]; linarith

theorem exp_neg_le_one_sub {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    Real.exp (-t - t ^ 2) ≤ 1 - t := by
  have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t + t ^ 2 by positivity)
  have h3 : Real.exp (-t - t ^ 2) * Real.exp (t + t ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-t - t ^ 2)
  have h5 : 1 ≤ (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) := by
    have h8 : 2 * t ≤ (1 - t) * (1 + t) ^ 2 := by nlinarith [mul_nonneg h0 (sq_nonneg t)]
    have h9 := mul_le_mul_of_nonneg_left h8 (sq_nonneg t)
    nlinarith
  have h6 : (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) ≤ (1 - t) * Real.exp (t + t ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h7 : 1 ≤ (1 - t) * Real.exp (t + t ^ 2) := h5.trans h6
  nlinarith

theorem sum_inv_primes_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
    Real.log (Real.log N) - C ≤ ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) ∧
    ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) ≤ Real.log (Real.log N) + C := by
  refine ⟨4 + Real.log 3, by have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num); linarith,
    fun N hN => ?_⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN'
  have hlog0 : 0 < Real.log N := by linarith
  have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  have hp : ∀ p ∈ Nat.primesLE N, (0 : ℝ) ≤ 1 / p ∧ 1 / (p : ℝ) ≤ 1 / 2 := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    exact ⟨by positivity, by gcongr⟩
  constructor
  · have h1 := Erdos450DivisorWindows.dprod_le hN
    have h2 : Real.exp (-(∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) - 1) ≤ dprod N := by
      calc _ ≤ Real.exp (∑ p ∈ Nat.primesLE N, (-(1 / (p : ℝ)) - (1 / (p : ℝ)) ^ 2)) := by
            apply Real.exp_le_exp.2
            rw [sum_sub_distrib, sum_neg_distrib]
            have := sum_inv_sq_le le_rfl (Nat.primesLE N)
              (fun p hp => (Nat.prime_of_mem_primesLE hp).one_lt)
            simp_rw [div_pow, one_pow]
            simp only [Nat.cast_one, div_one] at this
            linarith
        _ = ∏ p ∈ Nat.primesLE N, Real.exp (-(1 / (p : ℝ)) - (1 / (p : ℝ)) ^ 2) := Real.exp_sum _ _
        _ ≤ _ := prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
            (fun p h => exp_neg_le_one_sub (hp p h).1 (hp p h).2)
    have h4 := h2.trans h1
    have h5 : Real.exp 1 / Real.log N = Real.exp (1 - Real.log (Real.log N)) := by
      rw [Real.exp_sub, Real.exp_log hlog0]
    rw [h5, Real.exp_le_exp] at h4
    linarith
  · have h1 := prod_inv_le N hN
    have h2 : Real.exp (∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) ≤
        ∏ p ∈ Nat.primesLE N, (1 - 1 / (p : ℝ))⁻¹ := by
      rw [Real.exp_sum]
      apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      intro p h
      have h6 := Real.one_sub_le_exp_neg (1 / (p : ℝ))
      rw [Real.exp_neg] at h6
      exact (le_inv_comm₀ (by linarith [(hp p h).2]) (Real.exp_pos _)).1 h6
    have h4 : Real.exp (∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) ≤
        Real.exp (Real.log (Real.log N) + (4 + Real.log 3)) := by
      refine h2.trans (h1.trans ?_)
      rw [Real.exp_add, Real.exp_add, Real.exp_log hlog0, Real.exp_log (by norm_num)]
      have := Real.exp_pos 4
      nlinarith
    exact Real.exp_le_exp.1 h4

theorem log_floor_bounds {Y : ℝ} (hY : 4 ≤ Y) :
    Real.log (Real.log Y) - 1 ≤ Real.log (Real.log (⌊Y⌋₊ : ℝ)) ∧
    Real.log (Real.log (⌊Y⌋₊ : ℝ)) ≤ Real.log (Real.log Y) ∧ 2 ≤ ⌊Y⌋₊ := by
  have hf : 4 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY)
  have hf' : (4 : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast hf
  have h1 : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have h2 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlf : Real.log 4 ≤ Real.log (⌊Y⌋₊ : ℝ) := Real.log_le_log (by norm_num) hf'
  have h3 : Real.log Y ≤ 2 * Real.log (⌊Y⌋₊ : ℝ) := by
    rw [show 2 * Real.log (⌊Y⌋₊ : ℝ) = Real.log ((⌊Y⌋₊ : ℝ) ^ 2) by
      rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by linarith)
    nlinarith
  have hY0 : 0 < Real.log Y := Real.log_pos (by linarith)
  refine ⟨?_, Real.log_le_log (by linarith) (Real.log_le_log (by linarith) h1), by omega⟩
  have h5 := Real.log_le_log hY0 h3
  rw [Real.log_mul (by norm_num) (by linarith)] at h5
  linarith [Real.log_two_lt_d9]

/-- Mertens' estimate for the primes in `(P, Y]`. -/
theorem sum_inv_pool_bounds (P : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 4 ≤ Y →
    Real.log (Real.log Y) - C ≤ ∑ p ∈ pool P Y, 1 / (p : ℝ) ∧
    ∑ p ∈ pool P Y, 1 / (p : ℝ) ≤ Real.log (Real.log Y) + C := by
  obtain ⟨C, hC, h⟩ := sum_inv_primes_bounds
  refine ⟨C + 1 + (P + 1), by positivity, fun Y hY => ?_⟩
  obtain ⟨h1, h2, h3⟩ := log_floor_bounds hY
  obtain ⟨h4, h5⟩ := h _ h3
  have hle : ∑ p ∈ pool P Y, 1 / (p : ℝ) ≤ ∑ p ∈ Nat.primesLE ⌊Y⌋₊, 1 / (p : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hge : ∑ p ∈ Nat.primesLE ⌊Y⌋₊, 1 / (p : ℝ) ≤ ∑ p ∈ pool P Y, 1 / (p : ℝ) + (P + 1) := by
    rw [← sum_filter_add_sum_filter_not (Nat.primesLE ⌊Y⌋₊) (P < ·)]
    have : ∑ p ∈ (Nat.primesLE ⌊Y⌋₊).filter (¬ P < ·), 1 / (p : ℝ) ≤ P + 1 := by
      calc _ ≤ ∑ _p ∈ (Nat.primesLE ⌊Y⌋₊).filter (¬ P < ·), (1 : ℝ) := by
            apply sum_le_sum
            intro p hp
            have : (1 : ℝ) ≤ p := by
              exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1).one_lt.le
            rw [div_le_one (by linarith)]; exact this
        _ ≤ ∑ _p ∈ range (P + 1), (1 : ℝ) := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro p hp
              have := (mem_filter.1 hp).2
              exact mem_range.2 (by omega)
            · intro _ _ _; norm_num
        _ = P + 1 := by simp
    unfold pool; linarith
  constructor <;> linarith

/-- The avoidance product is comparable to `exp (- k ∑ 1 / p)`. -/
theorem avoid_bounds {k P : ℕ} (hP : 1 ≤ P) (hk : 2 * k ≤ P) (S : Finset ℕ)
    (hS : ∀ p ∈ S, P < p) :
    Real.exp (-(k * ∑ p ∈ S, 1 / (p : ℝ)) - k ^ 2) ≤ ∏ p ∈ S, (1 - (k : ℝ) / p) ∧
    ∏ p ∈ S, (1 - (k : ℝ) / p) ≤ Real.exp (-(k * ∑ p ∈ S, 1 / (p : ℝ))) := by
  have hp : ∀ p ∈ S, 0 ≤ (k : ℝ) / p ∧ (k : ℝ) / p ≤ 1 / 2 := by
    intro p h
    have h1 : 2 * k < p := lt_of_le_of_lt hk (hS p h)
    have h2 : (2 : ℝ) * k < p := by exact_mod_cast h1
    have hk0 : (0 : ℝ) ≤ k := by positivity
    exact ⟨by positivity, by rw [div_le_iff₀ (by linarith)]; linarith⟩
  have e1 : k * ∑ p ∈ S, 1 / (p : ℝ) = ∑ p ∈ S, (k : ℝ) / p := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  constructor
  · calc _ ≤ Real.exp (∑ p ∈ S, (-((k : ℝ) / p) - ((k : ℝ) / p) ^ 2)) := by
          apply Real.exp_le_exp.2
          rw [sum_sub_distrib, sum_neg_distrib, e1]
          have h1 := sum_inv_sq_le hP S hS
          have h2 : ∑ p ∈ S, ((k : ℝ) / p) ^ 2 = k ^ 2 * ∑ p ∈ S, 1 / (p : ℝ) ^ 2 := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by rw [div_pow]; ring
          have h3 : (1 : ℝ) / P ≤ 1 := by
            rw [div_le_one (by exact_mod_cast hP)]; exact_mod_cast hP
          have h4 : (k : ℝ) ^ 2 * ∑ p ∈ S, 1 / (p : ℝ) ^ 2 ≤ k ^ 2 * 1 := by
            have := h1.trans h3; gcongr
          rw [h2]; linarith
      _ = ∏ p ∈ S, Real.exp (-((k : ℝ) / p) - ((k : ℝ) / p) ^ 2) := Real.exp_sum _ _
      _ ≤ _ := prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
          (fun p h => exp_neg_le_one_sub (hp p h).1 (hp p h).2)
  · rw [e1, ← sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod₀ (fun p h => by linarith [(hp p h).2])
      (fun p _ => Real.one_sub_le_exp_neg _)

theorem sum_log_pool_le (P : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ p ∈ pool P Y, Real.log p / p ≤ 2 * Real.log Y := by
  have hf : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY)
  calc _ ≤ ∑ p ∈ Nat.primesLE ⌊Y⌋₊, Real.log p / p :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ 2 * Real.log (⌊Y⌋₊ : ℝ) := sum_log_div_le _
    _ ≤ _ := by
        have := Real.log_le_log (by exact_mod_cast hf) (Nat.floor_le (show 0 ≤ Y by linarith))
        linarith

/-- The primes in `(Y, Y ^ 2]` have bounded reciprocal sum. -/
theorem sum_inv_square_window_le {Y : ℝ} (hY : 2 ≤ Y) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ Y < p ∧ (p : ℝ) ≤ Y ^ 2) : ∑ p ∈ S, 1 / (p : ℝ) ≤ 4 := by
  have h2 : 2 ≤ ⌊Y ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith)
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    (group_sum_le _ h2)
  intro p hp
  obtain ⟨h3, h4, h5⟩ := hS p hp
  rw [mem_filter, Nat.mem_primesLE]
  refine ⟨⟨Nat.le_floor h5, h3⟩, ?_⟩
  have h6 : (⌊Y ^ 2⌋₊ : ℝ) ≤ Y ^ 2 := Nat.floor_le (by positivity)
  have h7 : (⌊Y ^ 2⌋₊ : ℝ) < (p : ℝ) ^ 2 := by nlinarith
  exact_mod_cast h7

end HallTenenbaumMinimum
