import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Erdős 789: elementary prime-sum estimates from Chebyshev's bounds

Partial summation identities for `∑_{k < p ≤ y} log p / p` and `∑_{k < p ≤ y} 1 / p`,
deduced from the Chebyshev bounds on `θ` in Mathlib (`Chebyshev.theta_le_log4_mul_x`,
`Chebyshev.theta_ge`). No Mertens-type input is assumed.
-/

namespace Erdos789SimultaneousCongruences

open Finset Real

theorem Ioc_succ_eq (k y : ℕ) (h : k ≤ y) : Ioc k (y + 1) = insert (y + 1) (Ioc k y) := by
  ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega

/-- `θ(n) = ∑_{p ≤ n} log p`. -/
noncomputable def thetaN (n : ℕ) : ℝ := ∑ p ∈ Ioc 0 n with p.Prime, Real.log p

theorem thetaN_eq (n : ℕ) : thetaN n = Chebyshev.theta n := by
  simp [thetaN, Chebyshev.theta]

theorem thetaN_le (n : ℕ) : thetaN n ≤ Real.log 4 * n := by
  rw [thetaN_eq]; exact Chebyshev.theta_le_log4_mul_x (by positivity)

theorem thetaN_nonneg (n : ℕ) : 0 ≤ thetaN n :=
  Finset.sum_nonneg fun p hp => Real.log_nonneg (by
    have := (Finset.mem_filter.1 hp).2.one_lt; exact_mod_cast this.le)

theorem thetaN_succ (n : ℕ) :
    thetaN (n + 1) = thetaN n + if (n + 1).Prime then Real.log (n + 1) else 0 := by
  unfold thetaN
  rw [Ioc_succ_eq 0 n (Nat.zero_le _)]
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp)]; push_cast; ring
  · simp

theorem thetaN_mono {m n : ℕ} (h : m ≤ n) : thetaN m ≤ thetaN n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [thetaN_succ]; split_ifs with hp
    · have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
      linarith
    · linarith

/-- `∑_{k < p ≤ y} log p / p`. -/
noncomputable def logSum (k y : ℕ) : ℝ := ∑ p ∈ Ioc k y with p.Prime, Real.log p / p

/-- `∑_{k < p ≤ y} 1 / p`. -/
noncomputable def recSum (k y : ℕ) : ℝ := ∑ p ∈ Ioc k y with p.Prime, (1 : ℝ) / p

theorem Ioc_succ_filter (k y : ℕ) (hky : k ≤ y) (f : ℕ → ℝ) :
    ∑ p ∈ Ioc k (y + 1) with p.Prime, f p =
      (∑ p ∈ Ioc k y with p.Prime, f p) + if (y + 1).Prime then f (y + 1) else 0 := by
  rw [Ioc_succ_eq k y hky]
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp)]; ring
  · simp

/-- Partial summation identity. -/
theorem logSum_eq (k y : ℕ) (hk : 1 ≤ k) (hky : k ≤ y) :
    logSum k y = (thetaN y - thetaN k) / y +
      ∑ n ∈ Ico k y, (thetaN n - thetaN k) / ((n : ℝ) * (n + 1)) := by
  induction y, hky using Nat.le_induction with
  | base => simp [logSum]
  | succ y hy ih =>
    have hy0 : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
    unfold logSum at ih ⊢
    rw [Ioc_succ_filter k y hy, ih, Finset.sum_Ico_succ_top hy, thetaN_succ]
    push_cast
    split_ifs with hp
    · field_simp; ring
    · field_simp; ring

/-- Harmonic upper bound: `∑_{k ≤ n < y} 1/(n+1) ≤ log y - log k`. -/
theorem harmonic_le (k y : ℕ) (hk : 1 ≤ k) (hky : k ≤ y) :
    ∑ n ∈ Ico k y, (1 : ℝ) / (n + 1) ≤ Real.log y - Real.log k := by
  induction y, hky using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    rw [Finset.sum_Ico_succ_top hy]
    have hy0 : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
    have h1 : (1 : ℝ) / (y + 1) ≤ Real.log ((y : ℝ) + 1) - Real.log y := by
      rw [← Real.log_div (by positivity) hy0.ne']
      have := Real.one_sub_inv_le_log_of_pos (x := ((y : ℝ) + 1) / y) (by positivity)
      have e : 1 - (((y : ℝ) + 1) / y)⁻¹ = 1 / (y + 1) := by field_simp; ring
      linarith
    push_cast; linarith

/-- Harmonic lower bound: `∑_{a ≤ n < b} 1/(n+1) ≥ log (b+1) - log (a+1)`. -/
theorem harmonic_ge (a b : ℕ) (hab : a ≤ b) :
    Real.log ((b : ℝ) + 1) - Real.log ((a : ℝ) + 1) ≤ ∑ n ∈ Ico a b, (1 : ℝ) / (n + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb]
    have h1 : Real.log ((b : ℝ) + 1 + 1) - Real.log ((b : ℝ) + 1) ≤ 1 / ((b : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have := Real.log_le_sub_one_of_pos (x := ((b : ℝ) + 1 + 1) / (b + 1)) (by positivity)
      have e : ((b : ℝ) + 1 + 1) / (b + 1) - 1 = 1 / (b + 1) := by field_simp; ring
      linarith
    push_cast; linarith

/-- Chebyshev-type upper bound for `∑_{k<p≤y} log p / p`. -/
theorem logSum_le (k y : ℕ) (hk : 1 ≤ k) (hky : k ≤ y) :
    logSum k y ≤ Real.log 4 * (1 + (Real.log y - Real.log k)) := by
  rw [logSum_eq k y hk hky]
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h1 : (thetaN y - thetaN k) / y ≤ Real.log 4 := by
    rw [div_le_iff₀ hy0]; linarith [thetaN_le y, thetaN_nonneg k]
  have h2 : ∑ n ∈ Ico k y, (thetaN n - thetaN k) / ((n : ℝ) * (n + 1)) ≤
      ∑ n ∈ Ico k y, Real.log 4 * (1 / ((n : ℝ) + 1)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by
      exact_mod_cast (show 0 < n by have := (Finset.mem_Ico.1 hn).1; omega)
    rw [div_le_iff₀ (by positivity)]
    have : Real.log 4 * (1 / ((n : ℝ) + 1)) * (n * (n + 1)) = Real.log 4 * n := by
      field_simp
    rw [this]; linarith [thetaN_le n, thetaN_nonneg k]
  rw [← Finset.mul_sum] at h2
  have h3 := harmonic_le k y hk hky
  nlinarith


open Filter Asymptotics in
theorem sqrt_mul_log_isLittleO : (fun x : ℝ => √x * Real.log x) =o[atTop] (fun x => x) := by
  have h := isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)
  have h2 := (isBigO_refl (fun x : ℝ => √x) atTop).mul_isLittleO h
  refine h2.congr' (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num

open Filter in
/-- Chebyshev's lower bound in the form `θ(n) ≥ n/2` for all large `n`. -/
theorem thetaN_ge_half : ∃ N0 : ℕ, ∀ n ≥ N0, (n : ℝ) / 2 ≤ thetaN n := by
  have hb := sqrt_mul_log_isLittleO.bound (c := 1 / 20) (by norm_num)
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 hb
  refine ⟨max (⌈x0⌉₊) 25, fun n hn => ?_⟩
  have hn25 : (25 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hnx : x0 ≤ n := (Nat.le_ceil x0).trans (by exact_mod_cast le_of_max_le_left hn)
  have h1 := hx0 n hnx
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hsq : 1 ≤ √(n : ℝ) := by rw [Real.one_le_sqrt]; exact hn1
  have hprod : 0 ≤ √(n : ℝ) * Real.log n := mul_nonneg (by positivity) hlog
  rw [Real.norm_of_nonneg hprod, Real.norm_of_nonneg (by linarith)] at h1
  have ht := Chebyshev.theta_ge n
  rw [← thetaN_eq] at ht
  have hl1 : Real.log ((n : ℝ) + 1) ≤ 1 + √(n : ℝ) * Real.log n := by
    have : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * n) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have h3 : Real.log n ≤ √(n : ℝ) * Real.log n := le_mul_of_one_le_left hlog hsq
    linarith
  have hl2 := Real.log_two_gt_d9
  nlinarith

/-- Lower bound: for all large `k` and every `y`,
`∑_{k<p≤y} log p / p ≥ (log (y+1) - log (8k+1)) / 4`. -/
theorem logSum_ge : ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ k ≥ K0, ∀ y : ℕ,
    (Real.log ((y : ℝ) + 1) - Real.log (8 * (k : ℝ) + 1)) / 4 ≤ logSum k y := by
  obtain ⟨N0, hN0⟩ := thetaN_ge_half
  refine ⟨N0 + 1, by omega, fun k hk y => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hl4 : Real.log 4 < 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  by_cases hy : y < 8 * k
  · have h0 : Real.log ((y : ℝ) + 1) - Real.log (8 * (k : ℝ) + 1) ≤ 0 := by
      have : ((y : ℝ) + 1) ≤ 8 * k + 1 := by exact_mod_cast (by omega : y + 1 ≤ 8 * k + 1)
      linarith [Real.log_le_log (by positivity) this]
    have hpos : 0 ≤ logSum k y := Finset.sum_nonneg fun p hp => by
      have := (Finset.mem_filter.1 hp).2.one_lt
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast this.le)) (by positivity)
    linarith
  push Not at hy
  have hky : k ≤ y := by omega
  rw [logSum_eq k y hk1 hky]
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have h1 : 0 ≤ (thetaN y - thetaN k) / y := div_nonneg (by linarith [thetaN_mono hky]) hy0.le
  have hsub : Ico (8 * k) y ⊆ Ico k y := Finset.Ico_subset_Ico (by omega) le_rfl
  have h2 : ∑ n ∈ Ico (8 * k) y, (thetaN n - thetaN k) / ((n : ℝ) * (n + 1)) ≤
      ∑ n ∈ Ico k y, (thetaN n - thetaN k) / ((n : ℝ) * (n + 1)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
    have hn := (Finset.mem_Ico.1 hn).1
    exact div_nonneg (by linarith [thetaN_mono hn]) (by positivity)
  have h3 : ∑ n ∈ Ico (8 * k) y, (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1)) ≤
      ∑ n ∈ Ico (8 * k) y, (thetaN n - thetaN k) / ((n : ℝ) * (n + 1)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn8 := (Finset.mem_Ico.1 hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have htn := hN0 n (by omega)
    have htk := thetaN_le k
    have hkn : (8 : ℝ) * k ≤ n := by exact_mod_cast hn8
    rw [le_div_iff₀ (by positivity)]
    have : (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1)) * (n * (n + 1)) = n / 4 := by field_simp
    rw [this]
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith
  rw [← Finset.mul_sum] at h3
  have h4 := harmonic_ge (8 * k) y hy
  push_cast at h4
  linarith


theorem loglog_step (y : ℕ) (hy : 2 ≤ y) :
    1 / (((y : ℝ) + 1) * Real.log ((y : ℝ) + 1)) ≤
      Real.log (Real.log ((y : ℝ) + 1)) - Real.log (Real.log y) := by
  have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hly : 0 < Real.log (y : ℝ) := Real.log_pos (by linarith)
  have hly1 : Real.log (y : ℝ) < Real.log ((y : ℝ) + 1) := Real.log_lt_log (by linarith) (by linarith)
  have hd : 1 / ((y : ℝ) + 1) ≤ Real.log ((y : ℝ) + 1) - Real.log y := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have := Real.one_sub_inv_le_log_of_pos (x := ((y : ℝ) + 1) / y) (by positivity)
    have e : 1 - (((y : ℝ) + 1) / y)⁻¹ = 1 / (y + 1) := by field_simp; ring
    linarith
  have hly1' : 0 < Real.log ((y : ℝ) + 1) := by linarith
  rw [← Real.log_div hly1'.ne' hly.ne']
  have h2 := Real.one_sub_inv_le_log_of_pos (x := Real.log ((y : ℝ) + 1) / Real.log y)
    (div_pos hly1' hly)
  have e : 1 - (Real.log ((y : ℝ) + 1) / Real.log y)⁻¹ =
      (Real.log ((y : ℝ) + 1) - Real.log y) / Real.log ((y : ℝ) + 1) := by
    rw [inv_div]; field_simp
  rw [e] at h2
  have h3 : 1 / (((y : ℝ) + 1) * Real.log ((y : ℝ) + 1)) ≤
      (Real.log ((y : ℝ) + 1) - Real.log y) / Real.log ((y : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) hly1']
    have := mul_le_mul_of_nonneg_right hd (le_of_lt (by positivity : (0:ℝ) < ((y : ℝ) + 1) * Real.log ((y : ℝ) + 1)))
    have e2 : 1 / ((y : ℝ) + 1) * (((y : ℝ) + 1) * Real.log ((y : ℝ) + 1)) = Real.log ((y : ℝ) + 1) := by
      field_simp
    nlinarith
  linarith

/-- Weight `1/(y log y)`. -/
noncomputable def fr (y : ℕ) : ℝ := 1 / ((y : ℝ) * Real.log y)

theorem fr_anti (y : ℕ) (hy : 2 ≤ y) : fr (y + 1) ≤ fr y := by
  unfold fr
  have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hly : 0 < Real.log (y : ℝ) := Real.log_pos (by linarith)
  have hly1 : Real.log (y : ℝ) ≤ Real.log ((y : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  push_cast
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- Mertens-free upper bound for `∑_{k<p≤y} 1/p` from `θ(x) ≤ x log 4` by partial summation:
`∑_{k<p≤y} 1/p ≤ log 4 · (1 / log (k+1) + log log y - log log (k+1))`. -/
theorem recSum_le (k y : ℕ) (hk : 1 ≤ k) (hky : k + 1 ≤ y) :
    recSum k y ≤ Real.log 4 * (1 / Real.log ((k : ℝ) + 1) + Real.log (Real.log y) -
      Real.log (Real.log ((k : ℝ) + 1))) := by
  have hL : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  suffices H : recSum k y + (Real.log 4 * y - thetaN y) * fr y ≤ Real.log 4 *
      (1 / Real.log ((k : ℝ) + 1) + Real.log (Real.log y) - Real.log (Real.log ((k : ℝ) + 1))) by
    have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast (show 2 ≤ y by omega)
    have hfr : 0 ≤ fr y := by
      unfold fr; have := Real.log_pos (show (1 : ℝ) < y by linarith); positivity
    have := thetaN_le y
    nlinarith [mul_nonneg (sub_nonneg.2 this) hfr]
  induction y, hky using Nat.le_induction with
  | base =>
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk1 : (1 : ℝ) < (k : ℝ) + 1 := by linarith
    have hlk : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos hk1
    unfold recSum fr
    rw [Ioc_succ_filter k k le_rfl, thetaN_succ]
    simp only [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, zero_add]
    push_cast
    have htk := thetaN_nonneg k
    split_ifs with hp
    · have e : 1 / ((k : ℝ) + 1) + (Real.log 4 * ((k : ℝ) + 1) - (thetaN k +
          Real.log ((k : ℝ) + 1))) * (1 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 1))) =
          Real.log 4 / Real.log ((k : ℝ) + 1) - thetaN k / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 1)) := by
        field_simp; ring
      rw [e]
      have : 0 ≤ thetaN k / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 1)) := by positivity
      have e2 : Real.log 4 * (1 / Real.log ((k : ℝ) + 1) + Real.log (Real.log ((k : ℝ) + 1)) -
          Real.log (Real.log ((k : ℝ) + 1))) = Real.log 4 / Real.log ((k : ℝ) + 1) := by ring
      rw [e2]; linarith
    · have e : (Real.log 4 * ((k : ℝ) + 1) - thetaN k) *
          (1 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 1))) =
          Real.log 4 / Real.log ((k : ℝ) + 1) - thetaN k / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 1)) := by
        field_simp
      rw [add_zero, e]
      have : 0 ≤ thetaN k / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 1)) := by positivity
      have e2 : Real.log 4 * (1 / Real.log ((k : ℝ) + 1) + Real.log (Real.log ((k : ℝ) + 1)) -
          Real.log (Real.log ((k : ℝ) + 1))) = Real.log 4 / Real.log ((k : ℝ) + 1) := by ring
      rw [e2]; linarith
  | succ y hy ih =>
    have hy2 : 2 ≤ y := by omega
    have hstep := loglog_step y hy2
    have hanti := fr_anti y hy2
    have hT := thetaN_le y
    have hyR : (2 : ℝ) ≤ y := by exact_mod_cast hy2
    have hly1 : 0 < Real.log ((y : ℝ) + 1) := Real.log_pos (by linarith)
    unfold recSum at ih ⊢
    rw [Ioc_succ_filter k y (by omega), thetaN_succ]
    have hfr1 : fr (y + 1) = 1 / (((y : ℝ) + 1) * Real.log ((y : ℝ) + 1)) := by
      unfold fr; push_cast; rfl
    have key : (Real.log 4 * ((y : ℝ) + 1) - thetaN y) * fr (y + 1) -
        (Real.log 4 * y - thetaN y) * fr y ≤ Real.log 4 * fr (y + 1) := by
      have : (Real.log 4 * ((y : ℝ) + 1) - thetaN y) * fr (y + 1) -
          (Real.log 4 * y - thetaN y) * fr y - Real.log 4 * fr (y + 1) =
          (thetaN y - Real.log 4 * y) * (fr y - fr (y + 1)) := by ring
      nlinarith [mul_nonneg (sub_nonneg.2 hT) (sub_nonneg.2 hanti)]
    push_cast
    split_ifs with hp
    · have e : 1 / ((y : ℝ) + 1) = Real.log ((y : ℝ) + 1) * fr (y + 1) := by
        rw [hfr1]; field_simp
      rw [e]
      rw [hfr1] at key
      nlinarith
    · rw [hfr1] at key
      nlinarith

end Erdos789SimultaneousCongruences
