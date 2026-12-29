import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries

/-!
# The Fejér kernel and a uniform Chebyshev bound

Auxiliary results for the proof in `CameronBiplaneExtremal.Primes` that every residue class of
units contains primes in `(x, (1 + ε) x]` for all large `x`.
-/

namespace CameronBiplaneExtremal

open MeasureTheory Filter Topology Set
open scoped Interval

/-- The Fejér kernel `∫₀ᵀ 2 (1 - t / T) cos (t u) dt`. -/
noncomputable def fejer (T u : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, 2 * (1 - t / T) * Real.cos (t * u)

lemma fejer_eq {T u : ℝ} (hT : 0 < T) (hu : u ≠ 0) :
    fejer T u = 2 * (1 - Real.cos (T * u)) / (T * u ^ 2) := by
  have h : ∀ t ∈ [[(0 : ℝ), T]], HasDerivAt
      (fun t : ℝ => 2 * ((1 - t / T) * (Real.sin (t * u) / u) - Real.cos (t * u) / (T * u ^ 2)))
      (2 * (1 - t / T) * Real.cos (t * u)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => t * u) u t := by simpa using (hasDerivAt_id t).mul_const u
    have h2 : HasDerivAt (fun t : ℝ => 1 - t / T) (-(1 / T)) t := by
      simpa using ((hasDerivAt_id t).div_const T).const_sub 1
    have h3 := ((h2.mul (h1.sin.div_const u)).sub (h1.cos.div_const (T * u ^ 2))).const_mul 2
    refine h3.congr_deriv ?_
    field_simp
    ring
  rw [fejer, intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  field_simp
  simp
  ring

lemma fejer_zero {T : ℝ} (hT : 0 < T) : fejer T 0 = T := by
  have h : ∀ t ∈ [[(0 : ℝ), T]], HasDerivAt (fun t : ℝ => 2 * t - t ^ 2 / T)
      (2 * (1 - t / T) * Real.cos (t * 0)) t := by
    intro t _
    have h3 := ((hasDerivAt_id t).const_mul 2).sub (((hasDerivAt_id t).pow 2).div_const T)
    refine h3.congr_deriv ?_
    simp
    ring
  rw [fejer, intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  field_simp
  ring

lemma fejer_nonneg {T : ℝ} (hT : 0 < T) (u : ℝ) : 0 ≤ fejer T u := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [fejer_zero hT]; exact hT.le
  · rw [fejer_eq hT hu]
    have := Real.cos_le_one (T * u)
    have : 0 ≤ 1 - Real.cos (T * u) := by linarith
    positivity

lemma fejer_le {T : ℝ} (hT : 0 < T) (u : ℝ) : fejer T u ≤ T := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [fejer_zero hT]
  · rw [fejer_eq hT hu, div_le_iff₀ (by positivity)]
    have := Real.one_sub_sq_div_two_le_cos (x := T * u)
    nlinarith

lemma fejer_le_div {T u : ℝ} (hT : 0 < T) (hu : u ≠ 0) : fejer T u ≤ 4 / (T * u ^ 2) := by
  rw [fejer_eq hT hu]
  have := Real.neg_one_le_cos (T * u)
  gcongr
  linarith

lemma half_le_fejer {T u : ℝ} (hT : 0 < T) (hu : |u| ≤ 1 / T) : T / 2 ≤ fejer T u := by
  rcases eq_or_ne u 0 with rfl | h0
  · rw [fejer_zero hT]; linarith
  · have h1 : |T * u| ≤ 1 := by
      rw [abs_mul, abs_of_pos hT]
      calc T * |u| ≤ T * (1 / T) := by gcongr
        _ = 1 := by field_simp
    have h2 := (abs_le.1 (Real.cos_bound h1)).2
    have h3 : |T * u| ^ 4 ≤ (T * u) ^ 2 := by
      have h5 : |T * u| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
      rw [← sq_abs (T * u)]
      nlinarith [sq_nonneg (|T * u|)]
    rw [fejer_eq hT h0, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (T * u)]

lemma continuous_fejer {T : ℝ} : Continuous (fejer T) := by
  unfold fejer
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop) 0 T

/-- The von Mangoldt weights `Λ(n) / n`, smoothed on the logarithmic scale around `y`, have
partial sums bounded independently of `y`. -/
lemma exists_smooth_bound : ∃ C : ℝ, 0 < C ∧ ∀ (y : ℝ) (s : Finset ℕ),
    ∑ n ∈ s, ArithmeticFunction.vonMangoldt n / n / (1 + (Real.log n - y) ^ 2) ≤ C := by
  have hsum : Summable fun k : ℤ => 1 / (1 + (k : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((Real.summable_one_div_int_pow (p := 2)).2 one_lt_two |>.add
        (summable_of_hasFiniteSupport (f := fun k : ℤ => if k = 0 then (1 : ℝ) else 0)
          ((Set.finite_singleton 0).subset (by intro k; simp))))
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp only [hk, ite_false, add_zero]
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      gcongr
      linarith
  set A := ∑' k : ℤ, 1 / (1 + (k : ℝ) ^ 2)
  set B := (Real.log 4 + 4) * Real.exp 1
  have hB : 0 < B := by have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); positivity
  have hA : 0 ≤ A := tsum_nonneg fun k => by positivity
  refine ⟨3 * B * A + 1, by positivity, fun y s => ?_⟩
  let f : ℕ → ℤ := fun n => ⌊Real.log n - y⌋
  have key : ∀ k : ℤ, ∑ n ∈ s with f n = k,
      ArithmeticFunction.vonMangoldt n / n / (1 + (Real.log n - y) ^ 2)
        ≤ 3 * B * (1 / (1 + (k : ℝ) ^ 2)) := by
    intro k
    set z := Real.exp (y + k)
    have hz : 0 < z := Real.exp_pos _
    have h1 : ∀ n ∈ s.filter (fun n => f n = k),
        ArithmeticFunction.vonMangoldt n / n / (1 + (Real.log n - y) ^ 2)
          ≤ 3 * (1 / (1 + (k : ℝ) ^ 2)) / z *
            (if n ≤ ⌊z * Real.exp 1⌋₊ then ArithmeticFunction.vonMangoldt n else 0) := by
      intro n hn
      have hk := (Finset.mem_filter.1 hn).2
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
      have hk1 : (k : ℝ) ≤ Real.log n - y := hk ▸ Int.floor_le _
      have hk2 : Real.log n - y < k + 1 := hk ▸ Int.lt_floor_add_one _
      have hz1 : z ≤ n := by
        rw [← Real.exp_log hn0]; exact Real.exp_le_exp.2 (by linarith)
      have hz2 : (n : ℝ) ≤ z * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_log hn0]; exact Real.exp_le_exp.2 (by linarith)
      rw [ite_eq_left (Nat.le_floor hz2)]
      have hL := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      have h3 : 1 + (k : ℝ) ^ 2 ≤ 3 * (1 + (Real.log n - y) ^ 2) := by
        nlinarith [sq_nonneg (Real.log n - y + (Real.log n - y - k)),
          sq_nonneg (Real.log n - y - (Real.log n - y - k)), sq_nonneg (Real.log n - y)]
      calc _ ≤ ArithmeticFunction.vonMangoldt n / z / ((1 + (k : ℝ) ^ 2) / 3) := by
            gcongr
            linarith
        _ = _ := by field_simp
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h2 : ∑ n ∈ s with f n = k,
        (if n ≤ ⌊z * Real.exp 1⌋₊ then ArithmeticFunction.vonMangoldt n else 0)
          ≤ Chebyshev.psi (z * Real.exp 1) := by
      rw [Chebyshev.psi_eq_sum_Icc, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
        fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨Nat.zero_le _, hn.2⟩
    have h3 := h2.trans (Chebyshev.psi_le_const_mul_self (by positivity))
    calc _ ≤ 3 * (1 / (1 + (k : ℝ) ^ 2)) / z * ((Real.log 4 + 4) * (z * Real.exp 1)) := by gcongr
      _ = _ := by simp only [B]; field_simp
  rw [← Finset.sum_fiberwise_of_maps_to (t := s.image f) (g := f)
    (fun n hn => Finset.mem_image_of_mem f hn)]
  calc _ ≤ ∑ k ∈ s.image f, 3 * B * (1 / (1 + (k : ℝ) ^ 2)) := Finset.sum_le_sum fun k _ => key k
    _ = 3 * B * ∑ k ∈ s.image f, 1 / (1 + (k : ℝ) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ 3 * B * A := by
        gcongr
        exact hsum.sum_le_tsum _ fun k _ => by positivity
    _ ≤ _ := by linarith

end CameronBiplaneExtremal
