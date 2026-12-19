import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Elementary limits used by the Ge–Lê formalization -/

namespace GeLeEssentialComponents

open Filter Topology

theorem tendsto_poly_exp (P : ℕ) (c θ : ℝ) (hc : 0 < c) (hθ : 0 < θ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ P * Real.exp (-c * (n : ℝ) ^ θ)) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((P : ℝ) / θ) c hc
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  refine (h1.comp h2).congr ?_
  intro n
  simp only [Function.comp]
  congr 1
  rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_div_cancel₀ _ hθ.ne', Real.rpow_natCast]

theorem tendsto_rpow_neg_nat (y : ℝ) (hy : 0 < y) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-y)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop

theorem sqrt_div_le (C : ℝ) (hC : 0 ≤ C) (n : ℕ) (hn : 1 ≤ n) :
    √(C / (2 * (n + 1))) ≤ √C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : √(C / (2 * (n + 1))) ≤ √(C / n) := by
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_left hC (by linarith) (by linarith)
  rw [Real.sqrt_div hC (n : ℝ), Real.sqrt_eq_rpow (n : ℝ)] at h1
  rwa [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]

theorem tendsto_rpow_mul_sqrt (a : ℝ) (ha : a < 1 / 2) (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a * √(C / (2 * (n + 1)))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => √C * (n : ℝ) ^ (-(1 / 2 - a))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_nat (1 / 2 - a) (by linarith)).const_mul √C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n; positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    calc (n : ℝ) ^ a * √(C / (2 * (n + 1))) ≤ (n : ℝ) ^ a * (√C * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          gcongr; exact sqrt_div_le C hC n hn
      _ = √C * (n : ℝ) ^ (-(1 / 2 - a)) := by
          rw [show -(1 / 2 - a) = a + -(1 / 2 : ℝ) by ring, Real.rpow_add hn0]; ring

end GeLeEssentialComponents
