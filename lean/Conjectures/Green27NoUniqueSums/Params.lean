import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Parameter identities of Sections 5.2 and 5.3

* `params_nine`: the identities in the display (9), `D = 1 / (a q) = √(m / q) = m a` for
  `a = 1 / √(m q)`, together with `m a ^ 2 = 1 / q`, `m a q = √(m q)` and `q ^ (-2) ≤ m a` when
  `m q ^ 3 ≥ 1` (used in Section 5.2).
* `schedule_ratio`, `schedule_first_term`, `schedule_T_term`: for the schedule
  `K_{h+1} = K_h ^ (3/2) / (2 √K_0)` of Section 5.3, `K_0 / K_{h+1} = 2 (K_0 / K_h) ^ (3/2)`,
  `(G K_h ^ 2 / K_{h+1}) ^ (1/3) = (2 G K_0) ^ (1/3) (K_h / K_0) ^ (1/6)` and
  `K_h / √K_{h+1} = √2 K_0 ^ (1/4) K_h ^ (1/4)`.
-/

namespace Green27NoUniqueSums

open Real

/-- **The identities (9).**  For `m, q > 0` and `a = 1 / √(m q)`: `1 / (a q) = √(m / q)`,
`√(m / q) = m a`, `m a ^ 2 = 1 / q`, `m a q = √(m q)`, and `q⁻¹ ^ 2 ≤ m a` whenever
`1 ≤ m q ^ 3`. -/
theorem params_nine {m q a : ℝ} (hm : 0 < m) (hq : 0 < q) (ha : a = 1 / √(m * q)) :
    1 / (a * q) = √(m / q) ∧ √(m / q) = m * a ∧ m * a ^ 2 = 1 / q ∧ m * a * q = √(m * q) ∧
      (1 ≤ m * q ^ 3 → q⁻¹ ^ 2 ≤ m * a) := by
  have hs : 0 < √(m * q) := Real.sqrt_pos.2 (mul_pos hm hq)
  have hsq : √(m * q) ^ 2 = m * q := Real.sq_sqrt (mul_pos hm hq).le
  have hmq : √(m / q) = √(m * q) / q := by
    rw [Real.sqrt_eq_iff_mul_self_eq (div_pos hm hq).le (div_pos hs hq).le]
    field_simp
    nlinarith [hsq]
  have h1 : 1 / (a * q) = √(m / q) := by
    rw [hmq, ha]; field_simp
  have h2 : √(m / q) = m * a := by
    rw [hmq, ha]
    field_simp
    nlinarith [hsq]
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [ha, div_pow, one_pow, hsq]; field_simp
  · rw [ha]; field_simp; nlinarith [hsq]
  · intro h3
    rw [← h2]
    have hqi : 0 < q⁻¹ ^ 2 := by positivity
    rw [show q⁻¹ ^ 2 = √((q⁻¹ ^ 2) ^ 2) by rw [Real.sqrt_sq hqi.le]]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hq]
    have : (q⁻¹ ^ 2) ^ 2 * q = (q ^ 3)⁻¹ := by field_simp
    rw [this, inv_le_iff_one_le_mul₀ (by positivity)]
    linarith

/-- Section 5.3: `K₀ / K_{h+1} = 2 (K₀ / K_h) ^ (3/2)` for `K_{h+1} = K_h ^ (3/2) / (2 √K₀)`. -/
theorem schedule_ratio {K₀ K : ℝ} (h0 : 0 < K₀) (hK : 0 < K) :
    K₀ / (K ^ (3 / 2 : ℝ) / (2 * √K₀)) = 2 * (K₀ / K) ^ (3 / 2 : ℝ) := by
  have hK32 : 0 < K ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hK _
  rw [Real.div_rpow h0.le hK.le, Real.sqrt_eq_rpow]
  have : K₀ ^ (3 / 2 : ℝ) = K₀ * K₀ ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h0, Real.rpow_one]
  rw [this]
  field_simp

/-- Section 5.3: `(G K_h ^ 2 / K_{h+1}) ^ (1/3) = (2 G K₀) ^ (1/3) (K_h / K₀) ^ (1/6)`. -/
theorem schedule_first_term {G K₀ K : ℝ} (hG : 0 < G) (h0 : 0 < K₀) (hK : 0 < K) :
    (G * K ^ 2 / (K ^ (3 / 2 : ℝ) / (2 * √K₀))) ^ (1 / 3 : ℝ) =
      (2 * G * K₀) ^ (1 / 3 : ℝ) * (K / K₀) ^ (1 / 6 : ℝ) := by
  have hK32 : 0 < K ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hK _
  have e1 : G * K ^ 2 / (K ^ (3 / 2 : ℝ) / (2 * √K₀)) = (2 * G * K₀) * (K / K₀) ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow hK.le h0.le, Real.sqrt_eq_rpow]
    have hK2 : K ^ 2 = K ^ (3 / 2 : ℝ) * K ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hK]; norm_num
    have hK0 : K₀ = K₀ ^ (1 / 2 : ℝ) * K₀ ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add h0]; norm_num
    have h12 : 0 < K₀ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos h0 _
    rw [hK2]
    nth_rewrite 2 [hK0]
    field_simp
  rw [e1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (div_pos hK h0).le]
  norm_num

/-- Section 5.3: `K_h / √K_{h+1} = √2 K₀ ^ (1/4) K_h ^ (1/4)`. -/
theorem schedule_T_term {K₀ K : ℝ} (h0 : 0 < K₀) (hK : 0 < K) :
    K / √(K ^ (3 / 2 : ℝ) / (2 * √K₀)) = √2 * K₀ ^ (1 / 4 : ℝ) * K ^ (1 / 4 : ℝ) := by
  have hK32 : 0 < K ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hK _
  have hs0 : 0 < √K₀ := Real.sqrt_pos.2 h0
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by norm_num)]
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hK.le, ← Real.rpow_mul h0.le]
  have hK1 : K = K ^ (3 / 2 * (1 / 2) : ℝ) * K ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hK]; norm_num
  have hpos1 : 0 < K ^ (3 / 2 * (1 / 2) : ℝ) := Real.rpow_pos_of_pos hK _
  have hpos2 : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hpos3 : 0 < K₀ ^ (1 / 2 * (1 / 2) : ℝ) := Real.rpow_pos_of_pos h0 _
  nth_rewrite 1 [hK1]
  rw [show (1 / 2 * (1 / 2) : ℝ) = 1 / 4 by norm_num]
  field_simp

end Green27NoUniqueSums
