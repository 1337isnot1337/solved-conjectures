import Conjectures.Erdos554OddCycleRatios.Defs
import Conjectures.Erdos554OddCycleRatios.Guess
import Conjectures.Erdos554OddCycleRatios.Triangle
import Conjectures.Erdos554OddCycleRatios.Five
import Conjectures.Erdos554OddCycleRatios.Cycle

/-!
# Erdős–Graham odd-cycle ratios (Erdős problem 554), partial results

* `multicolorRamsey_triangle_lower`: `R_k(K_3) ≥ (c √k / (log k)^3)^k` for all large `k`.
* `oddCycle_ratio_tendsto_zero`: `R_k(C_{2l+1}) / R_k(K_3) → 0` for every fixed `l ≥ 3`.
* `multicolorRamsey_five_le_prod` and `multicolorRamsey_five_le_factorial`: upper bounds for
  `R_k(C_5)`.

The ratio for the five-cycle is not settled here.
-/

namespace Erdos554OddCycleRatios

open Filter SimpleGraph

/-- The comparison step. Any upper bound of the form `1 + K^k k^{k/l}` with `l ≥ 3` suffices. The
published bound of Axenovich, Cames van Batenburg, Janzer, Michel and Rundström has
`K = 4l - 2`. -/
theorem ratio_tendsto_zero_of_upper (l : ℕ) (hl : 3 ≤ l) (K : ℝ) (hK : 1 ≤ K)
    (hupper : ∀ k : ℕ, 1 ≤ k → (multicolorRamsey k (cycleGraph (2 * l + 1)) : ℝ) ≤
      1 + K ^ k * (k : ℝ) ^ ((k : ℝ) / l)) :
    Tendsto (fun k : ℕ => (multicolorRamsey k (cycleGraph (2 * l + 1)) : ℝ) /
      (multicolorRamsey k (⊤ : SimpleGraph (Fin 3)) : ℝ)) atTop (nhds 0) := by
  obtain ⟨c, hc, htri⟩ := multicolorRamsey_triangle_lower
  have hlog := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (show (0 : ℝ) < 1 / 6 by norm_num)).comp_tendsto
    tendsto_natCast_atTop_atTop
  have hlog' := hlog.def (show (0 : ℝ) < c / (2 * K) by positivity)
  have hgeom : Tendsto (fun k : ℕ => 2 * ((1 : ℝ) / 2) ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ hgeom
  filter_upwards [htri, hlog', eventually_ge_atTop 2] with k h1 h2 hk2
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0 : (0 : ℝ) < k := by linarith
  have hell : 0 < Real.log k := Real.log_pos hk1
  simp only [Function.comp, Real.norm_eq_abs] at h2
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
  set κ : ℝ := (k : ℝ) ^ (1 / (l : ℝ)) with hκ
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hκ0 : 0 < κ := by positivity
  have hκ1 : 1 ≤ κ := Real.one_le_rpow hk1.le (by positivity)
  have hκ3 : κ ≤ (k : ℝ) ^ ((1 : ℝ) / 3) := by
    apply Real.rpow_le_rpow_of_exponent_le hk1.le
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hl
  have hκk : κ ^ k = (k : ℝ) ^ ((k : ℝ) / l) := by
    rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; congr 1; ring
  have h3 := hupper k (by omega)
  rw [← hκk, ← mul_pow] at h3
  have h4 : (1 : ℝ) ≤ (K * κ) ^ k := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hK hκ1)
  set q := c * √(k : ℝ) / Real.log k ^ 3 with hq
  have hq0 : 0 < q := by positivity
  have h5 : K * κ ≤ q * (1 / 2) := by
    rw [hq, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have e1 : √(k : ℝ) = (k : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_add hk0, Real.sqrt_eq_rpow]; norm_num
    calc K * κ * Real.log k ^ 3 ≤ K * (k : ℝ) ^ ((1 : ℝ) / 3) *
          (c / (2 * K) * (k : ℝ) ^ ((1 : ℝ) / 6)) := by gcongr
      _ = c * √(k : ℝ) * (1 / 2) := by rw [e1]; field_simp
  have hR : 0 < (multicolorRamsey k (⊤ : SimpleGraph (Fin 3)) : ℝ) :=
    lt_of_lt_of_le (by positivity) h1
  rw [div_le_iff₀ hR]
  calc (multicolorRamsey k (cycleGraph (2 * l + 1)) : ℝ) ≤ 2 * (K * κ) ^ k := by linarith
    _ ≤ 2 * (q * (1 / 2)) ^ k := by gcongr
    _ = 2 * (1 / 2) ^ k * q ^ k := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

/-- **The ratio theorem.** For every fixed `l ≥ 3`, `R_k(C_{2l+1}) / R_k(K_3) → 0` as `k → ∞`.
The case `l = 3` is the seven-cycle. -/
theorem oddCycle_ratio_tendsto_zero (l : ℕ) (hl : 3 ≤ l) :
    Tendsto (fun k : ℕ => (multicolorRamsey k (cycleGraph (2 * l + 1)) : ℝ) /
      (multicolorRamsey k (⊤ : SimpleGraph (Fin 3)) : ℝ)) atTop (nhds 0) :=
  ratio_tendsto_zero_of_upper l hl (ballConst l)
    (by exact_mod_cast (show 1 ≤ ballConst l by
      unfold ballConst; exact Nat.mul_pos (by omega) (by positivity)))
    fun k hk => multicolorRamsey_oddCycle_le l (by omega) k hk

end Erdos554OddCycleRatios

