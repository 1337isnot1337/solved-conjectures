import Conjectures.HallTenenbaumMinimum.UpperCond
import Conjectures.HallTenenbaumMinimum.UpperSum

/-!
# Hall–Tenenbaum minimum: estimates for one cutoff

`saving_le` combines the pointwise factor `e ^ (2 κ V)` with the saving `e ^ (-η H V)`, and
`error_le` checks that the sieve error `Y ^ E x ^ (5 η)` is dominated by the main term.
-/

namespace HallTenenbaumMinimum

open Finset

/-- With `η H = 2 κ + 2` the saving beats the pointwise loss and the power `V ^ k`. -/
theorem saving_le (k κ ℓ : ℕ) {η H U V : ℝ} (hηH : η * H = 2 * κ + 2) (hV : 0 ≤ V) :
    (2 ^ ℓ * Real.exp ((κ : ℝ) * (2 * V))) * (Real.exp (η * H * U) * Real.exp (-(η * H * V))) *
      V ^ k ≤ 2 ^ ℓ * Real.exp (η * H * U) * k.factorial * Real.exp (-V) := by
  have h1 : V ^ k ≤ k.factorial * Real.exp V := by
    have := Real.pow_div_factorial_le_exp V hV k
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have e : Real.exp ((κ : ℝ) * (2 * V)) * Real.exp (-(η * H * V)) = Real.exp (-V) * Real.exp (-V) := by
    rw [← Real.exp_add, ← Real.exp_add, hηH]; ring_nf
  calc (2 ^ ℓ * Real.exp ((κ : ℝ) * (2 * V))) * (Real.exp (η * H * U) * Real.exp (-(η * H * V))) *
        V ^ k = 2 ^ ℓ * Real.exp (η * H * U) * (Real.exp (-V) * Real.exp (-V)) * V ^ k := by
        rw [← e]; ring
    _ ≤ 2 ^ ℓ * Real.exp (η * H * U) * (Real.exp (-V) * Real.exp (-V)) *
        (k.factorial * Real.exp V) := by gcongr
    _ = 2 ^ ℓ * Real.exp (η * H * U) * k.factorial * Real.exp (-V) *
        (Real.exp (-V) * Real.exp V) := by ring
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- **The sieve error is negligible.** -/
theorem error_le {k E P : ℕ} (hP : 1 ≤ P) (hPk : 2 * k ≤ P) {c₁ : ℝ}
    (hmert : ∀ Y : ℝ, 4 ≤ Y → ∑ p ∈ pool P Y, 1 / (p : ℝ) ≤ Real.log (Real.log Y) + c₁)
    {x U V δ η : ℝ} (hx : 1 < x) (hU : 1 ≤ U) (hUV : U ≤ V)
    (hlog : (k * c₁ + (k : ℝ) ^ 2) + k * Real.log (Real.log x) ≤
      (δ - E / U - 5 * η) * Real.log x)
    (hY4 : 4 ≤ Real.exp (Real.log x / V)) {u v : ℕ} (hxv : x ^ δ ≤ (v : ℝ) - u) :
    Real.exp (Real.log x / V) ^ E * x ^ (5 * η) ≤
      ((v : ℝ) - u) * ∏ p ∈ pool P (Real.exp (Real.log x / V)), (1 - (k : ℝ) / p) := by
  set Y := Real.exp (Real.log x / V)
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hYx : Y ≤ x := by
    calc Y ≤ Real.exp (Real.log x) := Real.exp_le_exp.2 (div_le_self hlx.le (by linarith))
      _ = x := Real.exp_log (by linarith)
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hW := (avoid_bounds (k := k) hP hPk (pool P Y) (fun p hp => (mem_filter.1 hp).2)).1
  have hm := hmert Y hY4
  have hll : Real.log (Real.log Y) ≤ Real.log (Real.log x) :=
    Real.log_le_log hlY (Real.log_le_log (by linarith) hYx)
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hW' : Real.exp (-(k * (Real.log (Real.log x) + c₁)) - k ^ 2) ≤
      ∏ p ∈ pool P Y, (1 - (k : ℝ) / p) := by
    refine le_trans (Real.exp_le_exp.2 ?_) hW
    have : (k : ℝ) * ∑ p ∈ pool P Y, 1 / (p : ℝ) ≤ k * (Real.log (Real.log x) + c₁) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0
    linarith
  have hYE : Y ^ E ≤ Real.exp (E / U * Real.log x) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    rw [div_mul_eq_mul_div, mul_div_assoc]
    have hE0 : (0 : ℝ) ≤ E := by positivity
    apply mul_le_mul_of_nonneg_left _ hE0
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hx5 : x ^ (5 * η) = Real.exp (5 * η * Real.log x) := by
    rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  have hxδ : x ^ δ = Real.exp (δ * Real.log x) := by
    rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  have hvu : 0 ≤ (v : ℝ) - u := le_trans (by positivity) hxv
  calc Y ^ E * x ^ (5 * η) ≤ Real.exp (E / U * Real.log x) * Real.exp (5 * η * Real.log x) :=
        by rw [hx5]; exact mul_le_mul_of_nonneg_right hYE (Real.exp_pos _).le
    _ ≤ Real.exp (δ * Real.log x) * Real.exp (-(k * (Real.log (Real.log x) + c₁)) - k ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.2
        nlinarith
    _ ≤ _ := by
        rw [← hxδ]
        exact mul_le_mul hxv hW' (by positivity) hvu

end HallTenenbaumMinimum
