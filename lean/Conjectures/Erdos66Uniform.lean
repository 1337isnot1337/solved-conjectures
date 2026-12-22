module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Uniform.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Exponential
public import Mathlib.Data.Fintype.BigOperators

/-! Uniform independent row choices used for the shifts and the hash labels. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66
variable {I K : Type*} [Fintype I] [Fintype K]

theorem uniform_total (K : Type*) [Fintype K] [Nonempty K] :
    (∑ _x : K, (1 : ℝ) / Fintype.card K) = 1 := by
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  exact div_self (by positivity)

theorem uniform_product (f : I → K → ℝ) :
    (∑ x : I → K, (1 : ℝ) / Fintype.card (I → K) * ∏ i, f i (x i)) =
    ∏ i, ∑ y, (1 : ℝ) / Fintype.card K * f i y := by
  rw [Fintype.prod_sum (fun i k ↦ (1 : ℝ) / Fintype.card K * f i k)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [prod_mul_distrib, prod_const, card_univ, div_pow, one_pow,
    Fintype.card_fun, Nat.cast_pow]

theorem uniform_sum_tail [Nonempty K] {F : I → K → ℝ} {B : ℝ} (hb : 0 < B)
    (hf : ∀ i k, F i k ∈ Set.Icc (0 : ℝ) B) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    eventMass univ (fun _ : I → K ↦ (1 : ℝ) / Fintype.card (I → K))
      (fun x ↦ z ≤ ∑ i, F i (x i)) ≤
    exp (((exp t - 1) * (∑ i, (∑ k, F i k) / Fintype.card K) - t*z) / B) := by
  rw [sub_div, exp_sub, le_div_iff₀ (exp_pos _)]
  calc
    _ ≤ ∑ x : I → K, (1 : ℝ) / Fintype.card (I → K) * ∏ i, exp (t * (F i (x i) / B)) := by
      rw [eventMass, sum_filter, sum_mul]
      refine sum_le_sum fun x _ ↦ ?_
      rw [← exp_sum, ← mul_sum, ← sum_div, ← mul_div_assoc]
      split_ifs with he
      · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he ht) hb.le)) (by positivity)
      · rw [zero_mul]
        positivity
    _ = _ := uniform_product (fun i k ↦ exp (t * (F i k / B)))
    _ ≤ _ := by
      rw [mul_sum, sum_div, exp_sum]
      refine prod_le_prod₀ (fun i _ ↦ sum_nonneg fun k _ ↦ by positivity) fun i _ ↦ ?_
      have h := exponential_one_bound (fun k _ ↦ by positivity) (uniform_total K) hb
        (F := F i) (fun k _ ↦ hf i k) t
      simpa only [one_div, inv_mul_eq_div, mul_div_assoc, sum_div] using h

theorem uniform_upper_tail [Nonempty K] {F : I → K → ℝ} {B : ℝ} (hb : 0 < B)
    (hf : ∀ i k, F i k ∈ Set.Icc (0 : ℝ) B) {t z : ℝ} (ht : 0 ≤ t)
    (hz : exp t * (∑ i, (∑ k, F i k) / Fintype.card K) ≤ z) :
    eventMass univ (fun _ : I → K ↦ (1 : ℝ) / Fintype.card (I → K))
      (fun x ↦ z ≤ ∑ i, F i (x i)) ≤ exp ((1-t) * (z/B)) := by
  apply (uniform_sum_tail hb hf ht z).trans
  have h0 : 0 ≤ ∑ i, (∑ k, F i k) / Fintype.card K :=
    sum_nonneg fun i _ ↦ div_nonneg (sum_nonneg fun k _ ↦ (hf i k).1) (by positivity)
  rw [exp_le_exp, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hb.le

end Erdos66
