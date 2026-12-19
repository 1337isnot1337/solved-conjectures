import Conjectures.RuzsaHeights
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolation and vertical intervals for the uniform progression construction. -/

namespace Conjectures.Ruzsa
open Finset Polynomial
variable {I F T : Type*} [Fintype I] [Fintype F] [Fintype T]

/-- Integral multiples of the Lagrange leading coefficients annihilate
degree-s powers on the nodes whenever there are at least s+2 nodes. -/
theorem interpolationWeights {s : ℕ} (hs : s + 2 ≤ Fintype.card I)
    {a : I → ℤ} (ha : Function.Injective a) :
    ∃ w : I → ℤ, (∀ i, w i ≠ 0) ∧
      ∀ n d : ℤ, (∑ i, w i * (n + a i * d) ^ s) = 0 := by
  classical
  let c (i : I) := ∏ j ∈ univ.erase i, (a i - a j)
  have hc (i : I) : c i ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (ha.ne (mem_erase.mp hj).1.symm)
  let D := ∏ i, c i
  let w (i : I) := ∏ j ∈ univ.erase i, c j
  have hw (i : I) : w i * c i = D := prod_erase_mul univ c (mem_univ i)
  refine ⟨w, fun i => prod_ne_zero_iff.mpr fun j _ => hc j, ?_⟩
  intro n d
  let P : ℚ[X] := (C (n : ℚ) + X * C (d : ℚ)) ^ s
  have hdeg : P.natDegree ≤ s := by
    unfold P
    rw [natDegree_pow]
    refine (Nat.mul_le_mul_left s (show (C (n : ℚ) + X * C (d : ℚ)).natDegree ≤ 1 from
      (natDegree_add_le _ _).trans (max_le (by simp)
        (natDegree_mul_le.trans (by simp))))).trans_eq (Nat.mul_one _)
  have hv : Function.Injective (fun i => (a i : ℚ)) := Int.cast_injective.comp ha
  have hlt : P.degree < ↑(univ : Finset I).card :=
    degree_le_natDegree.trans_lt (by rw [card_univ]; exact_mod_cast (by omega : P.natDegree < Fintype.card I))
  have e := Lagrange.coeff_eq_sum hv.injOn hlt
  rw [coeff_eq_zero_of_natDegree_lt (by rw [card_univ]; omega)] at e
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero, Int.cast_sum, ← mul_zero (D : ℚ), e, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hci : (c i : ℚ) ≠ 0 := by exact_mod_cast hc i
  have he : (D : ℚ) = (w i : ℚ) * c i := by exact_mod_cast (hw i).symm
  rw [he, mul_assoc, show (∏ j ∈ univ.erase i, ((a i : ℚ) - a j)) = (c i : ℚ) by
    simp [c], mul_div_cancel₀ _ hci]
  simp [P, mul_comm]

/-- Reducing each coordinate modulo one preserves an integral relation. -/
theorem verticalRelation (w : I → ℤ) (z : I → ℤ) (hz : (∑ i, w i * z i) = 0)
    (N : ℕ) :
    ∃ b : ℤ, (∑ i, (w i : ℝ) * Int.fract ((z i : ℝ) / N)) = b := by
  refine ⟨-∑ i, w i * ⌊(z i : ℝ) / N⌋, ?_⟩
  simp only [Int.fract, mul_sub, sum_sub_distrib, div_eq_mul_inv, ← mul_assoc, ← sum_mul,
    Int.cast_neg, Int.cast_sum, Int.cast_mul]
  have h : (∑ i, (w i : ℝ) * z i) = 0 := by exact_mod_cast hz
  rw [h, zero_mul, zero_sub]

/-- Clearing the vertical modulus converts a circle relation into exact
vanishing of the integer height sum. -/
theorem heightSum_zero {J : ℕ} {D : ℤ} {α : ℝ} (w : I → ℤ) (h : I → Fin J)
    (hD : 0 < D) (hsize : (∑ i, |w i|) * (J : ℤ) < D)
    (hsmall : (∑ i, |(w i : ℝ)|) * (D * α) < 1)
    (y : I → ℝ) (hy : ∀ i, y i ∈ Set.Ico ((h i : ℝ) / D) ((h i : ℝ) / D + α))
    (hr : ∃ b : ℤ, (∑ i, (w i : ℝ) * y i) = b) :
    (∑ i, w i * (h i : ℤ)) = 0 := by
  obtain ⟨b, hb⟩ := hr
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  let S := ∑ i, w i * (h i : ℤ)
  have hS : |S| < D := by
    refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) (lt_of_le_of_lt ?_ hsize)
    rw [sum_mul]
    exact sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((h i).val : ℤ))]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (h i).isLt.le) (abs_nonneg _)
  have e : D * b - S = 0 := by
    apply Int.abs_lt_one_iff.mp
    suffices |(D : ℝ) * b - (S : ℝ)| < 1 by exact_mod_cast this
    have eq : (D : ℝ) * b - (S : ℝ) = ∑ i, (w i : ℝ) * (D * y i - (h i : ℝ)) := by
      rw [← hb, mul_sum]
      simp only [S, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [eq]
    refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) (lt_of_le_of_lt ?_ hsmall)
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    have h₀ := (div_le_iff₀ hd).mp (hy i).1
    have h₁ := (lt_div_iff₀ hd).mp (show y i - α < (h i : ℝ) / D by linarith [(hy i).2])
    rw [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ (D : ℝ) * y i - (h i : ℝ))]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
  rw [← sub_eq_zero.mp e] at hS
  rw [abs_mul, abs_of_pos hD] at hS
  have hzero := Int.abs_lt_one_iff.mp (lt_of_mul_lt_mul_left (hS.trans_eq (mul_one D).symm) hD.le)
  exact (sub_eq_zero.mp e).symm.trans (by rw [hzero, mul_zero])

end Conjectures.Ruzsa
