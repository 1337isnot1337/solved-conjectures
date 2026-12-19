import Conjectures.NonpowerWordPartition

/-! Dimension-free accuracy of sampling a finite partition with replacement.
The mean total squared error depends only on the sample size and the
probability of a same-class pair. Classes can be arbitrarily small. -/

namespace FerayNonpower

open Finset
open scoped Classical
noncomputable section

variable {J V C : Type*} [Fintype J] [Fintype V] [Fintype C]

theorem mean_sum (f : C → V → ℝ) :
    uniformMean (fun v => ∑ c, f c v) = ∑ c, uniformMean (f c) := by
  simp only [uniformMean, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

variable [Nonempty V]

theorem centered_pair (f : V → ℝ) (hf : uniformMean f = 0) (i j : J) :
    uniformMean (fun p : J → V => f (p i) * f (p j)) =
      if i = j then uniformMean (fun v => f v ^ 2) else 0 := by
  rw [refresh_mean j]
  by_cases h : i = j
  · simp only [h, Function.update_self, ite_true, pow_two, mean_const]
  · simp only [Function.update_self, Function.update_of_ne h, mean_smul, hf, mul_zero,
      mean_const, ite_eq_right h]

/-- Variance of the mean of a centered observable on independent draws. -/
theorem centered_square (J : Type*) [Fintype J] [Nonempty J] (f : V → ℝ)
    (hf : uniformMean f = 0) :
    uniformMean (fun p : J → V => (uniformMean fun i => f (p i)) ^ 2) =
      uniformMean (fun v => f v ^ 2) / Fintype.card J := by
  have prod (p : J → V) :
      (uniformMean fun i => f (p i)) ^ 2 =
        uniformMean (fun i => uniformMean fun j => f (p i) * f (p j)) := by
    simp only [mean_smul]
    simp only [uniformMean, ← sum_mul, pow_two]
    ring
  simp only [prod]
  rw [mean_comm]
  have point (i : J) : uniformMean (fun p : J → V =>
      uniformMean fun j => f (p i) * f (p j)) =
      uniformMean (fun v => f v ^ 2) / Fintype.card J := by
    rw [mean_comm]
    simp only [centered_pair f hf]
    rw [uniformMean]
    simp only [sum_ite_eq, mem_univ, ite_true]
  simp only [point, mean_const]

def frequency (c : V → C) (z : C) := fraction (fun v => c v = z)

omit [Fintype C] [Nonempty V] in
theorem frequency_mean (c : V → C) (z : C) :
    uniformMean (fun v => if c v = z then 1 else 0) = frequency c z := by
  convert mean_event (fun v => c v = z) using 1
  congr!

theorem sum_frequency (c : V → C) : ∑ z, frequency c z = 1 := by
  simp only [← frequency_mean, ← mean_sum]
  simp [mean_const]

omit [Fintype C] in
theorem frequency_variance (J : Type*) [Fintype J] [Nonempty J] (c : V → C) (z : C) :
    uniformMean (fun p : J → V => (frequency (c ∘ p) z - frequency c z)^2) =
      (frequency c z - frequency c z ^ 2) / Fintype.card J := by
  let f (v : V) : ℝ := if c v = z then 1 else 0
  have hf : uniformMean f = frequency c z := frequency_mean c z
  have hc : uniformMean (fun v => f v - frequency c z) = 0 := by
    rw [mean_sub, hf, mean_const, sub_self]
  have h := centered_square J _ hc
  have hp (p : J → V) :
      uniformMean (fun i => f (p i) - frequency c z) =
        frequency (c ∘ p) z - frequency c z := by
    rw [mean_sub, mean_const, ← frequency_mean (c ∘ p)]
    rfl
  have he (v : V) : (f v - frequency c z)^2 =
      f v - (2 * frequency c z) * f v + frequency c z ^ 2 := by
    unfold f
    split <;> ring
  simp only [hp, he, mean_add, mean_sub, mean_smul, hf, mean_const] at h
  exact h.trans (by ring)

def squareError (c : V → C) (p : J → V) : ℝ :=
  ∑ z, (frequency (c ∘ p) z - frequency c z)^2

theorem squareError_mean (J : Type*) [Fintype J] [Nonempty J] (c : V → C) :
    uniformMean (squareError (J := J) c) = (1 - ∑ z, frequency c z ^ 2) / Fintype.card J := by
  unfold squareError
  rw [mean_sum]
  simp only [frequency_variance, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, sum_frequency]

theorem squareError_le (J : Type*) [Fintype J] [Nonempty J] (c : V → C) :
    uniformMean (squareError (J := J) c) ≤ 1 / Fintype.card J := by
  rw [squareError_mean]
  exact div_le_div_of_nonneg_right (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _))
    (Nat.cast_nonneg _)

end
end FerayNonpower
