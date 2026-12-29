import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# The Hankel determinant test (`EXAMPLES.md`, Section 1, inequality (6))

For a power series `F = ∑ f_j T^j` over a field, write
`H_b(F) = det (f_{i+j+1})_{0 ≤ i, j < b}`. If `H_b(F) ≠ 0` with `b > m`, and `Q ≠ 0`,
`P` are polynomials of degree at most `m`, then `Q F - P` has a nonzero coefficient in some
degree `d` with `m < d ≤ m + b`; in particular `ord₀(Q F - P) ≤ m + b`, which is the
contrapositive form of (6).
-/

namespace BugeaudLacunaryIrrationality

open Finset

theorem hankel_order_le {K : Type*} [Field K] (F : PowerSeries K) (m b : ℕ) (hmb : m < b)
    (hdet : (Matrix.of fun i j : Fin b => PowerSeries.coeff ((i : ℕ) + j + 1) F).det ≠ 0)
    (Q P : Polynomial K) (hQ : Q ≠ 0) (hQm : Q.natDegree ≤ m) (hPm : P.natDegree ≤ m) :
    ∃ d, m < d ∧ d ≤ m + b ∧
      PowerSeries.coeff d ((Q : PowerSeries K) * F - (P : PowerSeries K)) ≠ 0 := by
  by_contra h
  push Not at h
  have hQz : ∀ k, m < k → Q.coeff k = 0 := fun k hk =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQm hk)
  have hc : ∀ i : ℕ, i < b →
      ∑ k ∈ range (m + 1), Q.coeff k * PowerSeries.coeff (i + (m - k) + 1) F = 0 := by
    intro i hi
    have h1 := h (m + 1 + i) (by omega) (by omega)
    rw [map_sub, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by omega : P.natDegree < m + 1 + i), sub_zero, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
    rw [← h1]
    symm
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : m + 1 ≤ m + 1 + i + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      simp only [Polynomial.coeff_coe]
      rw [show m + 1 + i - k = i + (m - k) + 1 by omega]
    · intro k _ hk
      have : m < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      simp [Polynomial.coeff_coe, hQz k this]
  set v : Fin b → K := fun j => if (j : ℕ) ≤ m then Q.coeff (m - j) else 0
  have hv : (Matrix.of fun i j : Fin b => PowerSeries.coeff ((i : ℕ) + j + 1) F).mulVec v = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, v]
    rw [Fin.sum_univ_eq_sum_range (fun j => PowerSeries.coeff ((i : ℕ) + j + 1) F *
      (if j ≤ m then Q.coeff (m - j) else 0)) b]
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : m + 1 ≤ b))]
    · rw [← hc i i.2, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      have hjm : m + 1 - 1 - j ≤ m := by omega
      simp only [hjm, ↓reduceIte]
      rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega, mul_comm]
    · intro j _ hj
      simp only [Finset.mem_range, not_lt] at hj
      have hjm : ¬ j ≤ m := by omega
      simp only [hjm, ↓reduceIte, mul_zero]
  have hv0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  apply hQ
  ext k
  rw [Polynomial.coeff_zero]
  by_cases hk : k ≤ m
  · have := congrFun hv0 ⟨m - k, by omega⟩
    simp only [v, Pi.zero_apply] at this
    have hkm : m - k ≤ m := by omega
    simp only [hkm, ↓reduceIte] at this
    rwa [show m - (m - k) = k by omega] at this
  · exact hQz k (by omega)

end BugeaudLacunaryIrrationality
