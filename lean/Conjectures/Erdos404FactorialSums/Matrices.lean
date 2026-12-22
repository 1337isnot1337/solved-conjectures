import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Erdős #404, fixed start: determinants with columns congruent to a geometric progression

If column `j` of an integer matrix is congruent to `t^j` times column `0` modulo `q`, then its
determinant (square case) is divisible by `q^(n)` and its Gram determinant by `q^(2n)`.
Combined with the trivial size bound, small entries force a rational null vector.
-/

namespace Erdos404FactorialSums

open Matrix Finset

/-- Upper unitriangular matrix with first row `t^j`. -/
def Ut (t : ℤ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if i = 0 then t ^ (j : ℕ) else 0

def Dg (q : ℤ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  diagonal fun j => if j = 0 then 1 else q

theorem det_Ut (t : ℤ) (n : ℕ) : (Ut t n).det = 1 := by
  rw [det_of_isUpperTriangular]
  · simp [Ut]
  · intro i j hij
    simp only [Ut, Matrix.of_apply]
    have hij' : j < i := hij
    rw [ite_eq_right (ne_of_gt hij'), ite_eq_right]
    intro h; subst h; exact absurd hij' (Fin.not_lt_zero _)

theorem det_Dg (q : ℤ) (n : ℕ) : (Dg q n).det = q ^ n := by
  rw [Dg, det_diagonal, Fin.prod_univ_succ]
  simp

theorem factor_cols {m : Type*} [Fintype m] {n : ℕ} (C : Matrix m (Fin (n + 1)) ℤ) (t q : ℤ)
    (h : ∀ i (j : Fin (n + 1)), q ∣ C i j - t ^ (j : ℕ) * C i 0) :
    ∃ W : Matrix m (Fin (n + 1)) ℤ, C = W * Dg q n * Ut t n := by
  refine ⟨Matrix.of fun i j => if j = 0 then C i 0 else (C i j - t ^ (j : ℕ) * C i 0) / q, ?_⟩
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [Dg, Matrix.mul_diagonal, Matrix.of_apply, Ut, ite_true, mul_one]
  simp only [Fin.succ_ne_zero, ite_false]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right (Ne.symm hk)]
    obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk
    rw [Finset.sum_eq_single k']
    · simp only [ite_true]
      rw [Int.ediv_mul_cancel (h i _)]
      ring
    · intro b _ hb
      rw [ite_eq_right (fun h' => hb (Fin.succ_injective _ h'))]
      simp
    · simp

theorem dvd_det_square {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (t q : ℤ)
    (h : ∀ i (j : Fin (n + 1)), q ∣ C i j - t ^ (j : ℕ) * C i 0) : q ^ n ∣ C.det := by
  obtain ⟨W, hW⟩ := factor_cols C t q h
  rw [hW, det_mul, det_mul, det_Ut, det_Dg]
  exact ⟨W.det, by ring⟩

theorem dvd_det_gram {m : Type*} [Fintype m] {n : ℕ} (C : Matrix m (Fin (n + 1)) ℤ) (t q : ℤ)
    (h : ∀ i (j : Fin (n + 1)), q ∣ C i j - t ^ (j : ℕ) * C i 0) :
    q ^ (2 * n) ∣ (Cᵀ * C).det := by
  obtain ⟨W, hW⟩ := factor_cols C t q h
  have hD : (Dg q n)ᵀ = Dg q n := by simp [Dg]
  have e : (W * Dg q n * Ut t n)ᵀ * (W * Dg q n * Ut t n) =
      (Ut t n)ᵀ * Dg q n * (Wᵀ * W) * Dg q n * Ut t n := by
    simp only [transpose_mul, hD, Matrix.mul_assoc]
  rw [hW, e]
  simp only [det_mul, det_transpose, det_Ut, det_Dg]
  exact ⟨(Wᵀ * W).det, by ring⟩

theorem det_map_cast {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) :
    (A.map (Int.cast : ℤ → R)).det = (A.det : R) := by
  have := (Int.castRingHom R).map_det A
  simpa using this.symm

theorem abs_det_le_real {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (x : ℝ)
    (hx : ∀ i j, |(A i j : ℝ)| ≤ x) : |(A.det : ℝ)| ≤ (k.factorial : ℝ) * x ^ k := by
  have h1 := Matrix.det_le (A := A.map (Int.cast : ℤ → ℝ)) (abv := AbsoluteValue.abs)
    (x := x) (fun i j => by simpa using hx i j)
  rw [det_map_cast] at h1
  simpa [nsmul_eq_mul] using h1

/-- Small integer matrices whose columns follow a geometric progression modulo `q` have a
nonzero rational null vector. -/
theorem exists_null {k n : ℕ} (C : Matrix (Fin k) (Fin (n + 1)) ℤ) (t : ℤ) (q : ℕ)
    (h : ∀ i (j : Fin (n + 1)), (q : ℤ) ∣ C i j - t ^ (j : ℕ) * C i 0) (M : ℝ)
    (hbd : ∀ i j, |(C i j : ℝ)| ≤ M)
    (hM : ((n + 1).factorial : ℝ) * ((k : ℝ) * M ^ 2) ^ (n + 1) < (q : ℝ) ^ (2 * n)) :
    ∃ v : Fin (n + 1) → ℚ, v ≠ 0 ∧ (C.map (Int.cast : ℤ → ℚ)) *ᵥ v = 0 := by
  set G := Cᵀ * C with hG
  by_cases hdet : G.det = 0
  · have h0 : (G.map (Int.cast : ℤ → ℚ)).det = 0 := by
      rw [det_map_cast, hdet, Int.cast_zero]
    obtain ⟨v, hv, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    refine ⟨v, hv, ?_⟩
    set Cq := C.map (Int.cast : ℤ → ℚ)
    have hGq : G.map (Int.cast : ℤ → ℚ) = Cqᵀ * Cq := by
      ext a b
      simp [hG, Cq, Matrix.mul_apply]
    rw [hGq, ← Matrix.mulVec_mulVec] at hGv
    have : (Cq *ᵥ v) ⬝ᵥ (Cq *ᵥ v) = 0 := by
      have := congrArg (fun w => v ⬝ᵥ w) hGv
      simp only [dotProduct_zero] at this
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at this
      exact this
    exact dotProduct_self_eq_zero.mp this
  · exfalso
    have hdvd := dvd_det_gram C t q h
    rw [← hG] at hdvd
    have hge : (q : ℤ) ^ (2 * n) ≤ |G.det| := by
      have := Int.le_of_dvd (abs_pos.mpr hdet) ((dvd_abs _ _).mpr hdvd)
      exact this
    have hle : |(G.det : ℝ)| ≤ ((n + 1).factorial : ℝ) * ((k : ℝ) * M ^ 2) ^ (n + 1) := by
      have := abs_det_le_real G ((k : ℝ) * M ^ 2) ?_
      · simpa using this
      intro a b
      simp only [hG, Matrix.mul_apply, Matrix.transpose_apply]
      push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbd ⟨0, hk⟩ 0)
      calc ∑ i, |(C i a : ℝ) * C i b| ≤ ∑ _i : Fin k, M * M := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hbd i a) (hbd i b) (abs_nonneg _) hM0
        _ = (k : ℝ) * M ^ 2 := by simp [sq]
    have hge' : ((q : ℝ)) ^ (2 * n) ≤ |(G.det : ℝ)| := by
      have := (Int.cast_le (R := ℝ)).mpr hge
      rw [Int.cast_abs] at this
      exact_mod_cast this
    linarith

end Erdos404FactorialSums
