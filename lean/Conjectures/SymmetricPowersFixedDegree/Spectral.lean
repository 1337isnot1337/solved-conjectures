import Conjectures.SymmetricPowersFixedDegree.Basic
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Real roots and entry bounds

* `realizable_roots_real`: every complex root of a realizable polynomial is real.
* `abs_entry_le`: if `f ^ m` (`m ≥ 1`) is the characteristic polynomial of a symmetric integer
  matrix `A`, every entry of `A` is bounded in absolute value by any bound for the moduli of the
  real roots of `f` ("every entry is bounded by the largest modulus of a root, by symmetry").
-/

namespace SymmetricPowersFixedDegree

open Polynomial Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem isHermitian_map {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι ℤ} (hA : A.IsSymm) :
    (A.map (algebraMap ℤ 𝕜)).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  simp only [map_apply, algebraMap_int_eq, eq_intCast, star_intCast]
  rw [hA.apply i j]

theorem charpoly_map_eq {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι ℤ} {f : ℤ[X]} {m : ℕ}
    (h : A.charpoly = f ^ m) :
    (A.map (algebraMap ℤ 𝕜)).charpoly = (f.map (algebraMap ℤ 𝕜)) ^ m := by
  rw [charpoly_map, h, Polynomial.map_pow]

/-- The eigenvalues of a realizing matrix are roots of `f`. -/
theorem eigenvalue_root {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι ℤ} (hA : A.IsSymm) {f : ℤ[X]}
    {m : ℕ} (hm : 1 ≤ m) (h : A.charpoly = f ^ m) (i : ι) :
    aeval ((isHermitian_map (𝕜 := 𝕜) hA).eigenvalues i : 𝕜) f = 0 := by
  have h1 := (isHermitian_map (𝕜 := 𝕜) hA).charpoly_eq
  rw [charpoly_map_eq h] at h1
  have h2 := congrArg (eval ((isHermitian_map (𝕜 := 𝕜) hA).eigenvalues i : 𝕜)) h1
  rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), eval_pow] at h2
  rw [aeval_def, eval₂_eq_eval_map]
  exact pow_eq_zero_iff (by omega) |>.mp h2

/-- All complex roots of the characteristic polynomial power are eigenvalues, hence real. -/
theorem roots_real_of_charpoly {A : Matrix ι ι ℤ} (hA : A.IsSymm) {f : ℤ[X]} {m : ℕ}
    (hm : 1 ≤ m) (h : A.charpoly = f ^ m) (z : ℂ) (hz : aeval z f = 0) : z.im = 0 := by
  have h1 := (isHermitian_map (𝕜 := ℂ) hA).charpoly_eq
  rw [charpoly_map_eq h] at h1
  have h2 := congrArg (eval z) h1
  rw [eval_pow, ← eval₂_eq_eval_map, ← aeval_def, hz, zero_pow (by omega), eval_prod] at h2
  obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp h2.symm
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hk
  rw [hk]; simp

/-- **Real roots.**  Every complex root of a realizable polynomial is real. -/
theorem realizable_roots_real {f : ℤ[X]} (h : Realizable f) (z : ℂ) (hz : aeval z f = 0) :
    z.im = 0 := by
  obtain ⟨m, hm, n, A, hA, hc⟩ := h
  exact roots_real_of_charpoly hA hm hc z hz

/-- **Entry bound.**  If `A` is a symmetric integer matrix with characteristic polynomial
`f ^ m`, `m ≥ 1`, and every real root `x` of `f` satisfies `|x| ≤ R`, then `|A i j| ≤ R`. -/
theorem abs_entry_le {A : Matrix ι ι ℤ} (hA : A.IsSymm) {f : ℤ[X]} {m : ℕ} (hm : 1 ≤ m)
    (h : A.charpoly = f ^ m) {R : ℝ} (hR : ∀ x : ℝ, aeval x f = 0 → |x| ≤ R) (i j : ι) :
    |(A i j : ℝ)| ≤ R := by
  set A' := A.map (algebraMap ℤ ℝ) with hA'def
  have hH : A'.IsHermitian := isHermitian_map hA
  set ev := hH.eigenvalues
  have hev : ∀ k, |ev k| ≤ R := fun k ↦ hR _ (eigenvalue_root hA hm h k)
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hUs : star U * U = 1 := Unitary.coe_star_mul_self _
  have hsU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : A' = U * diagonal ev * star U := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [RCLike.ofReal_real_eq_id] using this
  have hdiag : ∀ d : ι → ℝ, (U * diagonal d * star U) i i = ∑ k, U i k ^ 2 * d k := by
    intro d
    rw [mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_diagonal, star_apply, star_trivial]; ring
  have hsq : A' * A' = U * diagonal (fun k ↦ ev k ^ 2) * star U := by
    have : diagonal (fun k ↦ ev k ^ 2) = diagonal ev * diagonal ev := by
      rw [diagonal_mul_diagonal]; congr 1; funext k; ring
    rw [this, hspec]
    calc U * diagonal ev * star U * (U * diagonal ev * star U)
        = U * diagonal ev * (star U * U) * diagonal ev * star U := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUs, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hrow : ∑ k, U i k ^ 2 = 1 := by
    have := hdiag (fun _ ↦ 1)
    rw [diagonal_one, Matrix.mul_one, hsU] at this
    simpa using this.symm
  have hAA : (A' * A') i i = ∑ k, A' i k ^ 2 := by
    rw [mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have : A' k i = A' i k := by simp [hA'def, hA.apply i k]
    rw [this]; ring
  have h1 : A' i j ^ 2 ≤ ∑ k, A' i k ^ 2 :=
    Finset.single_le_sum (f := fun k ↦ A' i k ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hev i)
  have h2 : ∑ k, U i k ^ 2 * ev k ^ 2 ≤ ∑ k, U i k ^ 2 * R ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [sq_le_sq, abs_of_nonneg hR0]; exact hev k
  rw [← Finset.sum_mul, hrow, one_mul, ← hdiag, ← hsq, hAA] at h2
  have h3 : A' i j ^ 2 ≤ R ^ 2 := h1.trans h2
  rw [sq_le_sq, abs_of_nonneg hR0] at h3
  simpa [hA'def] using h3

end SymmetricPowersFixedDegree
