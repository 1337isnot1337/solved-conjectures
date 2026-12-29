import Conjectures.BukhGraphMultiplicity.Conjugates
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Chebyshev

/-!
# Diagonalization of real symmetric matrices

Elementary facts on the matrices `U diag(φ) Uᵀ` for a fixed orthogonal matrix `U`.
-/

namespace BukhGraphMultiplicity

open Matrix Finset

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix with eigenvector matrix `U` and eigenvalues `φ`. -/
def fcal (U : Matrix n n ℝ) (φ : n → ℝ) : Matrix n n ℝ := U * diagonal φ * Uᵀ

/-- Orthogonal diagonalization, together with the counts of eigenvalues. -/
theorem exists_spectral {A : Matrix n n ℝ} (hA : A.IsSymm) :
    ∃ (U : Matrix n n ℝ) (ev : n → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = fcal U ev ∧
      (∀ μ, #{i | ev i = μ} = mult A μ) ∧ #{i | ev i ≠ 0} = A.rank := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA
  have h1 := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h1
  have hst : ((star hH.eigenvectorUnitary : unitaryGroup n ℝ) : Matrix n n ℝ) =
      (hH.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
    rw [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨(hH.eigenvectorUnitary : Matrix n n ℝ), hH.eigenvalues, ?_, ?_, ?_, fun μ => ?_, ?_⟩
  · rw [← hst]; exact Unitary.coe_star_mul_self _
  · rw [← hst]; exact Unitary.coe_mul_star_self _
  · rw [fcal, ← hst]; exact h1
  · rw [mult_eq_rootMultiplicity hA, ← Polynomial.count_roots, hH.roots_charpoly_eq_eigenvalues,
      Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun i _ => eq_comm
  · rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]

variable {U : Matrix n n ℝ}

theorem fcal_apply (φ : n → ℝ) (i j : n) : fcal U φ i j = ∑ k, φ k * (U i k * U j k) := by
  rw [fcal, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_diagonal, transpose_apply]; ring

theorem fcal_isSymm (φ : n → ℝ) : (fcal U φ).IsSymm := by
  ext i j
  rw [transpose_apply, fcal_apply, fcal_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem fcal_add (φ ψ : n → ℝ) : fcal U (φ + ψ) = fcal U φ + fcal U ψ := by
  ext i j
  simp only [Matrix.add_apply, fcal_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem fcal_mul (hU : Uᵀ * U = 1) (φ ψ : n → ℝ) : fcal U φ * fcal U ψ = fcal U (φ * ψ) := by
  unfold fcal
  rw [Matrix.mul_assoc, Matrix.mul_assoc U, ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, hU,
    Matrix.one_mul, ← Matrix.mul_assoc (diagonal φ), diagonal_mul_diagonal, ← Matrix.mul_assoc]
  rfl

theorem fcal_one (hU' : U * Uᵀ = 1) : fcal U 1 = 1 := by
  rw [fcal, show diagonal (1 : n → ℝ) = 1 from diagonal_one, Matrix.mul_one, hU']

theorem fcal_pow (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (φ : n → ℝ) (k : ℕ) :
    fcal U φ ^ k = fcal U (φ ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, fcal_one hU']
  | succ k ih => rw [pow_succ, pow_succ, ih, fcal_mul hU]

theorem trace_fcal (hU : Uᵀ * U = 1) (φ : n → ℝ) : (fcal U φ).trace = ∑ k, φ k := by
  rw [fcal, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]

theorem sum_sq_fcal (hU : Uᵀ * U = 1) (φ : n → ℝ) :
    ∑ i, ∑ j, fcal U φ i j ^ 2 = ∑ k, φ k ^ 2 := by
  have h := trace_fcal hU (φ * φ)
  rw [← fcal_mul hU] at h
  rw [Matrix.trace] at h
  simp only [Matrix.diag_apply, Matrix.mul_apply, Pi.mul_apply] at h
  simp only [pow_two]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [← (fcal_isSymm φ).apply i j]

theorem row_sq (hU' : U * Uᵀ = 1) (i : n) : ∑ k, U i k ^ 2 = 1 := by
  have := congrFun (congrFun hU' i) i
  rw [Matrix.mul_apply, one_apply_eq] at this
  rw [← this]
  exact Finset.sum_congr rfl fun k _ => by rw [transpose_apply]; ring

theorem abs_fcal_le (hU' : U * Uᵀ = 1) {φ : n → ℝ} {L : ℝ} (hφ : ∀ k, |φ k| ≤ L) (i j : n) :
    |fcal U φ i j| ≤ L := by
  rcases isEmpty_or_nonempty n with h | ⟨⟨k₀⟩⟩
  · exact h.elim i
  have hL : 0 ≤ L := (abs_nonneg _).trans (hφ k₀)
  rw [fcal_apply]
  calc |∑ k, φ k * (U i k * U j k)| ≤ ∑ k, L * ((U i k ^ 2 + U j k ^ 2) / 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        refine mul_le_mul (hφ k) ?_ (abs_nonneg _) hL
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (U i k + U j k), sq_nonneg (U i k - U j k)]
    _ = L := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, row_sq hU', row_sq hU']
        ring

theorem sum_sq_mulVec_fcal (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) {φ : n → ℝ} {L : ℝ}
    (hφ : ∀ k, |φ k| ≤ L) (x : n → ℝ) :
    ∑ i, (fcal U φ *ᵥ x) i ^ 2 ≤ L ^ 2 * ∑ i, x i ^ 2 := by
  have key : ∀ (V : Matrix n n ℝ), Vᵀ * V = 1 → ∀ y, ∑ i, (V *ᵥ y) i ^ 2 = ∑ i, y i ^ 2 := by
    intro V hV y
    have : V *ᵥ y ⬝ᵥ V *ᵥ y = y ⬝ᵥ y := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hV, one_mulVec]
    simpa [dotProduct, pow_two] using this
  rw [fcal, ← mulVec_mulVec, ← mulVec_mulVec, key U hU, ← key Uᵀ (by rwa [transpose_transpose]) x,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hφ i)).1 (abs_le.1 (hφ i)).2) (sq_nonneg _)

/-- Cauchy–Schwarz on the nonzero eigenvalues. -/
theorem trace_sq_le {B : Matrix n n ℝ} (hB : B.IsSymm) :
    B.trace ^ 2 ≤ B.rank * ∑ i, ∑ j, B i j ^ 2 := by
  obtain ⟨U, ev, hU, -, h, -, hr⟩ := exists_spectral hB
  rw [← hr, h, trace_fcal hU, sum_sq_fcal hU]
  have h1 : ∑ k, ev k = ∑ k ∈ univ.filter (fun k => ev k ≠ 0), ev k :=
    (Finset.sum_filter_ne_zero _).symm
  rw [h1]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => ev k ^ 2)
    (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _

end BukhGraphMultiplicity
