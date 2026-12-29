import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# A unimodular lattice stable under multiplication

Let `S` be a positive definite symmetric integer matrix of odd determinant and let `C` be an
integer matrix for which `S * C` is symmetric. On four copies of the lattice with Gram matrix `S`
we pass to a larger unimodular lattice, stable under `C`, in the same rational space.  The Gram
matrix is `gram S E a b` and the operator is `oper C`.
-/

namespace BukhGraphMultiplicity

open Matrix

/-! ### Sums of two squares next to a multiple of an odd number -/

theorem exists_sq_add_sq_prime_pow (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) :
    ∃ a b : ℤ, (p : ℤ) ^ e ∣ a ^ 2 + b ^ 2 + 1 := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  suffices h : ∀ e : ℕ, ∃ a b : ℤ, ¬ (p : ℤ) ∣ a ∧ (p : ℤ) ^ (e + 1) ∣ a ^ 2 + b ^ 2 + 1 by
    obtain ⟨a, b, -, h⟩ := h e
    exact ⟨a, b, (pow_dvd_pow _ (Nat.le_succ e)).trans h⟩
  intro e
  induction e with
  | zero =>
    have := Fact.mk hp
    obtain ⟨a, b, h⟩ := ZMod.sq_add_sq p (-1)
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
    have h' : (p : ℤ) ∣ a ^ 2 + b ^ 2 + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [h]
      simp
    by_cases ha : (p : ℤ) ∣ a
    · refine ⟨b, a, fun hb => ?_, by simpa [add_comm, add_left_comm] using h'⟩
      have h1 : (p : ℤ) ∣ 1 :=
        (dvd_add_right (dvd_add (dvd_pow ha two_ne_zero) (dvd_pow hb two_ne_zero))).1 h'
      exact hpi.not_dvd_one h1
    · exact ⟨a, b, ha, by simpa using h'⟩
  | succ e ih =>
    obtain ⟨a, b, ha, t, ht⟩ := ih
    have h2a : ¬ (p : ℤ) ∣ 2 * a := fun h => by
      rcases hpi.dvd_or_dvd h with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast h))
      · exact ha h
    obtain ⟨u, v, huv⟩ : IsCoprime (p : ℤ) (2 * a) := (Prime.coprime_iff_not_dvd hpi).2 h2a
    refine ⟨a + p ^ (e + 1) * (-t * v), b, fun h => ha ?_, u * t + p ^ e * (t * v) ^ 2, ?_⟩
    · exact (dvd_add_left ((dvd_pow_self _ (Nat.succ_ne_zero e)).mul_right _)).1 h
    · linear_combination ht - (p : ℤ) ^ (e + 1) * t * huv

theorem exists_sq_add_sq (D : ℕ) (hD : Odd D) : ∃ a b : ℤ, (D : ℤ) ∣ a ^ 2 + b ^ 2 + 1 := by
  induction D using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hD) (by simp [Nat.even_pow, hn.ne'])
    simpa using exists_sq_add_sq_prime_pow p hp hp2 n
  | zero => simp at hD
  | one => exact ⟨0, 0, by simp⟩
  | coprime m n hm hn hmn ihm ihn =>
    obtain ⟨hm', hn'⟩ := Nat.odd_mul.1 hD
    obtain ⟨a, b, h⟩ := ihm hm'
    obtain ⟨a', b', h'⟩ := ihn hn'
    have hc : IsCoprime (m : ℤ) n := Nat.isCoprime_iff_coprime.2 hmn
    obtain ⟨u, v, huv⟩ := id hc
    refine ⟨a * (v * n) + a' * (u * m), b * (v * n) + b' * (u * m), ?_⟩
    rw [Nat.cast_mul]
    refine hc.mul_dvd ?_ ?_
    · have e : (a * (v * n) + a' * (u * m)) ^ 2 + (b * (v * n) + b' * (u * m)) ^ 2 + 1 =
        (a ^ 2 + b ^ 2 + 1) + m * (u * ((a' - a) * (2 * a + (a' - a) * (u * m)) +
          (b' - b) * (2 * b + (b' - b) * (u * m)))) := by
        rw [show v * (n : ℤ) = 1 - u * m by linear_combination huv]; ring
      rw [e]; exact dvd_add h (dvd_mul_right _ _)
    · have e : (a * (v * n) + a' * (u * m)) ^ 2 + (b * (v * n) + b' * (u * m)) ^ 2 + 1 =
        (a' ^ 2 + b' ^ 2 + 1) + n * (v * ((a - a') * (2 * a' + (a - a') * (v * n)) +
          (b - b') * (2 * b' + (b - b') * (v * n)))) := by
        rw [show u * (m : ℤ) = 1 - v * n by linear_combination huv]; ring
      rw [e]; exact dvd_add h' (dvd_mul_right _ _)

/-! ### Rational orthogonal frames -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A positive definite integral form has an orthogonal family of integral vectors. -/
theorem exists_diag (S : Matrix ι ι ℤ) (hS : S.IsSymm)
    (hpos : ∀ x : ι → ℚ, x ≠ 0 → 0 < x ⬝ᵥ (S.map (Int.cast : ℤ → ℚ)) *ᵥ x) :
    ∃ (V : Matrix ι ι ℤ) (a : ι → ℕ), (∀ i, a i ≠ 0) ∧
      Vᵀ * S * V = diagonal fun i => (a i : ℤ) := by
  set SQ := S.map (Int.cast : ℤ → ℚ) with hSQ
  let B : LinearMap.BilinForm ℚ (ι → ℚ) := Matrix.toBilin' SQ
  have hB : ∀ x y, B x y = x ⬝ᵥ SQ *ᵥ y := fun x y => Matrix.toBilin'_apply' _ _ _
  have hsymm : LinearMap.IsSymm B := ⟨fun x y => by
    have hSQs : SQᵀ = SQ := by rw [hSQ, ← Matrix.transpose_map, hS.eq]
    rw [RingHom.id_apply, hB, hB, dotProduct_mulVec, ← mulVec_transpose, hSQs, dotProduct_comm]⟩
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  let e : ι ≃ Fin (Module.finrank ℚ (ι → ℚ)) :=
    (Fintype.equivFinOfCardEq (by simp) )
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : ι × ι => v (e p.2) p.1)
  choose V hV using hb
  have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hV' : ∀ i j, (V (i, j) : ℚ) = (b : ℤ) * v (e j) i := fun i j => by
    simpa using hV (i, j)
  have key : ∀ i j, (((Matrix.of fun i j => V (i, j))ᵀ * S * (Matrix.of fun i j => V (i, j))) i j : ℚ)
      = (b : ℤ) ^ 2 * B (v (e i)) (v (e j)) := fun i j => by
    rw [hB, Matrix.mul_assoc]
    simp only [Matrix.mul_apply, dotProduct, mulVec, transpose_apply, of_apply, Int.cast_sum,
      Int.cast_mul, hV', hSQ, map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hpos' : ∀ i, 0 < ((Matrix.of fun i j => V (i, j))ᵀ * S * (Matrix.of fun i j => V (i, j))) i i :=
    fun i => by
      have h1 : 0 < B (v (e i)) (v (e i)) := by rw [hB]; exact hpos _ (v.ne_zero _)
      have h2 : (0 : ℚ) < (b : ℤ) ^ 2 := by positivity
      have := key i i
      exact_mod_cast this ▸ mul_pos h2 h1
  refine ⟨Matrix.of fun i j => V (i, j), fun i => (((Matrix.of fun i j => V (i, j))ᵀ * S *
    (Matrix.of fun i j => V (i, j))) i i).toNat, fun i => ?_, ?_⟩
  · have := hpos' i; dsimp only; omega
  · ext i j
    rw [diagonal_apply]
    split_ifs with h
    · subst h
      rw [Int.toNat_of_nonneg (hpos' i).le]
    · have h1 : B (v (e i)) (v (e j)) = 0 := hv (fun h' => h (e.injective h'))
      have := key i j
      rw [h1, mul_zero] at this
      exact_mod_cast this

/-- Four copies of an index set. -/
abbrev Four (ι : Type*) := (ι ⊕ ι) ⊕ (ι ⊕ ι)

/-- Four copies of a matrix along the diagonal, in two steps. -/
abbrev two (S : Matrix ι ι ℤ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks S 0 0 S

/-- The two by two rotation block with entries `a`, `b`. -/
abbrev rot (ι : Type*) [Fintype ι] [DecidableEq ι] (a b : ℤ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ :=
  fromBlocks (a • 1) (b • 1) (-(b • 1)) (a • 1)

/-- The Gram matrix of the enlarged lattice. -/
def gram (S E : Matrix ι ι ℤ) (a b : ℤ) : Matrix (Four ι) (Four ι) ℤ :=
  fromBlocks (two E) (rot ι a b) (rot ι a b)ᵀ (two S)

/-- The inverse of `gram`. -/
def gramInv (S E : Matrix ι ι ℤ) (a b : ℤ) : Matrix (Four ι) (Four ι) ℤ :=
  fromBlocks (two S) (-rot ι a b) (-(rot ι a b)ᵀ) (two E)

/-- The operator on the enlarged lattice induced by four copies of `C`. -/
def oper (C : Matrix ι ι ℤ) : Matrix (Four ι) (Four ι) ℤ :=
  fromBlocks (two Cᵀ) 0 0 (two C)

theorem gram_isSymm {S E : Matrix ι ι ℤ} (hS : S.IsSymm) (hE : E.IsSymm) (a b : ℤ) :
    (gram S E a b).IsSymm := by
  unfold gram Matrix.IsSymm
  simp only [fromBlocks_transpose, transpose_transpose, hS.eq, hE.eq, transpose_zero]

theorem gram_mul_gramInv {S E : Matrix ι ι ℤ} {a b : ℤ}
    (h : E * S = (a ^ 2 + b ^ 2 + 1) • (1 : Matrix ι ι ℤ))
    (h' : S * E = (a ^ 2 + b ^ 2 + 1) • (1 : Matrix ι ι ℤ)) :
    gram S E a b * gramInv S E a b = 1 := by
  unfold gram gramInv
  simp only [fromBlocks_multiply, fromBlocks_transpose, fromBlocks_neg, fromBlocks_add, h, h',
    transpose_smul, transpose_one, transpose_neg, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]
  rw [← fromBlocks_one, ← fromBlocks_one]
  congr 1 <;> (try rw [← fromBlocks_zero]) <;> congr 1 <;> module

theorem gram_mul_oper_isSymm {S E C : Matrix ι ι ℤ} (hS : S.IsSymm)
    (hC : S * C = Cᵀ * S) (hE : C * E = E * Cᵀ) (hEs : E.IsSymm) (a b : ℤ) :
    (gram S E a b * oper C).IsSymm := by
  unfold gram oper Matrix.IsSymm
  simp only [fromBlocks_multiply, fromBlocks_transpose, transpose_mul,
    transpose_smul, transpose_one, transpose_neg, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, transpose_zero, transpose_transpose, hS.eq, hEs.eq, hC, hE,
    Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul]

/-- The rational space of the enlarged lattice is a sum of `4 * card ι` squares, written with
integral vectors of a common norm `k²`. -/
theorem exists_frame {S E : Matrix ι ι ℤ} (hS : S.IsSymm)
    (hpos : ∀ x : ι → ℚ, x ≠ 0 → 0 < x ⬝ᵥ (S.map (Int.cast : ℤ → ℚ)) *ᵥ x) {a b : ℤ}
    (h : E * S = (a ^ 2 + b ^ 2 + 1) • (1 : Matrix ι ι ℤ)) :
    ∃ (W : Matrix (Four ι) (Four ι) ℤ) (k : ℤ), k ≠ 0 ∧
      Wᵀ * gram S E a b * W = k ^ 2 • (1 : Matrix (Four ι) (Four ι) ℤ) := by
  obtain ⟨V, n, hn, hV⟩ := exists_diag S hS hpos
  let P : Matrix (Four ι) (Four ι) ℤ := fromBlocks (two S) 0 (-(rot ι a b)ᵀ) 1
  have hP0 : gram S E a b * P = fromBlocks 1 (rot ι a b) 0 (two S) := by
    unfold gram P
    rw [← fromBlocks_one, ← fromBlocks_zero]
    simp only [fromBlocks_multiply, fromBlocks_transpose, fromBlocks_neg, fromBlocks_add, h,
      transpose_smul, transpose_one, transpose_neg, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    congr 1 <;> congr 1 <;> module
  have hP : Pᵀ * gram S E a b * P = fromBlocks (two S) 0 0 (two S) := by
    rw [Matrix.mul_assoc, hP0]
    unfold P
    rw [← fromBlocks_one, ← fromBlocks_zero]
    simp only [fromBlocks_multiply, fromBlocks_transpose, fromBlocks_neg, fromBlocks_add,
      transpose_smul, transpose_one, transpose_neg, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, transpose_zero, hS.eq]
    congr 1 <;> congr 1 <;> module
  choose p q r s hpq using fun i => Nat.sum_four_squares (n i)
  let c : ι → ℤ := fun i => ∏ j ∈ Finset.univ.erase i, (n j : ℤ)
  let k : ℤ := ∏ j, (n j : ℤ)
  have hc : ∀ i, c i * n i = k := fun i => Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  let D : (ι → ℤ) → Matrix ι ι ℤ := fun x => diagonal x
  let U : Matrix (Four ι) (Four ι) ℤ := fromBlocks
    (fromBlocks (D fun i => c i * p i) (D fun i => -(c i * q i))
      (D fun i => c i * q i) (D fun i => c i * p i))
    (fromBlocks (D fun i => -(c i * r i)) (D fun i => -(c i * s i))
      (D fun i => -(c i * s i)) (D fun i => c i * r i))
    (fromBlocks (D fun i => c i * r i) (D fun i => c i * s i)
      (D fun i => c i * s i) (D fun i => -(c i * r i)))
    (fromBlocks (D fun i => c i * p i) (D fun i => -(c i * q i))
      (D fun i => c i * q i) (D fun i => c i * p i))
  let V4 : Matrix (Four ι) (Four ι) ℤ := fromBlocks (two V) 0 0 (two V)
  let N := diagonal fun i => (n i : ℤ)
  have hV4 : V4ᵀ * fromBlocks (two S) 0 0 (two S) * V4 = fromBlocks (two N) 0 0 (two N) := by
    unfold V4 N
    simp only [fromBlocks_multiply, fromBlocks_transpose, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, transpose_zero, hV]
  have hU : Uᵀ * fromBlocks (two N) 0 0 (two N) * U = k ^ 2 • (1 : Matrix (Four ι) (Four ι) ℤ) := by
    unfold U N D
    rw [← fromBlocks_one, ← fromBlocks_one]
    simp only [fromBlocks_multiply, fromBlocks_transpose, Matrix.mul_zero,
      add_zero, zero_add, diagonal_transpose, diagonal_mul_diagonal, diagonal_add,
      fromBlocks_add, fromBlocks_smul, smul_zero]
    have h1 : k ^ 2 • (1 : Matrix ι ι ℤ) = diagonal fun _ => k ^ 2 := by
      ext i j; simp [diagonal_apply, Matrix.one_apply]
    rw [h1, ← fromBlocks_zero, ← diagonal_zero]
    have h2 : ∀ i, (p i : ℤ) ^ 2 + q i ^ 2 + r i ^ 2 + s i ^ 2 = n i := fun i => by
      exact_mod_cast hpq i
    congr 1 <;> congr 1 <;> congr 1 <;> funext i <;>
      first
      | (rw [← hc i, ← h2 i]; ring)
      | ring
  refine ⟨P * V4 * U, k, Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast hn i, ?_⟩
  rw [← hU, ← hV4, ← hP]
  simp only [transpose_mul, Matrix.mul_assoc]

end BukhGraphMultiplicity
