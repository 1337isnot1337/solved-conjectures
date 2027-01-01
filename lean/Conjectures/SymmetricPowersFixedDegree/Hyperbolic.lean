import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Isotropic graphs for eight copies of the unit form (PROOF.md, §2)

* `neg_one_eq_sum_four_sq`: `-1` is a sum of four squares in `ℤ_[p]` for every prime `p`
  (two squares modulo an odd `p`, lifted by Hensel; `-7 + 1 + 1 + 4` for `p = 2`).
* `quatMat_transpose_mul`: the four-square identity, `Uᵀ U = (a² + b² + c² + d²) I₄`.
* `exists_neg_one_form`: a matrix `U` over `ℤ_[p]` with `Uᵀ U = -I₄`.
* `graph_isotropic`: the graph `{(x, U x)}` is totally isotropic for the unit form in eight
  variables; `graph_pairing`: the graphs of `U` and `-U` pair by `2 I₄`, which is integral
  unimodular for odd `p`.
-/

namespace SymmetricPowersFixedDegree

open Polynomial Matrix

/-- The matrix of left multiplication by the quaternion `a + b i + c j + d k`. -/
def quatMat {R : Type*} [CommRing R] (a b c d : R) : Matrix (Fin 4) (Fin 4) R :=
  !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]

/-- The four-square identity in matrix form. -/
theorem quatMat_transpose_mul {R : Type*} [CommRing R] (a b c d : R) :
    (quatMat a b c d)ᵀ * quatMat a b c d = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (1 : Matrix _ _ R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

section Padic

variable (p : ℕ) [hp : Fact p.Prime]

private theorem norm_lt_one_iff (z : ℤ_[p]) : ‖z‖ < 1 ↔ PadicInt.toZMod z = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

/-- `-1` is a sum of four squares in `ℤ_[p]`, for every prime `p`. -/
theorem neg_one_eq_sum_four_sq : ∃ a b c d : ℤ_[p], a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1 := by
  by_cases h2 : p = 2
  · subst h2
    let P : ℤ_[2][X] := X ^ 2 + C 7
    have hP : ∀ z, P.eval z = z ^ 2 + 7 := fun z ↦ by simp [P]
    have hd : P.derivative.eval 1 = 2 := by
      simp [P]; norm_num
    obtain ⟨z, hz, -, -⟩ := hensels_lemma (F := P) (a := (1 : ℤ_[2])) (by
      change ‖P.eval 1‖ < ‖P.derivative.eval 1‖ ^ 2
      rw [hd, hP]
      have h8 : (1 : ℤ_[2]) ^ 2 + 7 = ((2 : ℕ) : ℤ_[2]) ^ 3 := by norm_num
      have h2' : (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by norm_num
      rw [h8, h2', PadicInt.norm_p_pow, PadicInt.norm_p]
      norm_num)
    change P.eval z = 0 at hz
    rw [hP] at hz
    refine ⟨z, 1, 1, 2, ?_⟩
    linear_combination hz
  · obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
    have hodd : (2 : ZMod p) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
    -- choose the nonzero one of `a, b`
    obtain ⟨a, b, hab, ha⟩ : ∃ a b : ZMod p, a ^ 2 + b ^ 2 = -1 ∧ a ≠ 0 := by
      by_cases ha : a = 0
      · refine ⟨b, a, by rw [← hab]; ring, ?_⟩
        rintro rfl
        subst ha
        simp at hab
      · exact ⟨a, b, hab, ha⟩
    obtain ⟨A, hA⟩ : ∃ A : ℤ_[p], PadicInt.toZMod A = a :=
      ⟨(a.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
    obtain ⟨B, hB⟩ : ∃ B : ℤ_[p], PadicInt.toZMod B = b :=
      ⟨(b.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
    let P : ℤ_[p][X] := X ^ 2 + C (B ^ 2 + 1)
    have hP : ∀ z, P.eval z = z ^ 2 + (B ^ 2 + 1) := fun z ↦ by simp [P]
    have hd : P.derivative.eval A = 2 * A := by
      simp only [P, derivative_add, derivative_C, add_zero, derivative_X_pow]
      simp
    have hnd : ‖P.derivative.eval A‖ = 1 := by
      rw [hd]
      refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h ↦ ?_)
      rw [norm_lt_one_iff, map_mul, hA, map_ofNat] at h
      exact mul_ne_zero hodd ha h
    obtain ⟨z, hz, -, -⟩ := hensels_lemma (F := P) (a := A) (by
      change ‖P.eval A‖ < ‖P.derivative.eval A‖ ^ 2
      rw [hnd, one_pow, norm_lt_one_iff, hP]
      simp only [map_add, map_pow, hA, hB, map_one]
      rw [← add_assoc, hab, neg_add_cancel])
    change P.eval z = 0 at hz
    rw [hP] at hz
    exact ⟨z, B, 0, 0, by linear_combination hz⟩

/-- There is a `4 × 4` matrix `U` over `ℤ_[p]` with `Uᵀ U = -I₄`. -/
theorem exists_neg_one_form : ∃ U : Matrix (Fin 4) (Fin 4) ℤ_[p], Uᵀ * U = -1 := by
  obtain ⟨a, b, c, d, h⟩ := neg_one_eq_sum_four_sq p
  exact ⟨quatMat a b c d, by rw [quatMat_transpose_mul, h, neg_one_smul]⟩

end Padic

section Graph

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- If `Uᵀ U = -1`, the graph `{(x, U x)}` is totally isotropic for the unit form
`(x, y) · (x', y') = x · x' + y · y'`. -/
theorem graph_isotropic {U : Matrix n n R} (hU : Uᵀ * U = -1) (x y : n → R) :
    x ⬝ᵥ y + (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = 0 := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hU]
  simp [vecMul_neg]

/-- If `Uᵀ U = -1`, the graphs of `U` and `-U` pair by `2 · (x · y)`. -/
theorem graph_pairing {U : Matrix n n R} (hU : Uᵀ * U = -1) (x y : n → R) :
    x ⬝ᵥ y + (U *ᵥ x) ⬝ᵥ ((-U) *ᵥ y) = 2 * (x ⬝ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, Matrix.mul_neg, hU, neg_neg,
    vecMul_one]
  ring

end Graph

end SymmetricPowersFixedDegree
