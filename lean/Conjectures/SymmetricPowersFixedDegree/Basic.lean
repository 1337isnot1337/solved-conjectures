import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Realizable polynomials: definitions and elementary facts

A polynomial `g ∈ ℤ[X]` is *symmetrically realized* (`IsSymmCharpoly g`) if it is the
characteristic polynomial of a symmetric integer matrix of some order.  A polynomial `f` is
*realizable* if some positive power of `f` is symmetrically realized.

This file proves the elementary statements of the written proof:

* direct sums: realized polynomials are closed under products (`IsSymmCharpoly.mul`), hence a
  realization of `f ^ m` gives one of `f ^ (m * k)`;
* the order of a realizing matrix of `f ^ m` is `m * deg f` (`order_eq`);
* a leading coefficient other than `±1` is impossible (`leadingCoeff_eq_one_or_neg_one`), and
  negating `f` preserves realizability (`realizable_neg_iff`);
* given an exponent bound `B` in degree `d`, it suffices to test the single exponent `B !`
  (`realizable_iff_factorial`).
-/

namespace SymmetricPowersFixedDegree

open Polynomial Matrix

/-- `g` is the characteristic polynomial of a symmetric integer matrix of some order. -/
def IsSymmCharpoly (g : ℤ[X]) : Prop :=
  ∃ n : ℕ, ∃ A : Matrix (Fin n) (Fin n) ℤ, A.IsSymm ∧ A.charpoly = g

/-- `f` is *realizable*: some positive power of `f` is the characteristic polynomial of a
symmetric integer matrix. -/
def Realizable (f : ℤ[X]) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ IsSymmCharpoly (f ^ m)

/-- `B` bounds the least realizing exponent in degree `d`: every realizable monic integer
polynomial `f` of degree `d` has a symmetric realization of `f ^ m` for some `1 ≤ m ≤ B`. -/
def HasExponentBound (d B : ℕ) : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = d → Realizable f →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ B ∧ IsSymmCharpoly (f ^ m)

/-- **The fixed-degree theorem** (statement only, see `FORMALIZATION.md`): for every `d ≥ 1`
there is an exponent bound `B_d`.  Its proof is not formalized. -/
def FixedDegreeTheorem : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ B : ℕ, HasExponentBound d B

theorem isSymmCharpoly_one : IsSymmCharpoly 1 :=
  ⟨0, 0, by simp [Matrix.IsSymm], charpoly_isEmpty⟩

/-- Direct sums: the product of two symmetrically realized polynomials is realized by the
block diagonal matrix. -/
theorem IsSymmCharpoly.mul {g h : ℤ[X]} (hg : IsSymmCharpoly g) (hh : IsSymmCharpoly h) :
    IsSymmCharpoly (g * h) := by
  obtain ⟨n, A, hA, rfl⟩ := hg
  obtain ⟨k, B, hB, rfl⟩ := hh
  refine ⟨n + k, reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B), ?_, ?_⟩
  · exact (hA.fromBlocks (by simp) hB).submatrix _
  · rw [charpoly_reindex, charpoly_fromBlocks_zero₁₂]

theorem IsSymmCharpoly.pow {g : ℤ[X]} (hg : IsSymmCharpoly g) (k : ℕ) :
    IsSymmCharpoly (g ^ k) := by
  induction k with
  | zero => simpa using isSymmCharpoly_one
  | succ k ih => rw [pow_succ]; exact ih.mul hg

/-- A realization of `f ^ m` gives one of `f ^ (m * k)`. -/
theorem IsSymmCharpoly.pow_mul {f : ℤ[X]} {m : ℕ} (h : IsSymmCharpoly (f ^ m)) (k : ℕ) :
    IsSymmCharpoly (f ^ (m * k)) := by
  rw [_root_.pow_mul]; exact h.pow k

/-- The order of a symmetric integer matrix realizing `f ^ m`, `f` monic, is `m * deg f`. -/
theorem order_eq {f : ℤ[X]} (hf : f.Monic) {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.charpoly = f ^ m) : n = m * f.natDegree := by
  have h := charpoly_natDegree_eq_dim A
  rw [hA, hf.natDegree_pow, Fintype.card_fin] at h
  exact h.symm

/-- If a positive power of an integer polynomial is a characteristic polynomial of an integer
matrix, its leading coefficient is `1` or `-1`. -/
theorem leadingCoeff_eq_one_or_neg_one {f : ℤ[X]} {m n : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.charpoly = f ^ m) :
    f.leadingCoeff = 1 ∨ f.leadingCoeff = -1 := by
  have h : f.leadingCoeff ^ m = 1 := by
    rw [← leadingCoeff_pow, ← hA]; exact (charpoly_monic A).leadingCoeff
  have hu : IsUnit f.leadingCoeff := IsUnit.of_pow_eq_one h (by omega)
  exact Int.isUnit_iff.mp hu

/-- A realizable integer polynomial is monic up to sign. -/
theorem Realizable.monic_or_neg_monic {f : ℤ[X]} (h : Realizable f) :
    f.Monic ∨ (-f).Monic := by
  obtain ⟨m, hm, n, A, -, hA⟩ := h
  rcases leadingCoeff_eq_one_or_neg_one hm hA with h1 | h1
  · exact Or.inl h1
  · right; rw [Monic, leadingCoeff_neg, h1, neg_neg]

/-- Negation preserves realizability (possibly doubling the exponent). -/
theorem realizable_neg_iff (f : ℤ[X]) : Realizable (-f) ↔ Realizable f := by
  have key : ∀ g : ℤ[X], Realizable g → Realizable (-g) := by
    rintro g ⟨m, hm, hg⟩
    refine ⟨m * 2, by omega, ?_⟩
    rw [Even.neg_pow ⟨m, by ring⟩]
    exact hg.pow_mul 2
  exact ⟨fun h ↦ by simpa using key _ h, key f⟩

/-- Given an exponent bound `B` in degree `d`, a monic `f` of degree `d` is realizable iff
`f ^ (B !)` is the characteristic polynomial of a symmetric integer matrix. -/
theorem realizable_iff_factorial {d B : ℕ} (hB : HasExponentBound d B) {f : ℤ[X]}
    (hf : f.Monic) (hd : f.natDegree = d) :
    Realizable f ↔ IsSymmCharpoly (f ^ B.factorial) := by
  constructor
  · intro h
    obtain ⟨m, hm1, hmB, hm⟩ := hB f hf hd h
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hm1 hmB
    rw [hk]; exact hm.pow_mul k
  · intro h
    exact ⟨_, Nat.factorial_pos B, h⟩

end SymmetricPowersFixedDegree
