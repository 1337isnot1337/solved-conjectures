import Mathlib
import Definitions.Def_Prove2MeHadamard2396Automorphism

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
the modules lean/Conjectures/HadamardAutomorphism*.lean in the import closure of
HadamardAutomorphismGroup.lean (https://github.com/1337isnot1337/solved-conjectures), curated by
OpenAI Codex and Cinna Davis (results/hadamard-2396/AUTOMORPHISMS.md). The sign-removal step
follows Kantor, "Automorphism groups of Hadamard matrices". Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: the modules merged into one file in dependency order (imports removed, each
module wrapped in its own `section`); `set_option autoImplicit false` added. Backports for the
older Mathlib: the `signedLift` inverse proofs use `Int.units_mul_self`; `ite_eq_right h` ->
`if_neg h`; `isIntegral_ratCast_iff` replaced by `eq_ratCast` and `isIntegral_algebraMap_iff`;
in `embedding_gram` the product is type-ascribed as `Matrix I I R` (to avoid the CStarMatrix
default `HMul` instance) and the entry computation is written out (`Fintype.sum_option`,
`Finset.sum_eq_single`). New: the namespace `HadamardBridge` (the real sign matrix of the Boolean
matrix is Hadamard with the source's hypotheses; preserving `SignedAction`s are in bijection with
the source's subgroup `signedHadamardAut`) and the final `solution`, which applies
`hadamard_automorphism_card_not_dvd_479`.
-/

set_option autoImplicit false

-- ===== from lean/Conjectures/HadamardAutomorphismPermutation.lean =====
section
/-!
# Removing signs from odd-order signed permutations

The action is on an index together with a sign. Its order assumption is an
equality of actual permutations, rather than an assumption about a desired
normal form. The resulting diagonal conjugator is an explicit product.
-/

namespace HadamardAutomorphism

open scoped BigOperators

variable {ι : Type*}

/-- A signed permutation acting on indices with an attached integer unit. -/
def signedLift (σ : Equiv.Perm ι) (s : ι → ℤˣ) : Equiv.Perm (ι × ℤˣ) where
  toFun x := (σ x.1, s x.1 * x.2)
  invFun x := (σ.symm x.1, (s (σ.symm x.1))⁻¹ * x.2)
  left_inv x := by simp [← mul_assoc, Int.units_mul_self]
  right_inv x := by simp [← mul_assoc, Int.units_mul_self]

@[simp] theorem signedLift_apply (σ : Equiv.Perm ι) (s : ι → ℤˣ) (i : ι) (u : ℤˣ) :
    signedLift σ s (i, u) = (σ i, s i * u) := rfl

/-- The product of signs encountered during `k` steps. -/
def signTransport (σ : Equiv.Perm ι) (s : ι → ℤˣ) : ℕ → ι → ℤˣ
  | 0, _ => 1
  | k + 1, i => s i * signTransport σ s k (σ i)

@[simp] theorem signTransport_zero (σ : Equiv.Perm ι) (s : ι → ℤˣ) (i : ι) :
    signTransport σ s 0 i = 1 := rfl

@[simp] theorem signTransport_succ (σ : Equiv.Perm ι) (s : ι → ℤˣ) (k : ℕ) (i : ι) :
    signTransport σ s (k + 1) i = s i * signTransport σ s k (σ i) := rfl

theorem signedLift_pow_apply (σ : Equiv.Perm ι) (s : ι → ℤˣ)
    (k : ℕ) (i : ι) (u : ℤˣ) :
    (signedLift σ s ^ k) (i, u) = ((σ ^ k) i, signTransport σ s k i * u) := by
  induction k generalizing i u with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, signedLift_apply, ih]
    simp only [pow_succ, Equiv.Perm.mul_apply, signTransport_succ]
    congr 1
    ac_rfl

theorem signedLift_pow_eq_one_imp (σ : Equiv.Perm ι) (s : ι → ℤˣ) (q : ℕ)
    (h : signedLift σ s ^ q = 1) :
    σ ^ q = 1 ∧ ∀ i, signTransport σ s q i = 1 := by
  have hi (i : ι) := congrArg (fun e : Equiv.Perm (ι × ℤˣ) => e (i, 1)) h
  simp only [signedLift_pow_apply, mul_one, Equiv.Perm.one_apply] at hi
  constructor
  · ext i
    exact congrArg Prod.fst (hi i)
  · intro i
    exact congrArg Prod.snd (hi i)

theorem int_unit_mul_self (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem int_unit_pow_odd (u : ℤˣ) {q : ℕ} (hq : Odd q) : u ^ q = u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · exact hq.neg_one_pow

/-- An explicit diagonal sign used to conjugate the action. -/
def diagonalNormalizer (σ : Equiv.Perm ι) (s : ι → ℤˣ) (q : ℕ) (i : ι) : ℤˣ :=
  ∏ k ∈ Finset.range q, signTransport σ s k i

theorem diagonalNormalizer_shift (σ : Equiv.Perm ι) (s : ι → ℤˣ) {q : ℕ}
    (hq : Odd q) (ht : ∀ i, signTransport σ s q i = 1) (i : ι) :
    s i * diagonalNormalizer σ s q (σ i) = diagonalNormalizer σ s q i := by
  have hp : (∏ k ∈ Finset.range q, signTransport σ s (k + 1) i) =
      ∏ k ∈ Finset.range q, signTransport σ s k i := by
    have h := Finset.prod_range_succ' (fun k => signTransport σ s k i) q
    rw [Finset.prod_range_succ, ht, signTransport_zero, mul_one, mul_one] at h
    exact h.symm
  simpa only [signTransport_succ, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, int_unit_pow_odd _ hq, diagonalNormalizer] using hp

/-- Every odd-order signed permutation is conjugate by signs to its index permutation. -/
theorem exists_diagonal_normalizer (σ : Equiv.Perm ι) (s : ι → ℤˣ) {q : ℕ}
    (hq : Odd q) (h : signedLift σ s ^ q = 1) :
    ∃ d : ι → ℤˣ, ∀ i, s i = d i * d (σ i) := by
  refine ⟨diagonalNormalizer σ s q, fun i => ?_⟩
  have ht := (signedLift_pow_eq_one_imp σ s q h).2
  have hs := diagonalNormalizer_shift σ s hq ht i
  calc
    s i = (s i * diagonalNormalizer σ s q (σ i)) *
        diagonalNormalizer σ s q (σ i) := by rw [mul_assoc, int_unit_mul_self, mul_one]
    _ = diagonalNormalizer σ s q i * diagonalNormalizer σ s q (σ i) := by rw [hs]

/-- The normalizer gives a literal conjugacy of permutations of signed indices. -/
theorem exists_diagonal_conjugacy (σ : Equiv.Perm ι) (s : ι → ℤˣ) {q : ℕ}
    (hq : Odd q) (h : signedLift σ s ^ q = 1) :
    ∃ d : ι → ℤˣ,
      signedLift 1 d * signedLift σ s * signedLift 1 d = signedLift σ (fun _ => 1) := by
  obtain ⟨d, hd⟩ := exists_diagonal_normalizer σ s hq h
  refine ⟨d, ?_⟩
  apply Equiv.ext
  rintro ⟨i, u⟩
  change (σ i, d (σ i) * (s i * (d i * u))) = (σ i, 1 * u)
  rw [hd i]
  congr 1
  calc
    d (σ i) * ((d i * d (σ i)) * (d i * u)) =
        (d i * d i) * (d (σ i) * d (σ i)) * u := by ac_rfl
    _ = 1 * u := by rw [int_unit_mul_self, int_unit_mul_self, one_mul]

/-- At odd order, a nontrivial signed permutation has a nontrivial index permutation. -/
theorem signedLift_ne_one_imp_ne_one (σ : Equiv.Perm ι) (s : ι → ℤˣ) {q : ℕ}
    (hq : Odd q) (h : signedLift σ s ^ q = 1) (hnt : signedLift σ s ≠ 1) : σ ≠ 1 := by
  intro hσ
  obtain ⟨d, hd⟩ := exists_diagonal_normalizer σ s hq h
  apply hnt
  apply Equiv.ext
  rintro ⟨i, u⟩
  simp only [signedLift_apply, hσ, Equiv.Perm.one_apply] at hd ⊢
  rw [hd i, int_unit_mul_self, one_mul]

/-- A fixed index has positive sign in every odd-order signed permutation. -/
theorem fixed_index_sign_eq_one (σ : Equiv.Perm ι) (s : ι → ℤˣ) {q : ℕ}
    (hq : Odd q) (h : signedLift σ s ^ q = 1) (i : ι) (hi : σ i = i) : s i = 1 := by
  obtain ⟨d, hd⟩ := exists_diagonal_normalizer σ s hq h
  rw [hd, hi, int_unit_mul_self]

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismPermutationMatrix.lean =====
section
/-!
# Sign changes of Hadamard matrices

This module connects the signed-index normalization with the actual matrix
entries. Both sign entries and all row-orthogonality equations are preserved.
-/

namespace HadamardAutomorphism

open scoped BigOperators

def realSign (u : ℤˣ) : ℝ := (u : ℤ)

@[simp] theorem realSign_one : realSign 1 = 1 := by simp [realSign]

@[simp] theorem realSign_mul (u v : ℤˣ) : realSign (u * v) = realSign u * realSign v := by
  simp [realSign]

theorem realSign_sq (u : ℤˣ) : realSign u ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [realSign]

variable {R C : Type*}

/-- Independent row and column changes of signs. -/
def signSwitch (H : Matrix R C ℝ) (d : R → ℤˣ) (e : C → ℤˣ) : Matrix R C ℝ :=
  fun i j => realSign (d i) * H i j * realSign (e j)

theorem signSwitch_signs (H : Matrix R C ℝ) (d : R → ℤˣ) (e : C → ℤˣ)
    (hsign : ∀ i j, H i j ^ 2 = 1) :
    ∀ i j, signSwitch H d e i j ^ 2 = 1 := by
  intro i j
  simp only [signSwitch, mul_pow, realSign_sq, hsign, one_mul]

theorem signSwitch_orthogonal [Fintype C] [DecidableEq R]
    (H : Matrix R C ℝ) (d : R → ℤˣ) (e : C → ℤˣ) (n : ℝ)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then n else 0) :
    ∀ i k, ∑ j, signSwitch H d e i j * signSwitch H d e k j =
      if i = k then n else 0 := by
  intro i k
  calc
    ∑ j, signSwitch H d e i j * signSwitch H d e k j =
        (realSign (d i) * realSign (d k)) * (∑ j, H i j * H k j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      calc
        signSwitch H d e i j * signSwitch H d e k j =
            (realSign (d i) * realSign (d k)) * (H i j * H k j) *
              realSign (e j) ^ 2 := by dsimp [signSwitch]; ring
        _ = _ := by rw [realSign_sq, mul_one]
    _ = if i = k then n else 0 := by
      rw [horth]
      split_ifs with hik
      · subst k
        rw [← pow_two, realSign_sq, one_mul]
      · exact mul_zero _

theorem signSwitch_invariant (H : Matrix R C ℝ) (σ : Equiv.Perm R) (τ : Equiv.Perm C)
    (s : R → ℤˣ) (t : C → ℤˣ) (d : R → ℤˣ) (e : C → ℤˣ)
    (hd : ∀ i, s i = d i * d (σ i)) (he : ∀ j, t j = e j * e (τ j))
    (hinv : ∀ i j, H (σ i) (τ j) = realSign (s i) * realSign (t j) * H i j) :
    ∀ i j, signSwitch H d e (σ i) (τ j) = signSwitch H d e i j := by
  intro i j
  dsimp only [signSwitch]
  rw [hinv, hd, he, realSign_mul, realSign_mul]
  calc
    realSign (d (σ i)) *
        (realSign (d i) * realSign (d (σ i)) *
          (realSign (e j) * realSign (e (τ j))) * H i j) * realSign (e (τ j)) =
        realSign (d i) * H i j * realSign (e j) *
          (realSign (d (σ i)) ^ 2 * realSign (e (τ j)) ^ 2) := by ring
    _ = realSign (d i) * H i j * realSign (e j) := by rw [realSign_sq, realSign_sq]; ring

/-- Odd-order signed symmetries become ordinary permutation symmetries after
row and column sign changes, while retaining the Hadamard equations. -/
theorem normalize_signed_hadamard [Fintype C] [DecidableEq R]
    (H : Matrix R C ℝ) (σ : Equiv.Perm R) (τ : Equiv.Perm C)
    (s : R → ℤˣ) (t : C → ℤˣ) {q : ℕ} (hq : Odd q)
    (hσ : signedLift σ s ^ q = 1) (hτ : signedLift τ t ^ q = 1)
    (n : ℝ) (hsign : ∀ i j, H i j ^ 2 = 1)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then n else 0)
    (hinv : ∀ i j, H (σ i) (τ j) = realSign (s i) * realSign (t j) * H i j) :
    ∃ d : R → ℤˣ, ∃ e : C → ℤˣ,
      (∀ i j, signSwitch H d e i j ^ 2 = 1) ∧
      (∀ i k, ∑ j, signSwitch H d e i j * signSwitch H d e k j =
        if i = k then n else 0) ∧
      (∀ i j, signSwitch H d e (σ i) (τ j) = signSwitch H d e i j) := by
  obtain ⟨d, hd⟩ := exists_diagonal_normalizer σ s hq hσ
  obtain ⟨e, he⟩ := exists_diagonal_normalizer τ t hq hτ
  exact ⟨d, e, signSwitch_signs H d e hsign, signSwitch_orthogonal H d e n horth,
    signSwitch_invariant H σ τ s t d e hd he hinv⟩

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismFixedPoints.lean =====
section
/-!
# Fixed points of prime-order Hadamard symmetries

The bound is proved from the full row orthogonality equations by a finite
sum-of-squares argument. No operator-norm or unproved Hadamard classification
result is assumed.
-/

namespace HadamardAutomorphism

open scoped BigOperators
open Matrix

variable {R C : Type*} [Fintype R] [Fintype C]

/-- Squared length of a linear combination of orthogonal rows. -/
theorem row_combination_sq_sum [DecidableEq R] (H : Matrix R C ℝ) (b : R → ℝ)
    (n : ℝ) (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then n else 0) :
    ∑ j, (∑ i, b i * H i j) ^ 2 = n * ∑ i, b i ^ 2 := by
  calc
    ∑ j, (∑ i, b i * H i j) ^ 2 =
        ∑ j, ∑ i, ∑ k, (b i * H i j) * (b k * H k j) := by
          simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          exact Finset.sum_comm
    _ = ∑ i, ∑ k, b i * b k * (∑ j, H i j * H k j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = n * ∑ i, b i ^ 2 := by
      simp_rw [horth]
      simp [mul_ite, ← Finset.mul_sum, pow_two, mul_comm]

/-- A repeated column pattern in orthogonal sign rows bounds the row count. -/
theorem repeated_columns_bound [DecidableEq R] [DecidableEq C]
    (H : Matrix R C ℝ) (n : ℝ)
    (hn : 0 ≤ n)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then n else 0)
    (hsign : ∀ i j, H i j ^ 2 = 1) (J : Finset C) (j₀ : C)
    (hconstant : ∀ i j, j ∈ J → H i j = H i j₀) :
    (J.card : ℝ) * Fintype.card R ≤ n := by
  have hlength := row_combination_sq_sum H (fun i => H i j₀) n horth
  simp only [hsign, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hlength
  have hv (j : C) (hj : j ∈ J) :
      (∑ i, H i j₀ * H i j) = (Fintype.card R : ℝ) := by
    simp_rw [hconstant _ j hj, ← pow_two, hsign]
    simp
  have hbound : (J.card : ℝ) * (Fintype.card R : ℝ) ^ 2 ≤
      n * (Fintype.card R : ℝ) := by
    calc
      (J.card : ℝ) * (Fintype.card R : ℝ) ^ 2 =
          ∑ j ∈ J, (∑ i, H i j₀ * H i j) ^ 2 := by
            symm
            calc
              (∑ j ∈ J, (∑ i, H i j₀ * H i j) ^ 2) =
                  ∑ _j ∈ J, (Fintype.card R : ℝ) ^ 2 := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [hv j hj]
              _ = (J.card : ℝ) * (Fintype.card R : ℝ) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j, (∑ i, H i j₀ * H i j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
          (fun j _ _ => sq_nonneg _)
      _ = n * (Fintype.card R : ℝ) := hlength
  by_cases hf : Fintype.card R = 0
  · simp [hf, hn]
  · have hpos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Nat.pos_of_ne_zero hf
    exact le_of_mul_le_mul_right (by simpa only [pow_two, mul_assoc] using hbound) hpos

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The standard permutation matrix, expressed through Mathlib's partial-equivalence matrix. -/
abbrev permutationMatrix (σ : Equiv.Perm ι) : Matrix ι ι ℝ := σ.toPEquiv.toMatrix

/-- The trace of a permutation matrix counts its fixed points. -/
theorem trace_permutationMatrix (σ : Equiv.Perm ι) :
    Matrix.trace (permutationMatrix σ) = (Function.fixedPoints σ).ncard := by
  delta Matrix.trace
  simp [permutationMatrix, Equiv.toPEquiv_apply, ← Set.ncard_coe_finset,
    Function.fixedPoints, Function.IsFixedPt]

/-- For a square real matrix, row orthogonality also gives column orthogonality. -/
theorem transpose_mul_eq_of_mul_transpose (H : Matrix ι ι ℝ) {n : ℝ} (hn : n ≠ 0)
    (horth : H * H.transpose = n • (1 : Matrix ι ι ℝ)) :
    H.transpose * H = n • (1 : Matrix ι ι ℝ) := by
  have hr : H * (n⁻¹ • H.transpose) = 1 := by
    rw [Matrix.mul_smul, horth, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hl := mul_eq_one_comm.mp hr
  have hs := congrArg (fun A : Matrix ι ι ℝ => n • A) hl
  simpa only [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hn, one_smul] using hs

/-- Intertwined permutation matrices have the same fixed-point count. -/
theorem equal_fixed_counts (H : Matrix ι ι ℝ) (σ τ : Equiv.Perm ι) {n : ℝ}
    (hn : n ≠ 0) (horth : H * H.transpose = n • (1 : Matrix ι ι ℝ))
    (hinter : permutationMatrix σ * H = H * permutationMatrix τ) :
    Fintype.card (Function.fixedPoints σ) = Fintype.card (Function.fixedPoints τ) := by
  have hcol := transpose_mul_eq_of_mul_transpose H hn horth
  have ht : n * Matrix.trace (permutationMatrix σ) = n * Matrix.trace (permutationMatrix τ) := by
    calc
      n * Matrix.trace (permutationMatrix σ) =
          Matrix.trace ((permutationMatrix σ * H) * H.transpose) := by
            rw [Matrix.mul_assoc, horth]
            simp
      _ = Matrix.trace ((H * permutationMatrix τ) * H.transpose) := by rw [hinter]
      _ = Matrix.trace ((H.transpose * H) * permutationMatrix τ) :=
        Matrix.trace_mul_cycle H (permutationMatrix τ) H.transpose
      _ = n * Matrix.trace (permutationMatrix τ) := by rw [hcol]; simp
  have heq := mul_left_cancel₀ hn ht
  rw [trace_permutationMatrix, trace_permutationMatrix] at heq
  rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard]
  exact_mod_cast heq

/-- Entrywise simultaneous symmetry is the usual permutation intertwining equation. -/
theorem intertwining_of_invariant (H : Matrix ι ι ℝ) (σ τ : Equiv.Perm ι)
    (hinv : ∀ i j, H (σ i) (τ j) = H i j) :
    permutationMatrix σ * H = H * permutationMatrix τ := by
  change σ.toPEquiv.toMatrix * H = H * τ.toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simpa only [Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply] using hinv i (τ.symm j)

/-- Fixing as many indices as the whole finite index set means the permutation is the identity. -/
theorem eq_one_of_full_fixed_count (σ : Equiv.Perm ι)
    (hfixed : Fintype.card (Function.fixedPoints σ) = Fintype.card ι) : σ = 1 := by
  have hle := σ.sum_cycleType_le
  rw [σ.card_fixedPoints] at hfixed
  have hs : σ.cycleType.sum = 0 := by omega
  rw [σ.sum_cycleType, Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff] at hs
  exact hs

/-- Nontrivial row and column permutations occur together in a Hadamard symmetry. -/
theorem nontrivial_column_of_nontrivial_row (H : Matrix ι ι ℝ)
    (σ τ : Equiv.Perm ι) {n : ℝ} (hn : n ≠ 0)
    (horth : H * H.transpose = n • (1 : Matrix ι ι ℝ))
    (hinv : ∀ i j, H (σ i) (τ j) = H i j) (hσ : σ ≠ 1) : τ ≠ 1 := by
  intro hτ
  have heq := equal_fixed_counts H σ τ hn horth (intertwining_of_invariant H σ τ hinv)
  apply hσ
  apply eq_one_of_full_fixed_count σ
  rw [heq, hτ, Equiv.Perm.card_fixedPoints]
  simp

/-- Prime-order permutation cycles give the exact fixed/moving decomposition. -/
theorem fixed_count_add_prime_cycles (σ : Equiv.Perm ι) {q : ℕ}
    (hq : q.Prime) (hσ : σ ^ q = 1) :
    Fintype.card (Function.fixedPoints σ) + q * σ.cycleType.card = Fintype.card ι := by
  let : Fact q.Prime := ⟨hq⟩
  have hsum : σ.cycleType.sum = q * σ.cycleType.card := by
    rw [Equiv.Perm.cycleType_of_pow_prime_eq_one hσ]
    simp [mul_comm]
  have hle := σ.sum_cycleType_le
  rw [σ.card_fixedPoints]
  omega

/-- A moving orbit has exactly `q` entries for a permutation with prime exponent `q`. -/
theorem moving_cycle_card (σ : Equiv.Perm ι) {q : ℕ} (hq : q.Prime)
    (hσ : σ ^ q = 1) (j : ι) (hj : σ j ≠ j) :
    (σ.cycleOf j).support.card = q := by
  have hc := Equiv.Perm.isCycle_cycleOf σ hj
  have hd := (Equiv.Perm.orderOf_cycleOf_dvd_orderOf σ j).trans
    (orderOf_dvd_of_pow_eq_one hσ)
  have ho : orderOf (σ.cycleOf j) = q :=
    (hq.eq_one_or_self_of_dvd _ hd).resolve_left (by
      intro h
      exact hc.ne_one (orderOf_eq_one_iff.mp h))
  simpa only [hc.orderOf] using ho

omit [DecidableEq ι] in
/-- A fixed row is constant on each column cycle. -/
theorem fixed_row_constant_on_cycle (H : Matrix ι ι ℝ) (σ τ : Equiv.Perm ι)
    (hinv : ∀ i j, H (σ i) (τ j) = H i j) (i : Function.fixedPoints σ)
    (j₀ j : ι) (hj : τ.SameCycle j₀ j) : H i j = H i j₀ := by
  obtain ⟨k, rfl⟩ := hj.exists_nat_pow_eq
  clear hj
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have h := hinv i ((τ ^ k) j₀)
    have hi : σ i.val = i.val := i.property
    rw [hi] at h
    exact h.trans ih

/-- A nontrivial column permutation forces `q` times the fixed-row count below the order. -/
theorem fixed_rows_bound (H : Matrix ι ι ℝ) (n : ℝ) (σ τ : Equiv.Perm ι)
    (hn : 0 ≤ n)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then n else 0)
    (hsign : ∀ i j, H i j ^ 2 = 1)
    (hinv : ∀ i j, H (σ i) (τ j) = H i j)
    {q : ℕ} (hq : q.Prime) (hτ : τ ^ q = 1) (hnt : τ ≠ 1) :
    (q : ℝ) * Fintype.card (Function.fixedPoints σ) ≤ n := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j, τ j ≠ j := by
    by_contra h
    push Not at h
    exact hnt (Equiv.ext h)
  let J := (τ.cycleOf j₀).support
  have hJ : J.card = q := moving_cycle_card τ hq hτ j₀ hj₀
  have h := repeated_columns_bound (fun (i : Function.fixedPoints σ) j => H i j)
    n hn (fun i k => by simpa only [Subtype.val_inj] using horth i k)
    (fun i j => hsign i j) J j₀ (fun i j hj =>
      fixed_row_constant_on_cycle H σ τ hinv i j₀ j
        ((Equiv.Perm.mem_support_cycleOf_iff' hj₀).mp hj))
  simpa only [hJ] using h

/-- Numerical forcing for order 2396 and prime 479. -/
theorem fixed_count_2396_eq_one (σ : Equiv.Perm ι)
    (hcard : Fintype.card ι = 2396) (hσ : σ ^ 479 = 1)
    (hbound : (479 : ℝ) * Fintype.card (Function.fixedPoints σ) ≤ 2396) :
    Fintype.card (Function.fixedPoints σ) = 1 ∧ σ.cycleType.card = 5 := by
  have hprime : Nat.Prime 479 := by norm_num
  have heq := fixed_count_add_prime_cycles σ hprime hσ
  rw [hcard] at heq
  have hb : 479 * Fintype.card (Function.fixedPoints σ) ≤ 2396 := by
    exact_mod_cast hbound
  omega

/-- The actual row and column permutations of a 2396 by 2396 Hadamard matrix
each have one fixed point and five moving cycles, when their common prime
exponent is 479 and the column permutation is nontrivial. -/
theorem order2396_fixed_points_and_cycles (H : Matrix ι ι ℝ)
    (σ τ : Equiv.Perm ι) (hcard : Fintype.card ι = 2396)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then (2396 : ℝ) else 0)
    (hsign : ∀ i j, H i j ^ 2 = 1)
    (hinv : ∀ i j, H (σ i) (τ j) = H i j)
    (hσ : σ ^ 479 = 1) (hτ : τ ^ 479 = 1) (hnt : τ ≠ 1) :
    (Fintype.card (Function.fixedPoints σ) = 1 ∧ σ.cycleType.card = 5) ∧
      (Fintype.card (Function.fixedPoints τ) = 1 ∧ τ.cycleType.card = 5) := by
  have hb := fixed_rows_bound H 2396 σ τ (by norm_num) horth hsign hinv
    (by norm_num : Nat.Prime 479) hτ hnt
  have hm : H * H.transpose = (2396 : ℝ) • (1 : Matrix ι ι ℝ) := by
    ext i k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply] using horth i k
  have heq := equal_fixed_counts H σ τ (by norm_num : (2396 : ℝ) ≠ 0)
    hm (intertwining_of_invariant H σ τ hinv)
  exact ⟨fixed_count_2396_eq_one σ hcard hσ hb,
    fixed_count_2396_eq_one τ hcard hτ (by rwa [← heq])⟩

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismPermutationCycles.lean =====
section
/-!
# Reindexing the forced cycles

The one fixed point and five length-479 cycles are converted into an actual
index equivalence with `Option (Fin 5 × ZMod 479)`. The final lemmas derive the
literal circulant-block equations used by the Fourier compression.
-/

namespace HadamardAutomorphism

open scoped BigOperators

local instance : Fact (1 < (479 : ℕ)) := ⟨by decide⟩

abbrev StandardIndex := Option (Fin 5 × ZMod 479)

def standardShift : Equiv.Perm StandardIndex where
  toFun
    | none => none
    | some (i, a) => some (i, a + 1)
  invFun
    | none => none
    | some (i, a) => some (i, a - 1)
  left_inv r := by
    cases r with
    | none => rfl
    | some r => rcases r with ⟨i, a⟩; simp
  right_inv r := by
    cases r with
    | none => rfl
    | some r => rcases r with ⟨i, a⟩; simp

@[simp] theorem standardShift_none : standardShift none = none := rfl

@[simp] theorem standardShift_some (i : Fin 5) (a : ZMod 479) :
    standardShift (some (i, a)) = some (i, a + 1) := rfl

@[simp] theorem standardShift_pow_none (k : ℕ) : (standardShift ^ k) none = none := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pow_succ', Equiv.Perm.mul_apply, ih, standardShift_none]

theorem standardShift_pow_some (k : ℕ) (i : Fin 5) (a : ZMod 479) :
    (standardShift ^ k) (some (i, a)) = some (i, a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply, ih, standardShift_some,
      Nat.cast_add, Nat.cast_one, add_assoc]

theorem standardShift_pow_479 : standardShift ^ 479 = 1 := by
  apply Equiv.ext
  intro r
  cases r with
  | none => simp only [standardShift_pow_none, Equiv.Perm.one_apply]
  | some r =>
    rcases r with ⟨i, a⟩
    simp only [standardShift_pow_some, ZMod.natCast_self, add_zero, Equiv.Perm.one_apply]

theorem standardShift_fixed_iff (r : StandardIndex) : standardShift r = r ↔ r = none := by
  cases r with
  | none => simp
  | some r => rcases r with ⟨i, a⟩; simp [Prod.mk.injEq, add_eq_left]

theorem standardShift_fixed_count : Fintype.card (Function.fixedPoints standardShift) = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨none, rfl⟩, ?_⟩
  intro r
  apply Subtype.ext
  exact (standardShift_fixed_iff r.val).mp r.property

theorem standardIndex_card : Fintype.card StandardIndex = 2396 := by
  norm_num [StandardIndex, Fintype.card_option, Fintype.card_prod]

theorem standardShift_cycleType : standardShift.cycleType = Multiset.replicate 5 479 := by
  have hp : Nat.Prime 479 := by norm_num
  let : Fact (Nat.Prime 479) := ⟨hp⟩
  have hc : standardShift.cycleType.card = 5 := by
    have h := fixed_count_add_prime_cycles standardShift hp standardShift_pow_479
    rw [standardShift_fixed_count, standardIndex_card] at h
    omega
  rw [Equiv.Perm.cycleType_of_pow_prime_eq_one standardShift_pow_479, hc]

variable {ι : Type*}

/-- A genuine permutation with the forced fixed count admits the stated cyclic labels. -/
theorem exists_standard_cycle_labels [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (hcard : Fintype.card ι = 2396) (hσ : σ ^ 479 = 1)
    (hfixed : Fintype.card (Function.fixedPoints σ) = 1) :
    ∃ e : ι ≃ StandardIndex, ∀ i, e (σ i) = standardShift (e i) := by
  classical
  let e₀ : ι ≃ StandardIndex :=
    Classical.choice (Fintype.card_eq.mp (hcard.trans standardIndex_card.symm))
  let ρ : Equiv.Perm StandardIndex := e₀.permCongrHom σ
  have hρ : ρ ^ 479 = 1 := by
    change (e₀.permCongrHom σ) ^ 479 = 1
    rw [← map_pow, hσ, map_one]
  let ef : Function.fixedPoints σ ≃ Function.fixedPoints ρ :=
    e₀.subtypeEquiv (by
      intro i
      change σ i = i ↔ ρ (e₀ i) = e₀ i
      simp [ρ, Equiv.permCongrHom_coe, Equiv.permCongr_apply])
  have hρfixed : Fintype.card (Function.fixedPoints ρ) = 1 := by
    rw [← Fintype.card_congr ef]
    exact hfixed
  have hp : Nat.Prime 479 := by norm_num
  let : Fact (Nat.Prime 479) := ⟨hp⟩
  have hρcycles : ρ.cycleType.card = 5 := by
    have h := fixed_count_add_prime_cycles ρ hp hρ
    rw [hρfixed, standardIndex_card] at h
    omega
  have htype : ρ.cycleType = standardShift.cycleType := by
    rw [Equiv.Perm.cycleType_of_pow_prime_eq_one hρ, hρcycles, standardShift_cycleType]
  obtain ⟨π, hπ⟩ := isConj_iff.mp (Equiv.Perm.isConj_of_cycleType_eq htype)
  refine ⟨e₀.trans π, ?_⟩
  intro i
  have h := congrArg (fun p : Equiv.Perm StandardIndex => p (π (e₀ i))) hπ
  simpa [Equiv.trans_apply, Equiv.Perm.mul_apply, ρ, Equiv.permCongrHom_coe,
    Equiv.permCongr_apply] using h

variable {A : Type*}

def orbitReindex (H : Matrix ι ι A) (e f : ι ≃ StandardIndex) :
    Matrix StandardIndex StandardIndex A := H.submatrix e.symm f.symm

theorem orbitReindex_signs [Monoid A] (H : Matrix ι ι A) (e f : ι ≃ StandardIndex)
    (hsign : ∀ i j, H i j ^ 2 = 1) :
    ∀ i j, orbitReindex H e f i j ^ 2 = 1 :=
  fun i j => hsign (e.symm i) (f.symm j)

theorem orbitReindex_orthogonal [Fintype ι] [DecidableEq ι] [CommRing A]
    (H : Matrix ι ι A) (e f : ι ≃ StandardIndex) (n : A)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then n else 0) :
    ∀ i k, ∑ j, orbitReindex H e f i j * orbitReindex H e f k j =
      if i = k then n else 0 := by
  intro i k
  calc
    ∑ j, orbitReindex H e f i j * orbitReindex H e f k j =
        ∑ j, H (e.symm i) j * H (e.symm k) j :=
      Fintype.sum_equiv f.symm _ _ (fun _ => rfl)
    _ = if i = k then n else 0 := by simpa only [Equiv.apply_eq_iff_eq] using horth (e.symm i) (e.symm k)

theorem orbitReindex_invariant (H : Matrix ι ι A) (σ τ : Equiv.Perm ι)
    (e f : ι ≃ StandardIndex)
    (he : ∀ i, e (σ i) = standardShift (e i))
    (hf : ∀ j, f (τ j) = standardShift (f j))
    (hinv : ∀ i j, H (σ i) (τ j) = H i j) :
    ∀ i j, orbitReindex H e f (standardShift i) (standardShift j) = orbitReindex H e f i j := by
  intro i j
  have hr : e.symm (standardShift i) = σ (e.symm i) := by
    simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using
      (congrArg e.symm (he (e.symm i))).symm
  have hc : f.symm (standardShift j) = τ (f.symm j) := by
    simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using
      (congrArg f.symm (hf (f.symm j))).symm
  simpa only [orbitReindex, Matrix.submatrix_apply, hr, hc] using hinv (e.symm i) (f.symm j)

theorem standard_invariant_pow (H : Matrix StandardIndex StandardIndex A)
    (hinv : ∀ i j, H (standardShift i) (standardShift j) = H i j) :
    ∀ k i j, H ((standardShift ^ k) i) ((standardShift ^ k) j) = H i j := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro i j
    simp only [pow_succ', Equiv.Perm.mul_apply]
    exact (hinv _ _).trans (ih i j)

/-- The fixed row is constant on every moving column orbit. -/
theorem standard_invariant_fixed_row (H : Matrix StandardIndex StandardIndex A)
    (hinv : ∀ i j, H (standardShift i) (standardShift j) = H i j) :
    ∀ j b, H none (some (j, b)) = H none (some (j, 0)) := by
  intro j b
  simpa only [standardShift_pow_none, standardShift_pow_some, ZMod.natCast_zmod_val,
    zero_add] using standard_invariant_pow H hinv b.val none (some (j, 0))

/-- The moving blocks are literally circulant in the chosen labels. -/
theorem standard_invariant_circulant (H : Matrix StandardIndex StandardIndex A)
    (hinv : ∀ i j, H (standardShift i) (standardShift j) = H i j) :
    ∀ i j a b, H (some (i, a)) (some (j, b)) = H (some (i, 0)) (some (j, b - a)) := by
  intro i j a b
  simpa only [standardShift_pow_some, ZMod.natCast_zmod_val, zero_add, sub_add_cancel]
    using standard_invariant_pow H hinv a.val (some (i, 0)) (some (j, b - a))

/-- The forced fixed counts produce an actual reindexed Hadamard matrix with
the fixed-row and circulant-block equations required by Fourier compression. -/
theorem exists_cyclic_reindex [Fintype ι] [DecidableEq ι] [CommRing A] (H : Matrix ι ι A)
    (σ τ : Equiv.Perm ι) (hcard : Fintype.card ι = 2396)
    (hσ : σ ^ 479 = 1) (hτ : τ ^ 479 = 1)
    (hfσ : Fintype.card (Function.fixedPoints σ) = 1)
    (hfτ : Fintype.card (Function.fixedPoints τ) = 1)
    (n : A) (hsign : ∀ i j, H i j ^ 2 = 1)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then n else 0)
    (hinv : ∀ i j, H (σ i) (τ j) = H i j) :
    ∃ e : ι ≃ StandardIndex, ∃ f : ι ≃ StandardIndex,
      (∀ i j, orbitReindex H e f i j ^ 2 = 1) ∧
      (∀ i k, ∑ j, orbitReindex H e f i j * orbitReindex H e f k j =
        if i = k then n else 0) ∧
      (∀ j b, orbitReindex H e f none (some (j, b)) =
        orbitReindex H e f none (some (j, 0))) ∧
      (∀ i j a b, orbitReindex H e f (some (i, a)) (some (j, b)) =
        orbitReindex H e f (some (i, 0)) (some (j, b - a))) := by
  obtain ⟨e, he⟩ := exists_standard_cycle_labels σ hcard hσ hfσ
  obtain ⟨f, hf⟩ := exists_standard_cycle_labels τ hcard hτ hfτ
  have hnew := orbitReindex_invariant H σ τ e f he hf hinv
  exact ⟨e, f, orbitReindex_signs H e f hsign,
    orbitReindex_orthogonal H e f n horth, standard_invariant_fixed_row _ hnew,
    standard_invariant_circulant _ hnew⟩

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismPermutationIntegral.lean =====
section
/-!
# Transporting real sign matrices to integers and number rings

The integer matrix is defined entry by entry. Its real image is proved to be
the given matrix, and injectivity of the integer-to-real map transfers every
orthogonality equation. Mapping the resulting integer equations then gives
matrices over arbitrary commutative rings, including rings of integers.
-/

namespace HadamardAutomorphism

open NumberField
open scoped BigOperators Matrix

noncomputable def integerSign (x : ℝ) : ℤ := by
  classical
  exact if x = 1 then 1 else -1

theorem integerSign_values (x : ℝ) : integerSign x = 1 ∨ integerSign x = -1 := by
  classical
  by_cases hx : x = 1 <;> simp [integerSign, hx]

theorem integerSign_cast (x : ℝ) (hx : x ^ 2 = 1) : (integerSign x : ℝ) = x := by
  rcases sq_eq_one_iff.mp hx with rfl | rfl <;> norm_num [integerSign]

variable {I J : Type*}

noncomputable def integerSignMatrix (H : Matrix I J ℝ) : Matrix I J ℤ :=
  fun i j => integerSign (H i j)

theorem integerSignMatrix_cast (H : Matrix I J ℝ) (hsign : ∀ i j, H i j ^ 2 = 1) :
    ∀ i j, (integerSignMatrix H i j : ℝ) = H i j :=
  fun i j => integerSign_cast (H i j) (hsign i j)

theorem integerSignMatrix_real_map (H : Matrix I J ℝ) (hsign : ∀ i j, H i j ^ 2 = 1) :
    (integerSignMatrix H).map (Int.castRingHom ℝ) = H := by
  ext i j
  exact integerSignMatrix_cast H hsign i j

theorem integerSignMatrix_values (H : Matrix I J ℝ) :
    ∀ i j, integerSignMatrix H i j = 1 ∨ integerSignMatrix H i j = -1 :=
  fun i j => integerSign_values (H i j)

theorem integerSignMatrix_orthogonal [Fintype J] [DecidableEq I]
    (H : Matrix I J ℝ) (n : ℕ) (hsign : ∀ i j, H i j ^ 2 = 1)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then (n : ℝ) else 0) :
    ∀ i k, ∑ j, integerSignMatrix H i j * integerSignMatrix H k j =
      if i = k then (n : ℤ) else 0 := by
  intro i k
  apply Int.cast_injective (α := ℝ)
  push_cast
  simpa only [integerSignMatrix_cast H hsign] using horth i k

noncomputable def signMatrixOver (A : Type*) [Ring A] (H : Matrix I J ℝ) : Matrix I J A :=
  fun i j => (integerSignMatrix H i j : A)

theorem signMatrixOver_values (A : Type*) [Ring A] (H : Matrix I J ℝ) :
    ∀ i j, signMatrixOver A H i j = 1 ∨ signMatrixOver A H i j = -1 := by
  intro i j
  rcases integerSignMatrix_values H i j with h | h
  · left
    simp only [signMatrixOver, h, Int.cast_one]
  · right
    simp only [signMatrixOver, h, Int.cast_neg, Int.cast_one]

theorem signMatrixOver_signs (A : Type*) [Ring A] (H : Matrix I J ℝ) :
    ∀ i j, signMatrixOver A H i j ^ 2 = 1 := by
  intro i j
  rcases signMatrixOver_values A H i j with h | h <;> simp [h]

/-- Integer transport preserves all rows of the Hadamard orthogonality equation. -/
theorem signMatrixOver_orthogonal (A : Type*) [CommRing A]
    [Fintype J] [DecidableEq I] (H : Matrix I J ℝ) (n : ℕ)
    (hsign : ∀ i j, H i j ^ 2 = 1)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then (n : ℝ) else 0) :
    ∀ i k, ∑ j, signMatrixOver A H i j * signMatrixOver A H k j =
      if i = k then (n : A) else 0 := by
  intro i k
  have h := congrArg (Int.castRingHom A) (integerSignMatrix_orthogonal H n hsign horth i k)
  simpa [signMatrixOver] using h

theorem signMatrixOver_invariant (A : Type*) [Ring A] (H : Matrix I J ℝ)
    (σ : Equiv.Perm I) (τ : Equiv.Perm J)
    (hinv : ∀ i j, H (σ i) (τ j) = H i j) :
    ∀ i j, signMatrixOver A H (σ i) (τ j) = signMatrixOver A H i j := by
  intro i j
  exact congrArg (fun x => (integerSign x : A)) (hinv i j)

/-- Every ring homomorphism acts on the transported entries as it acts on integers. -/
theorem map_signMatrixOver {A B : Type*} [Ring A] [Ring B]
    (φ : A →+* B) (H : Matrix I J ℝ) :
    (signMatrixOver A H).map φ = signMatrixOver B H := by
  ext i j
  exact map_intCast φ _

theorem signMatrixOver_star (A : Type*) [Ring A] [StarRing A] (H : Matrix I J ℝ) :
    ∀ i j, star (signMatrixOver A H i j) = signMatrixOver A H i j := by
  intro i j
  exact star_intCast _

theorem real_column_orthogonality [Fintype I] [DecidableEq I] (H : Matrix I I ℝ) (n : ℕ) (hn : n ≠ 0)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then (n : ℝ) else 0) :
    ∀ i k, ∑ j, H j i * H j k = if i = k then (n : ℝ) else 0 := by
  have hm : H * H.transpose = (n : ℝ) • (1 : Matrix I I ℝ) := by
    ext i k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply]
      using horth i k
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hc := transpose_mul_eq_of_mul_transpose H hn' hm
  intro i k
  have h := congrArg (fun M : Matrix I I ℝ => M i k) hc
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply] using h

/-- The transported matrix satisfies the exact conjugate-transpose equation
required by the Fourier argument over any commutative star ring. -/
theorem signMatrixOver_conjTranspose_mul [Fintype I] [DecidableEq I]
    (A : Type*) [CommRing A] [StarRing A]
    (H : Matrix I I ℝ) (n : ℕ) (hn : n ≠ 0)
    (hsign : ∀ i j, H i j ^ 2 = 1)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then (n : ℝ) else 0) :
    (signMatrixOver A H)ᴴ * signMatrixOver A H = (n : A) • (1 : Matrix I I A) := by
  have hc := real_column_orthogonality H n hn horth
  have hcol := signMatrixOver_orthogonal A H.transpose n (fun i j => hsign j i) hc
  ext i k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, signMatrixOver_star]
  simpa [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, signMatrixOver,
    integerSignMatrix] using hcol i k

variable (K : Type*) [Field K]

/-- The actual sign matrix in the ring of integers of a number field. -/
noncomputable abbrev numberRingSignMatrix (H : Matrix I I ℝ) : Matrix I I (𝓞 K) :=
  signMatrixOver (𝓞 K) H

theorem numberRingSignMatrix_coe (H : Matrix I I ℝ) :
    (numberRingSignMatrix K H).map (algebraMap (𝓞 K) K) = signMatrixOver K H :=
  map_signMatrixOver (algebraMap (𝓞 K) K) H

/-- A real Hadamard sign matrix gives an integer-coefficient matrix in `𝓞 K`,
with every orthogonality equation preserved. -/
theorem real_hadamard_number_ring [Fintype I] [DecidableEq I] (H : Matrix I I ℝ) (n : ℕ)
    (hsign : ∀ i j, H i j ^ 2 = 1)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then (n : ℝ) else 0) :
    (∀ i j, numberRingSignMatrix K H i j = 1 ∨ numberRingSignMatrix K H i j = -1) ∧
    (∀ i k, ∑ j, numberRingSignMatrix K H i j * numberRingSignMatrix K H k j =
      if i = k then (n : 𝓞 K) else 0) := by
  exact ⟨signMatrixOver_values (𝓞 K) H, signMatrixOver_orthogonal (𝓞 K) H n hsign horth⟩

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismFourier.lean =====
section
/-! Fourier compression of a matrix with equal cyclic row and column orbits.

All matrices here are actual matrices. The character embedding and the compressed
matrix are finite sums, rather than unspecified spectral data.
-/

open scoped BigOperators Matrix ComplexConjugate

namespace HadamardAutomorphism

variable {R : Type*} [CommRing R] [StarRing R] [IsDomain R]

omit [StarRing R] in
theorem nontrivial_character_sum_zero {G : Type*} [AddCommGroup G] [Fintype G]
    (χ : AddChar G R) (hχ : χ ≠ 1) : ∑ a, χ a = 0 := by
  obtain ⟨b, hb⟩ := AddChar.ne_one_iff.mp hχ
  have hsum : χ b * (∑ a, χ a) = ∑ a, χ a := by
    rw [Finset.mul_sum]
    simp only [← AddChar.map_add_eq_mul]
    exact Fintype.sum_bijective _ (AddGroup.addLeft_bijective b) _ _ (fun _ => rfl)
  exact eq_zero_of_mul_eq_self_left hb hsum

section Gram

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- An invariant subspace with a scalar Gram matrix inherits the same
orthogonality constant as the original matrix. -/
theorem compressed_gram
    (H : Matrix ι ι R) (V : Matrix ι κ R) (A : Matrix κ κ R)
    (n q : R) (hq : q ≠ 0)
    (hH : Hᴴ * H = n • (1 : Matrix ι ι R))
    (hV : Vᴴ * V = q • (1 : Matrix κ κ R))
    (hintertwine : H * V = V * A) :
    Aᴴ * A = n • (1 : Matrix κ κ R) := by
  have h : q • (Aᴴ * A) = q • (n • (1 : Matrix κ κ R)) := by
    calc
      q • (Aᴴ * A) = Aᴴ * (Vᴴ * V) * A := by
        rw [hV]
        simp
      _ = (V * A)ᴴ * (V * A) := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = (H * V)ᴴ * (H * V) := by rw [hintertwine]
      _ = Vᴴ * (Hᴴ * H) * V := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = q • (n • (1 : Matrix κ κ R)) := by
        rw [hH]
        simp [Matrix.mul_smul, Matrix.smul_mul, hV, smul_smul, mul_comm]
  ext i j
  exact mul_left_cancel₀ hq (congrArg (fun M : Matrix κ κ R => M i j) h)

omit [IsDomain R] in
/-- The determinant identity needed after replacing sign rows by indicators. -/
theorem determinant_norm_of_gram (X : Matrix κ κ R) (p : R)
    (hX : Xᴴ * X = p • (1 : Matrix κ κ R)) :
    star X.det * X.det = p ^ Fintype.card κ := by
  have h := congrArg Matrix.det hX
  simpa only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul,
    Matrix.det_one, mul_one] using h

end Gram

section Embedding

variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [AddCommGroup G]

/-- One fixed coordinate and equal additive-group orbits. -/
abbrev OrbitIndex (I G : Type*) := Option (I × G)

/-- The literal character vector on each moving orbit. -/
def fourierEmbedding (χ : AddChar G R) : Matrix (OrbitIndex I G) I R
  | none, _ => 0
  | some (i, a), j => if i = j then χ a else 0

/-- The Fourier sum of each moving-by-moving sign block. -/
def fourierBlock (H : Matrix (OrbitIndex I G) (OrbitIndex I G) R)
    (χ : AddChar G R) : Matrix I I R :=
  fun i j => ∑ a : G, H (some (i, 0)) (some (j, a)) * χ a

omit [IsDomain R] in
theorem embedding_gram (χ : AddChar G R)
    (hχ : ∀ a, star (χ a) * χ a = 1) :
    ((fourierEmbedding (I := I) χ)ᴴ * fourierEmbedding χ : Matrix I I R) =
      (Fintype.card G : R) • (1 : Matrix I I R) := by
  classical
  ext i j
  change ∑ x, star (fourierEmbedding (I := I) χ x i) * fourierEmbedding χ x j =
    ((Fintype.card G : R) • (1 : Matrix I I R)) i j
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [fourierEmbedding, star_zero, zero_mul, zero_add,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp [hχ]
  · rw [if_neg hij, mul_zero]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro a _
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]

omit [StarRing R] [IsDomain R] in
theorem hadamard_mul_embedding_apply
    (H : Matrix (OrbitIndex I G) (OrbitIndex I G) R)
    (χ : AddChar G R) (r : OrbitIndex I G) (j : I) :
    (H * fourierEmbedding (I := I) χ : Matrix (OrbitIndex I G) I R) r j =
      ∑ b : G, H r (some (j, b)) * χ b := by
  classical
  simp [Matrix.mul_apply, fourierEmbedding, Fintype.sum_prod_type]

omit [StarRing R] [IsDomain R] [Fintype G] in
theorem embedding_mul_apply (χ : AddChar G R) (A : Matrix I I R)
    (i : I) (a : G) (j : I) :
    (fourierEmbedding (I := I) χ * A : Matrix (OrbitIndex I G) I R)
      (some (i, a)) j = χ a * A i j := by
  classical
  simp [Matrix.mul_apply, fourierEmbedding]

omit [StarRing R] in
/-- Simultaneous translation makes the Fourier subspace invariant. -/
theorem fourier_intertwine
    (H : Matrix (OrbitIndex I G) (OrbitIndex I G) R)
    (χ : AddChar G R) (hχ : χ ≠ 1)
    (hfixed : ∀ j b, H none (some (j, b)) = H none (some (j, 0)))
    (hblock : ∀ i j a b,
      H (some (i, a)) (some (j, b)) = H (some (i, 0)) (some (j, b - a))) :
    H * fourierEmbedding (I := I) χ =
      fourierEmbedding (I := I) χ * fourierBlock H χ := by
  classical
  ext r j
  cases r with
  | none =>
      rw [hadamard_mul_embedding_apply]
      simp only [hfixed]
      rw [← Finset.mul_sum, nontrivial_character_sum_zero χ hχ]
      simp [Matrix.mul_apply, fourierEmbedding]
  | some r =>
      rcases r with ⟨i, a⟩
      rw [hadamard_mul_embedding_apply, embedding_mul_apply]
      calc
        (∑ b : G, H (some (i, a)) (some (j, b)) * χ b) =
            ∑ b : G, H (some (i, 0)) (some (j, b - a)) * χ b := by
          apply Finset.sum_congr rfl
          intro b _
          rw [hblock i j a b]
        _ =
            ∑ b : G, H (some (i, 0)) (some (j, b)) * χ (b + a) := by
          simpa using (Fintype.sum_equiv (Equiv.addRight a)
            (fun b => H (some (i, 0)) (some (j, b)) * χ (b + a))
            (fun b => H (some (i, 0)) (some (j, b - a)) * χ b)
            (by intro b; simp)).symm
        _ = χ a * fourierBlock H χ i j := by
          simp only [AddChar.map_add_eq_mul, fourierBlock]
          rw [Finset.mul_sum]
          congr 1
          funext b
          ring

end Embedding

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismIndicator.lean =====
section
/-! Replacement of real sign blocks by their actual negative-position supports.
The resulting indicator Fourier matrix has Gram constant 599 at order2396.
-/

open scoped BigOperators Matrix

namespace HadamardAutomorphism

noncomputable section

variable {R I G : Type*} [CommRing R] [StarRing R] [IsDomain R] [CharZero R]
  [Fintype I] [DecidableEq I] [Fintype G] [AddCommGroup G]

def negativeBlock (H : Matrix (OrbitIndex I G) (OrbitIndex I G) R)
    (i j : I) : Finset G := by
  classical
  exact Finset.univ.filter fun a => H (some (i, 0)) (some (j, a)) = -1

def indicatorFourierBlock (H : Matrix (OrbitIndex I G) (OrbitIndex I G) R)
    (χ : AddChar G R) : Matrix I I R :=
  fun i j => ∑ a ∈ negativeBlock H i j, χ a

omit [StarRing R] [Fintype I] [DecidableEq I] in
theorem fourierBlock_eq_indicator
    (H : Matrix (OrbitIndex I G) (OrbitIndex I G) R)
    (χ : AddChar G R) (hχ : χ ≠ 1)
    (hsign : ∀ i j a, H (some (i, 0)) (some (j, a)) = 1 ∨
      H (some (i, 0)) (some (j, a)) = -1) :
    fourierBlock H χ = (-2 : R) • indicatorFourierBlock H χ := by
  classical
  ext i j
  have hterm (a : G) : H (some (i, 0)) (some (j, a)) * χ a =
      χ a - 2 * (if H (some (i, 0)) (some (j, a)) = -1 then χ a else 0) := by
    rcases hsign i j a with h | h
    · norm_num [h]
    · simp [h]
      ring
  simp only [fourierBlock, hterm, Finset.sum_sub_distrib]
  rw [nontrivial_character_sum_zero χ hχ, ← Finset.mul_sum]
  simp [indicatorFourierBlock, negativeBlock, Finset.sum_filter, smul_eq_mul]

theorem indicator_gram_599 [DecidableEq G]
    (H : Matrix (OrbitIndex I G) (OrbitIndex I G) R)
    (χ : AddChar G R) (hχ : χ ≠ 1)
    (hunit : ∀ a, star (χ a) * χ a = 1)
    (hH : Hᴴ * H = (2396 : R) • (1 : Matrix (OrbitIndex I G) (OrbitIndex I G) R))
    (hsign : ∀ i j a, H (some (i, 0)) (some (j, a)) = 1 ∨
      H (some (i, 0)) (some (j, a)) = -1)
    (hfixed : ∀ j b, H none (some (j, b)) = H none (some (j, 0)))
    (hblock : ∀ i j a b,
      H (some (i, a)) (some (j, b)) = H (some (i, 0)) (some (j, b - a))) :
    (indicatorFourierBlock H χ)ᴴ * indicatorFourierBlock H χ =
      (599 : R) • (1 : Matrix I I R) := by
  have hq : (Fintype.card G : R) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  have hgram := compressed_gram H (fourierEmbedding χ) (fourierBlock H χ)
    2396 (Fintype.card G) hq hH (embedding_gram χ hunit)
    (fourier_intertwine H χ hχ hfixed hblock)
  rw [fourierBlock_eq_indicator H χ hχ hsign] at hgram
  have hfour : (4 : R) • ((indicatorFourierBlock H χ)ᴴ * indicatorFourierBlock H χ) =
      (4 : R) • ((599 : R) • (1 : Matrix I I R)) := by
    simpa only [Matrix.conjTranspose_smul, star_neg, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg,
      show (2 : R) * 2 = 4 by norm_num,
      show (4 : R) * 599 = 2396 by norm_num] using hgram
  ext i j
  exact mul_left_cancel₀ (by norm_num : (4 : R) ≠ 0)
    (congrArg (fun M : Matrix I I R => M i j) hfour)

end

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismDeterminant.lean =====
section
/-! Divisibility of an actual matrix determinant from two residue-field
obstructions. This is independent of the cyclotomic splitting theorem. -/

open scoped Matrix

namespace HadamardAutomorphism

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem det_zero_of_zero_product [IsDomain R] (A B : Matrix ι ι R)
    (hAB : A * B = 0) (hB : B ≠ 0) : A.det = 0 := by
  have h : A.det • B = 0 := by
    calc
      A.det • B = (A.adjugate * A) * B := by
        rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, hAB, Matrix.mul_zero]
  by_contra hdet
  apply hB
  ext i j
  exact (mul_eq_zero.mp (congrArg (fun M : Matrix ι ι R => M i j) h)).resolve_left hdet

theorem det_mem_prime_of_scaled_product
    (A B : Matrix ι ι R) (p : R) (P : Ideal R) [P.IsPrime]
    (hp : p ∈ P) (hAB : A * B = p • (1 : Matrix ι ι R))
    (hB : B.map (Ideal.Quotient.mk P) ≠ 0) : A.det ∈ P := by
  let f := Ideal.Quotient.mk P
  have hfp : f p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have hmul : (A.map f) * (B.map f) = 0 := by
    rw [← Matrix.map_mul]
    rw [hAB]
    ext i j
    simp [Matrix.map_apply, smul_eq_mul, hfp]
  have hdet := det_zero_of_zero_product (A.map f) (B.map f) hmul hB
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [f.map_det]
  exact hdet

/-- The two nonzero residue obstructions force divisibility by the rational
prime when its ideal is the intersection of the two prime ideals. -/
theorem det_divisible_of_two_primes
    (A B : Matrix ι ι R) (p : R) (P Q : Ideal R) [P.IsPrime] [Q.IsPrime]
    (hpP : p ∈ P) (hpQ : p ∈ Q)
    (hPQ : P ⊓ Q = Ideal.span ({p} : Set R))
    (hAB : A * B = p • (1 : Matrix ι ι R))
    (hBP : B.map (Ideal.Quotient.mk P) ≠ 0)
    (hBQ : B.map (Ideal.Quotient.mk Q) ≠ 0) : p ∣ A.det := by
  apply Ideal.mem_span_singleton.mp
  rw [← hPQ]
  exact ⟨det_mem_prime_of_scaled_product A B p P hpP hAB hBP,
    det_mem_prime_of_scaled_product A B p Q hpQ hAB hBQ⟩

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismDeterminantNorm.lean =====
section
/-! The determinant of the actual indicator Fourier matrix has a quotient of
norm 599 cubed once its reductions modulo both conjugate primes are nonzero.
-/

open scoped BigOperators Matrix

namespace HadamardAutomorphism

variable {R I G : Type*} [CommRing R] [StarRing R] [IsDomain R] [CharZero R]
  [Fintype I] [DecidableEq I]

omit [IsDomain R] in
theorem matrix_ne_zero_of_gram_599 [Nonempty I] (X : Matrix I I R)
    (hX : Xᴴ * X = (599 : R) • (1 : Matrix I I R)) : X ≠ 0 := by
  intro hz
  obtain ⟨i⟩ := ‹Nonempty I›
  have hi := congrArg (fun M : Matrix I I R => M i i) hX
  rw [hz] at hi
  norm_num at hi

/-- A genuine Gram matrix forces at least one nonconstant binary block. -/
theorem indicator_exists_nonconstant [Nonempty I] [Fintype G] [AddCommGroup G]
    (H : Matrix (OrbitIndex I G) (OrbitIndex I G) R)
    (χ : AddChar G R) (hχ : χ ≠ 1)
    (hX : (indicatorFourierBlock H χ)ᴴ * indicatorFourierBlock H χ =
      (599 : R) • (1 : Matrix I I R)) :
    ∃ i j, (negativeBlock H i j).Nonempty ∧ negativeBlock H i j ≠ Finset.univ := by
  classical
  by_contra hn
  apply matrix_ne_zero_of_gram_599 _ hX
  ext i j
  by_cases hne : (negativeBlock H i j).Nonempty
  · have hfull : negativeBlock H i j = Finset.univ := by
      by_contra hp
      exact hn ⟨i, j, hne, hp⟩
    simpa only [indicatorFourierBlock, hfull, Matrix.zero_apply] using
      nontrivial_character_sum_zero χ hχ
  · have he := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [indicatorFourierBlock, he]

omit [IsDomain R] [CharZero R] in
theorem determinant_divisible_of_gram_two_primes
    (X : Matrix I I R) (P Q : Ideal R) [P.IsPrime] [Q.IsPrime]
    (hpP : (599 : R) ∈ P) (hpQ : (599 : R) ∈ Q)
    (hPQ : P ⊓ Q = Ideal.span ({(599 : R)} : Set R))
    (hX : Xᴴ * X = (599 : R) • (1 : Matrix I I R))
    (hXP : X.map (Ideal.Quotient.mk P) ≠ 0)
    (hXQ : X.map (Ideal.Quotient.mk Q) ≠ 0) : (599 : R) ∣ X.det := by
  have hd := det_divisible_of_two_primes Xᴴ X 599 P Q hpP hpQ hPQ hX hXP hXQ
  rw [Matrix.det_conjTranspose] at hd
  obtain ⟨u, hu⟩ := hd
  refine ⟨star u, ?_⟩
  have h := congrArg star hu
  simpa only [star_star, star_mul, star_ofNat, mul_comm] using h

/-- This quotient is constructed from divisibility; it is not an assumed
algebraic integer of the forbidden norm. -/
theorem determinant_quotient_norm_cube (X : Matrix I I R)
    (hcard : Fintype.card I = 5)
    (hX : Xᴴ * X = (599 : R) • (1 : Matrix I I R))
    (hdiv : (599 : R) ∣ X.det) :
    ∃ u : R, X.det = 599 * u ∧ u * star u = 599 ^ 3 := by
  obtain ⟨u, hu⟩ := hdiv
  refine ⟨u, hu, ?_⟩
  have hd : star X.det * X.det = (599 : R) ^ 5 := by
    simpa only [hcard] using determinant_norm_of_gram X 599 hX
  have hcancel : (599 : R) ^ 2 * (u * star u) = (599 : R) ^ 2 * 599 ^ 3 := by
    calc
      (599 : R) ^ 2 * (u * star u) = star X.det * X.det := by
        rw [hu, star_mul, star_ofNat]
        ring
      _ = (599 : R) ^ 5 := hd
      _ = (599 : R) ^ 2 * 599 ^ 3 := by ring
  exact mul_left_cancel₀ (by norm_num : (599 : R) ^ 2 ≠ 0) hcancel

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismBinary.lean =====
section
/-! A nonconstant binary cyclic block has unequal autocorrelation coefficients.
This is the integral coefficient step in the nonvanishing argument modulo 599.
-/

open scoped BigOperators

namespace HadamardAutomorphism

variable {q : ℕ} [NeZero q]

/-- The actual number of simultaneous support positions at a given shift. -/
def binaryAutocorrelation (D : Finset (ZMod q)) (g : ZMod q) : ℕ :=
  (D.filter fun x => x + g ∈ D).card

omit [NeZero q] in
@[simp] theorem binaryAutocorrelation_zero (D : Finset (ZMod q)) :
    binaryAutocorrelation D 0 = D.card := by
  simp [binaryAutocorrelation]

omit [NeZero q] in
theorem binaryAutocorrelation_le_card (D : Finset (ZMod q)) (g : ZMod q) :
    binaryAutocorrelation D g ≤ D.card := Finset.card_filter_le _ _

theorem binaryAutocorrelation_le_modulus (D : Finset (ZMod q)) (g : ZMod q) :
    binaryAutocorrelation D g ≤ q := by
  have h : D.card ≤ Fintype.card (ZMod q) := Finset.card_le_univ _
  simpa using (binaryAutocorrelation_le_card D g).trans h

theorem add_one_closed_support (D : Finset (ZMod q))
    (hne : D.Nonempty) (hstep : ∀ x ∈ D, x + 1 ∈ D) :
    D = Finset.univ := by
  obtain ⟨x, hx⟩ := hne
  have hall : ∀ n : ℕ, x + (n : ZMod q) ∈ D := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa [Nat.cast_add, add_assoc] using hstep _ ih
  apply Finset.eq_univ_of_forall
  intro y
  have hy := hall (y - x).val
  simpa using hy

theorem binaryAutocorrelation_one_lt (D : Finset (ZMod q))
    (hne : D.Nonempty) (hproper : D ≠ Finset.univ) :
    binaryAutocorrelation D 1 < binaryAutocorrelation D 0 := by
  rw [binaryAutocorrelation_zero]
  have hle := binaryAutocorrelation_le_card D 1
  apply lt_of_le_of_ne hle
  intro heq
  have hall : ∀ x ∈ D, x + (1 : ZMod q) ∈ D :=
    (Finset.card_filter_eq_iff (p := fun x => x + (1 : ZMod q) ∈ D)).mp heq
  exact hproper (add_one_closed_support D hne hall)

/-- If the coefficients are all congruent modulo a prime larger than the
cyclic group, the support is empty or full. Primality is not needed for this
coefficient argument. -/
theorem binaryAutocorrelation_modEq_forces_constant (D : Finset (ZMod q))
    (p : ℕ) (hp : q < p)
    (hcoeff : ∀ g, Nat.ModEq p (binaryAutocorrelation D g)
      (binaryAutocorrelation D 0)) :
    D = ∅ ∨ D = Finset.univ := by
  by_cases hne : D.Nonempty
  · right
    by_contra hproper
    have heq : binaryAutocorrelation D 1 = binaryAutocorrelation D 0 :=
      (hcoeff 1).eq_of_lt_of_lt
        ((binaryAutocorrelation_le_modulus D 1).trans_lt hp)
        ((binaryAutocorrelation_le_modulus D 0).trans_lt hp)
    exact (ne_of_lt (binaryAutocorrelation_one_lt D hne hproper)) heq
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismArithmeticBasic.lean =====
section
/-! Exact arithmetic inputs for the order-479 Hadamard automorphism obstruction.

These declarations do not assume the cyclotomic splitting or descent arguments.
The bounded norm certificates are reduced by Lean's kernel.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace HadamardAutomorphism

theorem prime_599 : Nat.Prime 599 := by norm_num

theorem prime_479 : Nat.Prime 479 := by norm_num

theorem prime_239 : Nat.Prime 239 := by norm_num

theorem order_parameters : 2396 = 4 * 599 ∧ 2396 = 5 * 479 + 1 := by norm_num

theorem residue_power : (599 : ZMod 479) ^ 239 = 1 := by decide

theorem residue_ne_one : (599 : ZMod 479) ≠ 1 := by decide

theorem residue_order : orderOf (599 : ZMod 479) = 239 := by
  let : Fact (Nat.Prime 239) := ⟨prime_239⟩
  exact orderOf_eq_prime residue_power residue_ne_one

def residueUnit : (ZMod 479)ˣ := ZMod.unitOfCoprime 599 (by decide)

@[simp] theorem coe_residueUnit : (residueUnit : ZMod 479) = 599 := by
  exact ZMod.coe_unitOfCoprime 599 _

theorem unit_order : orderOf residueUnit = 239 := by
  let : Fact (Nat.Prime 239) := ⟨prime_239⟩
  apply orderOf_eq_prime
  · apply Units.ext
    simpa using residue_power
  · intro h
    have hh := congrArg (fun u : (ZMod 479)ˣ => (u : ZMod 479)) h
    exact residue_ne_one (by simpa using hh)

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismCoefficients.lean =====
section
/-! Coefficient congruences in the full ring of integers of the 479th
cyclotomic field. Divisibility is in the actual ring of integers; the
conclusion follows from its integral power basis.
-/

noncomputable section

namespace HadamardAutomorphism

open NumberField Module
open scoped BigOperators

variable {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {479} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 479)

private theorem integral_basis_dimension479 : hζ.integralPowerBasis.dim = 478 := by
  rw [hζ.integralPowerBasis_dim, Nat.totient_prime prime_479]

def integerBasis479 : Basis (Fin 478) ℤ (𝓞 K) :=
  hζ.integralPowerBasis.basis.reindex (finCongr (integral_basis_dimension479 hζ))

@[simp] theorem integerBasis479_apply (i : Fin 478) :
    integerBasis479 hζ i = hζ.toInteger ^ (i : ℕ) := by
  unfold integerBasis479
  rw [Basis.reindex_apply, hζ.integralPowerBasis.basis_eq_pow, hζ.integralPowerBasis_gen]
  rfl

omit [NumberField K] [IsCyclotomicExtension {479} ℚ K] in
theorem last_power_eq_neg_sum479 :
    hζ.toInteger ^ 478 = -∑ i : Fin 478, hζ.toInteger ^ (i : ℕ) := by
  have hsum : (∑ i : Fin 479, hζ.toInteger ^ (i : ℕ)) = 0 := by
    simpa only [Finset.sum_range] using
      hζ.toInteger_isPrimitiveRoot.geom_sum_eq_zero (by decide : 1 < 479)
  rw [Fin.sum_univ_castSucc] at hsum
  simpa only [Fin.val_castSucc, Fin.val_last] using (eq_neg_of_add_eq_zero_right hsum)

theorem coefficient_sum_reduction479 (C : Fin 479 → ℤ) :
    (∑ i : Fin 479, C i • hζ.toInteger ^ (i : ℕ)) =
      ∑ i : Fin 478, (C i.castSucc - C (Fin.last 478)) • integerBasis479 hζ i := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, integerBasis479_apply]
  rw [last_power_eq_neg_sum479 hζ, smul_neg]
  simp_rw [sub_smul]
  rw [Finset.sum_sub_distrib, Finset.smul_sum]
  rw [sub_eq_add_neg]

theorem cyclotomic_coefficient_differences_dvd479 (p : ℤ) (C : Fin 479 → ℤ)
    (hdiv : (p : 𝓞 K) ∣ ∑ i : Fin 479, C i • hζ.toInteger ^ (i : ℕ)) :
    ∀ i j : Fin 479, p ∣ C i - C j := by
  classical
  obtain ⟨x, hx⟩ := hdiv
  rw [coefficient_sum_reduction479 hζ C] at hx
  have hpcast : (p : 𝓞 K) * x = p • x := by simp
  rw [hpcast] at hx
  have hcoeff (i : Fin 478) : p ∣ C i.castSucc - C (Fin.last 478) := by
    refine ⟨(integerBasis479 hζ).equivFun x i, ?_⟩
    have hh := congrArg (fun y => (integerBasis479 hζ).equivFun y i) hx
    rw [← (integerBasis479 hζ).equivFun_symm_apply,
      (integerBasis479 hζ).equivFun.apply_symm_apply] at hh
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using hh
  have hall (i : Fin 479) : p ∣ C i - C (Fin.last 478) := by
    refine Fin.lastCases ?_ (fun j => hcoeff j) i
    simp
  intro i j
  have hd := dvd_sub (hall i) (hall j)
  have heq : (C i - C (Fin.last 478)) - (C j - C (Fin.last 478)) = C i - C j := by ring
  simpa only [heq] using hd

theorem cyclotomic_coefficients_congruent_mod599 (C : Fin 479 → ℤ)
    (hdiv : (599 : 𝓞 K) ∣ ∑ i : Fin 479, C i • hζ.toInteger ^ (i : ℕ)) :
    ∀ i j : Fin 479, (599 : ℤ) ∣ C i - C j := by
  exact cyclotomic_coefficient_differences_dvd479 hζ 599 C (by simpa using hdiv)

theorem cyclotomic_coefficients_equal_of_bounds599 (C : Fin 479 → ℤ)
    (hlow : ∀ i, 0 ≤ C i) (hhigh : ∀ i, C i ≤ 479)
    (hdiv : (599 : 𝓞 K) ∣ ∑ i : Fin 479, C i • hζ.toInteger ^ (i : ℕ)) :
    ∀ i j : Fin 479, C i = C j := by
  intro i j
  obtain ⟨k, hk⟩ := cyclotomic_coefficients_congruent_mod599 hζ C hdiv i j
  have hi0 := hlow i
  have hj0 := hlow j
  have hi479 := hhigh i
  have hj479 := hhigh j
  omega

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismCyclotomic.lean =====
section
/-! The actual decomposition automorphism and quadratic fixed field in the
479th cyclotomic field. These are arithmetic properties of the field, not
hypotheses about a candidate Hadamard matrix. -/

noncomputable section

namespace HadamardAutomorphism

open NumberField IsCyclotomicExtension
open scoped Pointwise ComplexConjugate

variable (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {479} ℚ K]

local instance cyclotomicPrime599Fact : Fact (Nat.Prime 599) := ⟨prime_599⟩

instance prime599_span_isMaximal : (Ideal.span {(599 : ℤ)}).IsMaximal := by
  simpa only [Nat.cast_ofNat] using Int.ideal_span_isMaximal_of_prime 599

/-- Complex conjugation, defined intrinsically by inversion of the primitive root. -/
def conjugation479 : K ≃ₐ[ℚ] K :=
  fromZetaAut (zeta_spec 479 ℚ K).inv (Polynomial.cyclotomic.irreducible_rat (by decide))

@[simp] theorem conjugation479_zeta :
    conjugation479 K (zeta 479 ℚ K) = (zeta 479 ℚ K)⁻¹ :=
  fromZetaAut_spec (zeta_spec 479 ℚ K).inv
    (Polynomial.cyclotomic.irreducible_rat (by decide))

theorem embedding_conjugation479 (φ : K →+* ℂ) (x : K) :
    φ (conjugation479 K x) = conj (φ x) := by
  have h : (φ.comp (conjugation479 K).toRingHom).toRatAlgHom =
      ((starRingEnd ℂ).comp φ).toRatAlgHom := by
    apply ((zeta_spec 479 ℚ K).powerBasis ℚ).algHom_ext
    change φ (conjugation479 K (zeta 479 ℚ K)) = conj (φ (zeta 479 ℚ K))
    rw [conjugation479_zeta, map_inv₀]
    exact Complex.inv_eq_conj
      (Complex.norm_eq_one_of_pow_eq_one
        (((zeta_spec 479 ℚ K).map_of_injective φ.injective).pow_eq_one) (by decide))
  exact DFunLike.congr_fun h x

theorem conjugation479_sq : conjugation479 K ^ 2 = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply ((zeta_spec 479 ℚ K).powerBasis ℚ).algHom_ext
  simp only [AlgEquiv.coe_toAlgHom, IsPrimitiveRoot.powerBasis_gen, pow_two,
    AlgEquiv.mul_apply, AlgEquiv.one_apply]
  rw [conjugation479_zeta, map_inv₀, conjugation479_zeta, inv_inv]

theorem conjugation479_apply_apply (x : K) :
    conjugation479 K (conjugation479 K x) = x := by
  have h := DFunLike.congr_fun (conjugation479_sq K) x
  simpa only [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply] using h

theorem conjugation479_ne_one : conjugation479 K ≠ 1 := by
  intro h
  have heq : zeta 479 ℚ K = (zeta 479 ℚ K)⁻¹ := by
    simpa only [h, AlgEquiv.one_apply] using conjugation479_zeta K
  have hsq : (zeta 479 ℚ K) ^ 2 = 1 := by
    calc
      (zeta 479 ℚ K) ^ 2 = zeta 479 ℚ K * zeta 479 ℚ K := pow_two _
      _ = zeta 479 ℚ K * (zeta 479 ℚ K)⁻¹ := congrArg (fun x => zeta 479 ℚ K * x) heq
      _ = 1 := mul_inv_cancel₀ ((zeta_spec 479 ℚ K).ne_zero (by decide))
  exact (zeta_spec 479 ℚ K).pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by decide) hsq

theorem conjugation479_order : orderOf (conjugation479 K) = 2 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact orderOf_eq_prime (conjugation479_sq K) (conjugation479_ne_one K)

/-- The automorphism corresponding to multiplication by 599 modulo 479. -/
def frobenius479 : K ≃ₐ[ℚ] K :=
  (IsCyclotomicExtension.Rat.galEquivZMod 479 K).symm residueUnit

@[simp] theorem galEquivZMod_frobenius479 :
    IsCyclotomicExtension.Rat.galEquivZMod 479 K (frobenius479 K) = residueUnit :=
  (IsCyclotomicExtension.Rat.galEquivZMod 479 K).apply_symm_apply _

theorem frobenius479_order : orderOf (frobenius479 K) = 239 := by
  calc
    orderOf (frobenius479 K) =
        orderOf (IsCyclotomicExtension.Rat.galEquivZMod 479 K (frobenius479 K)) :=
      ((IsCyclotomicExtension.Rat.galEquivZMod 479 K).orderOf_eq _).symm
    _ = 239 := by rw [galEquivZMod_frobenius479, unit_order]

theorem frobenius479_pow : frobenius479 K ^ 239 = 1 := by
  rw [← frobenius479_order K]
  exact pow_orderOf_eq_one _

theorem frobenius479_zeta :
    frobenius479 K (zeta 479 ℚ K) = (zeta 479 ℚ K) ^ 120 := by
  rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq 479 K _
    (zeta_spec 479 ℚ K).pow_eq_one, galEquivZMod_frobenius479]
  rfl

/-- The field fixed by the order-239 decomposition subgroup. -/
def quadraticFixedField479 : IntermediateField ℚ K :=
  IntermediateField.fixedField (Subgroup.zpowers (frobenius479 K))

theorem mem_quadraticFixedField479 (x : K) :
    x ∈ quadraticFixedField479 K ↔ frobenius479 K x = x := by
  rw [quadraticFixedField479, IntermediateField.mem_fixedField_iff]
  constructor
  · intro h
    exact h (frobenius479 K) (Subgroup.mem_zpowers _)
  · intro hx f hf
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
    exact MulAction.mem_fixedBy_zpow
      (show x ∈ MulAction.fixedBy K (frobenius479 K) from hx) m

theorem quadraticFixedField479_relative_degree :
    Module.finrank (quadraticFixedField479 K) K = 239 := by
  let := Fintype.ofFinite (K ≃ₐ[ℚ] K)
  change Module.finrank
    (IntermediateField.fixedField (Subgroup.zpowers (frobenius479 K))) K = 239
  rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_eq_fintype_card,
    Fintype.card_zpowers, frobenius479_order K]

theorem cyclotomic479_degree : Module.finrank ℚ K = 478 := by
  rw [IsCyclotomicExtension.Rat.finrank 479 K, Nat.totient_prime prime_479]

theorem quadraticFixedField479_degree :
    Module.finrank ℚ (quadraticFixedField479 K) = 2 := by
  have h := Module.finrank_mul_finrank ℚ (quadraticFixedField479 K) K
  rw [quadraticFixedField479_relative_degree K, cyclotomic479_degree K] at h
  omega

theorem prime599_inertia_degree :
    (Ideal.span {(599 : ℤ)}).inertiaDegIn (𝓞 K) = 239 := by
  simpa only [Nat.cast_ofNat, residue_order] using
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd
      (m := 479) 599 K (by decide)

theorem prime599_ramification_index :
    (Ideal.span {(599 : ℤ)}).ramificationIdxIn (𝓞 K) = 1 := by
  simpa only [Nat.cast_ofNat] using
    IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd
      (m := 479) 599 K (by decide)

theorem prime599_number_of_primes :
    ((Ideal.span {(599 : ℤ)}).primesOver (𝓞 K)).ncard = 2 := by
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {479} ℚ K
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(599 : ℤ)}) (𝓞 K) (K ≃ₐ[ℚ] K)
  rw [prime599_ramification_index K, prime599_inertia_degree K,
    IsGaloisGroup.card_eq_finrank (K ≃ₐ[ℚ] K) ℚ K, cyclotomic479_degree K] at h
  omega

theorem frobenius479_mem_stabilizer (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(599 : ℤ)})] :
    frobenius479 K ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P := by
  have h := IsCyclotomicExtension.Rat.galEquivZMod_stabilizer 479 K 599 P
    (by decide : Nat.Coprime 599 479)
  have hm : residueUnit ∈ (IsCyclotomicExtension.Rat.galEquivZMod 479 K).mapSubgroup
      (MulAction.stabilizer (K ≃ₐ[ℚ] K) P) := by
    rw [h]
    exact Subgroup.mem_zpowers _
  exact (Subgroup.mem_map_equiv
    (f := IsCyclotomicExtension.Rat.galEquivZMod 479 K)).mp hm

theorem frobenius479_fixes_prime (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(599 : ℤ)})] : frobenius479 K • P = P :=
  frobenius479_mem_stabilizer K P

theorem conjugation479_moves_prime (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(599 : ℤ)})] : conjugation479 K • P ≠ P := by
  intro hfix
  have hm := IsCyclotomicExtension.Rat.mem_zpowers_galEquivZMod_of_mem_stabilizer
    479 K 599 P (by decide : Nat.Coprime 599 479)
    (show conjugation479 K ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P from hfix)
  change IsCyclotomicExtension.Rat.galEquivZMod 479 K (conjugation479 K) ∈
    Subgroup.zpowers residueUnit at hm
  have hd := orderOf_dvd_natCard
    (⟨IsCyclotomicExtension.Rat.galEquivZMod 479 K (conjugation479 K), hm⟩ :
      Subgroup.zpowers residueUnit)
  rw [Subgroup.orderOf_mk, Nat.card_zpowers, unit_order,
    (IsCyclotomicExtension.Rat.galEquivZMod 479 K).orderOf_eq,
    conjugation479_order K] at hd
  norm_num at hd

theorem prime599_primes_eq_pair (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(599 : ℤ)})] :
    (Ideal.span {(599 : ℤ)}).primesOver (𝓞 K) = {P, conjugation479 K • P} := by
  have hP : P ∈ (Ideal.span {(599 : ℤ)}).primesOver (𝓞 K) :=
    ⟨inferInstance, inferInstance⟩
  have hQ : conjugation479 K • P ∈ (Ideal.span {(599 : ℤ)}).primesOver (𝓞 K) :=
    ⟨inferInstance, inferInstance⟩
  have hne := (conjugation479_moves_prime K P).symm
  exact (Set.eq_of_subset_of_ncard_le (Set.pair_subset hP hQ)
    (by rw [prime599_number_of_primes K, Set.ncard_pair hne])
    (Set.finite_of_ncard_ne_zero (by rw [prime599_number_of_primes K]; decide))).symm

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismCyclotomicCharacter.lean =====
section
/-! The primitive character with values in the actual ring of integers,
together with the conjugation structures needed for Fourier matrices. -/

noncomputable section

namespace HadamardAutomorphism

open NumberField IsCyclotomicExtension
open scoped Pointwise

variable (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {479} ℚ K]

def integerZeta479 : 𝓞 K := (zeta_spec 479 ℚ K).toInteger

@[simp] theorem integerZeta479_coe :
    (integerZeta479 K : K) = zeta 479 ℚ K := rfl

theorem integerZeta479_primitive : IsPrimitiveRoot (integerZeta479 K) 479 :=
  (zeta_spec 479 ℚ K).toInteger_isPrimitiveRoot

def integerCyclotomicChar479 : AddChar (ZMod 479) (𝓞 K) :=
  AddChar.zmodChar 479 (integerZeta479_primitive K).pow_eq_one

theorem integerCyclotomicChar479_apply (a : ZMod 479) :
    integerCyclotomicChar479 K a = (zeta_spec 479 ℚ K).toInteger ^ a.val := rfl

theorem integerCyclotomicChar479_coe (a : ZMod 479) :
    (integerCyclotomicChar479 K a : K) = (zeta 479 ℚ K) ^ a.val := rfl

@[simp] theorem integerCyclotomicChar479_one :
    integerCyclotomicChar479 K 1 = integerZeta479 K := by
  change (integerZeta479 K) ^ (1 : ZMod 479).val = integerZeta479 K
  rw [ZMod.val_one'' (n := 479) (by decide), pow_one]

theorem integerCyclotomicChar479_primitive :
    (integerCyclotomicChar479 K).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root 479 (integerZeta479_primitive K)

theorem integerCyclotomicChar479_nontrivial : integerCyclotomicChar479 K ≠ 1 := by
  rw [AddChar.zmod_char_ne_one_iff, integerCyclotomicChar479_one]
  exact (integerZeta479_primitive K).ne_one (by decide)

theorem conjugation479_integerChar (a : ZMod 479) :
    conjugation479 K • integerCyclotomicChar479 K a =
      integerCyclotomicChar479 K (-a) := by
  apply RingOfIntegers.ext
  change conjugation479 K ((zeta 479 ℚ K) ^ a.val) = (zeta 479 ℚ K) ^ (-a).val
  rw [map_pow, conjugation479_zeta, inv_pow]
  exact (AddChar.map_neg_eq_inv
    (AddChar.zmodChar 479 (zeta_spec 479 ℚ K).pow_eq_one) a).symm

theorem integerCyclotomicChar479_norm (a : ZMod 479) :
    (conjugation479 K • integerCyclotomicChar479 K a) *
      integerCyclotomicChar479 K a = 1 := by
  rw [conjugation479_integerChar, ← AddChar.map_add_eq_mul,
    neg_add_cancel, AddChar.map_zero_eq_one]

/-- The intrinsic involution as an explicitly chosen star structure on the field. -/
@[instance_reducible]
def cyclotomicStarRing479 : StarRing K where
  star := conjugation479 K
  star_involutive := conjugation479_apply_apply K
  star_mul x y := by rw [map_mul, mul_comm]
  star_add := map_add (conjugation479 K)

/-- The same involution on the ring of integers. Install this structure locally
when applying the generic Fourier theorems. -/
@[instance_reducible]
def integerCyclotomicStarRing479 : StarRing (𝓞 K) where
  star x := conjugation479 K • x
  star_involutive x := by
    apply RingOfIntegers.ext
    exact conjugation479_apply_apply K (x : K)
  star_mul x y := by rw [smul_mul', mul_comm]
  star_add := smul_add (conjugation479 K)

section FieldStar

local instance characterFieldStarRing479 : StarRing K := cyclotomicStarRing479 K

@[simp] theorem star_eq_conjugation479 (x : K) : star x = conjugation479 K x := rfl

end FieldStar

section IntegerStar

local instance characterIntegerStarRing479 : StarRing (𝓞 K) := integerCyclotomicStarRing479 K

@[simp] theorem integer_star_eq_conjugation479 (x : 𝓞 K) :
    star x = conjugation479 K • x := rfl

@[simp] theorem integer_star_coe (x : 𝓞 K) :
    ((star x : 𝓞 K) : K) = conjugation479 K (x : K) := rfl

theorem star_integerCyclotomicChar479 (a : ZMod 479) :
    star (integerCyclotomicChar479 K a) = integerCyclotomicChar479 K (-a) :=
  conjugation479_integerChar K a

theorem integerCyclotomicChar479_star_norm (a : ZMod 479) :
    star (integerCyclotomicChar479 K a) * integerCyclotomicChar479 K a = 1 :=
  integerCyclotomicChar479_norm K a

end IntegerStar

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismAutocorrelation.lean =====
section
/-! The literal Fourier norm of a cyclic support has its actual overlap
counts as coefficients. Divisibility by 599 then forces a binary support
on 479 positions to be empty or full.
-/

noncomputable section

namespace HadamardAutomorphism

open NumberField IsCyclotomicExtension
open scoped BigOperators Pointwise

section FiniteCorrelation

variable {q : ℕ} [NeZero q] {R : Type*} [CommRing R]

theorem support_shift_sum (χ : AddChar (ZMod q) R) (D : Finset (ZMod q))
    (x : ZMod q) :
    (∑ y ∈ D, χ (y - x)) = ∑ g : ZMod q, if x + g ∈ D then χ g else 0 := by
  classical
  have h := Fintype.sum_equiv (Equiv.addLeft x)
    (fun g => if x + g ∈ D then χ g else 0)
    (fun y => if y ∈ D then χ (y - x) else 0)
    (by intro g; simp)
  have hr : (∑ y : ZMod q, if y ∈ D then χ (y - x) else 0) =
      ∑ y ∈ D, χ (y - x) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hr] at h
  exact h.symm

theorem support_character_correlation (χ : AddChar (ZMod q) R)
    (D : Finset (ZMod q)) :
    (∑ x ∈ D, χ (-x)) * (∑ y ∈ D, χ y) =
      ∑ g : ZMod q, binaryAutocorrelation D g • χ g := by
  classical
  calc
    (∑ x ∈ D, χ (-x)) * (∑ y ∈ D, χ y) =
        ∑ x ∈ D, ∑ y ∈ D, χ (-x) * χ y := by
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum]
    _ = ∑ x ∈ D, ∑ y ∈ D, χ (y - x) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [← AddChar.map_add_eq_mul]
      congr 1
      simp [sub_eq_add_neg, add_comm]
    _ = ∑ x ∈ D, ∑ g : ZMod q, if x + g ∈ D then χ g else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      exact support_shift_sum χ D x
    _ = ∑ g : ZMod q, ∑ x ∈ D, if x + g ∈ D then χ g else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ g : ZMod q, binaryAutocorrelation D g • χ g := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [← Finset.sum_filter]
      simp [binaryAutocorrelation]

end FiniteCorrelation

section CyclotomicSupport

variable (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {479} ℚ K]

def supportFourier479 (D : Finset (ZMod 479)) : 𝓞 K :=
  ∑ a ∈ D, (zeta_spec 479 ℚ K).toInteger ^ a.val

theorem supportFourier479_eq_sum_char (D : Finset (ZMod 479)) :
    supportFourier479 K D = ∑ a ∈ D, integerCyclotomicChar479 K a := by
  simp only [supportFourier479, integerCyclotomicChar479_apply]

theorem supportFourier479_conjugate (D : Finset (ZMod 479)) :
    conjugation479 K • supportFourier479 K D =
      ∑ a ∈ D, integerCyclotomicChar479 K (-a) := by
  rw [supportFourier479_eq_sum_char, Finset.smul_sum]
  simp only [conjugation479_integerChar]

theorem supportFourier479_norm (D : Finset (ZMod 479)) :
    supportFourier479 K D * (conjugation479 K • supportFourier479 K D) =
      ∑ g : ZMod 479, binaryAutocorrelation D g • integerCyclotomicChar479 K g := by
  rw [supportFourier479_conjugate, supportFourier479_eq_sum_char, mul_comm]
  exact support_character_correlation (integerCyclotomicChar479 K) D

theorem supportFourier479_norm_coefficients (D : Finset (ZMod 479)) :
    supportFourier479 K D * (conjugation479 K • supportFourier479 K D) =
      ∑ i : Fin 479, (binaryAutocorrelation D i : ℤ) •
        (zeta_spec 479 ℚ K).toInteger ^ (i : ℕ) := by
  rw [supportFourier479_norm]
  symm
  apply Fintype.sum_equiv (Equiv.refl _ : Fin 479 ≃ ZMod 479)
  intro i
  simp only [Equiv.refl_apply, natCast_zsmul]
  rfl

theorem supportFourier479_norm_dvd_forces_constant (D : Finset (ZMod 479))
    (hdiv : (599 : 𝓞 K) ∣
      supportFourier479 K D * (conjugation479 K • supportFourier479 K D)) :
    D = ∅ ∨ D = Finset.univ := by
  classical
  rw [supportFourier479_norm_coefficients] at hdiv
  let C : Fin 479 → ℤ := fun i => (binaryAutocorrelation D i : ℤ)
  have hlow (i : Fin 479) : 0 ≤ C i := Int.natCast_nonneg _
  have hhigh (i : Fin 479) : C i ≤ 479 := by
    change (binaryAutocorrelation D i : ℤ) ≤ 479
    exact_mod_cast binaryAutocorrelation_le_modulus D i
  have hall := cyclotomic_coefficients_equal_of_bounds599 (zeta_spec 479 ℚ K)
    C hlow hhigh hdiv
  have heq : binaryAutocorrelation D 1 = binaryAutocorrelation D 0 := by
    have heqZ := hall (1 : ZMod 479) (0 : ZMod 479)
    change (binaryAutocorrelation D 1 : ℤ) = (binaryAutocorrelation D 0 : ℤ) at heqZ
    exact_mod_cast heqZ
  by_cases hne : D.Nonempty
  · right
    by_contra hproper
    exact (ne_of_lt (binaryAutocorrelation_one_lt D hne hproper)) heq
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)

theorem supportFourier479_norm_not_dvd (D : Finset (ZMod 479))
    (hne : D.Nonempty) (hproper : D ≠ Finset.univ) :
    ¬ (599 : 𝓞 K) ∣
      supportFourier479 K D * (conjugation479 K • supportFourier479 K D) := by
  intro hdiv
  rcases supportFourier479_norm_dvd_forces_constant K D hdiv with hempty | hfull
  · exact hne.ne_empty hempty
  · exact hproper hfull

theorem support_norm_divisible_forces_constant (D : Finset (ZMod 479))
    (hdiv : (599 : 𝓞 K) ∣
      (∑ a ∈ D, integerCyclotomicChar479 K a) *
        (conjugation479 K • ∑ a ∈ D, integerCyclotomicChar479 K a)) :
    D = ∅ ∨ D = Finset.univ := by
  apply supportFourier479_norm_dvd_forces_constant K D
  simpa only [supportFourier479_eq_sum_char] using hdiv

end CyclotomicSupport

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismCyclotomicPrimes.lean =====
section
/-! The two actual primes above 599 are distinct, unramified, and comaximal.
Their intersection is the principal ideal generated by 599. -/

noncomputable section

namespace HadamardAutomorphism

open NumberField IsCyclotomicExtension
open scoped Pointwise

variable (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {479} ℚ K]

local instance splittingPrime599Fact : Fact (Nat.Prime 599) := ⟨prime_599⟩

theorem prime599_individual_ramification (P : Ideal (𝓞 K)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(599 : ℤ)})] : P.ramificationIdx ℤ = 1 := by
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {479} ℚ K
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx
    (Ideal.span {(599 : ℤ)}) P (K ≃ₐ[ℚ] K)]
  exact prime599_ramification_index K

theorem prime599_ideal_factorization (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(599 : ℤ)})] :
    Ideal.span {(599 : 𝓞 K)} = P * (conjugation479 K • P) := by
  classical
  have hp : (Ideal.span {(599 : ℤ)}) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    norm_num
  have h := Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 K) hp
  have hne : P ≠ conjugation479 K • P := (conjugation479_moves_prime K P).symm
  simpa [Ideal.map_span, prime599_primes_eq_pair K P, hne,
    prime599_individual_ramification K P,
    prime599_individual_ramification K (conjugation479 K • P)] using h

theorem prime599_ideal_intersection (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(599 : ℤ)})] :
    P ⊓ (conjugation479 K • P) = Ideal.span {(599 : 𝓞 K)} := by
  have hmax : (conjugation479 K • P).IsMaximal :=
    Ideal.IsMaximal.of_liesOver_isMaximal (conjugation479 K • P)
      (Ideal.span {(599 : ℤ)})
  have hcop := Ideal.IsMaximal.coprime_of_ne
    (inferInstance : P.IsMaximal) hmax (conjugation479_moves_prime K P).symm
  rw [← Ideal.mul_eq_inf_of_coprime hcop]
  exact (prime599_ideal_factorization K P).symm

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismDescentIdeals.lean =====
section
/-! Ideals supported above 599 are fixed by the actual cyclotomic Frobenius.
In particular an algebraic integer dividing a power of 599 is associated to
its Frobenius image. -/

noncomputable section

namespace HadamardAutomorphism

open NumberField IsCyclotomicExtension Ideal UniqueFactorizationMonoid
open scoped Pointwise

variable (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {479} ℚ K]

local instance descentPrime599Fact : Fact (Nat.Prime 599) := ⟨prime_599⟩

omit [IsCyclotomicExtension {479} ℚ K] in
theorem prime_liesOver599_of_contains_divisor (u : 𝓞 K) (hu : u ≠ 0)
    (r : ℕ) (hu599 : u ∣ (599 : 𝓞 K) ^ r)
    (P : Ideal (𝓞 K)) (hP : P ∈ normalizedFactors (Ideal.span {u})) :
    P.IsMaximal ∧ P.LiesOver (Ideal.span {(599 : ℤ)}) := by
  have hI : (Ideal.span {u} : Ideal (𝓞 K)) ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr hu
  have hprime := (Ideal.mem_normalizedFactors_iff hI).mp hP
  let : P.IsPrime := hprime.1
  have huP : u ∈ P := hprime.2 (Ideal.mem_span_singleton_self u)
  have hpP : (599 : 𝓞 K) ∈ P := by
    have hpow : (599 : 𝓞 K) ^ r ∈ P := P.mem_of_dvd hu599 huP
    exact hprime.1.mem_of_pow_mem r hpow
  have hP0 : P ≠ ⊥ := by
    intro h
    have hp0 : (599 : 𝓞 K) = 0 := by simpa only [h, Ideal.mem_bot] using hpP
    exact (by norm_num : (599 : 𝓞 K) ≠ 0) hp0
  have hmax : P.IsMaximal := hprime.1.isMaximal hP0
  refine ⟨hmax, ?_⟩
  rw [Ideal.liesOver_iff]
  apply Ideal.IsMaximal.eq_of_le
    (inferInstance : (Ideal.span {(599 : ℤ)}).IsMaximal)
    Ideal.IsPrime.ne_top'
  rw [Ideal.span_singleton_le_iff_mem, Ideal.under_def, Ideal.mem_comap, map_ofNat]
  exact hpP

theorem frobenius479_fixes_divisor_ideal (u : 𝓞 K) (hu : u ≠ 0)
    (r : ℕ) (hu599 : u ∣ (599 : 𝓞 K) ^ r) :
    frobenius479 K • (Ideal.span {u} : Ideal (𝓞 K)) = Ideal.span {u} := by
  classical
  have hI : (Ideal.span {u} : Ideal (𝓞 K)) ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr hu
  have hf : ∀ P ∈ normalizedFactors (Ideal.span {u}), frobenius479 K • P = P := by
    intro P hP
    obtain ⟨hmax, hover⟩ := prime_liesOver599_of_contains_divisor K u hu r hu599 P hP
    let := hmax
    let := hover
    exact frobenius479_fixes_prime K P
  calc
    frobenius479 K • (Ideal.span {u} : Ideal (𝓞 K)) =
        frobenius479 K • (normalizedFactors (Ideal.span {u})).prod :=
      congrArg (frobenius479 K • ·) (Ideal.prod_normalizedFactors_eq_self hI).symm
    _ = ((normalizedFactors (Ideal.span {u})).map (frobenius479 K • ·)).prod :=
      Multiset.smul_prod'
    _ = (normalizedFactors (Ideal.span {u})).prod := by
      congr 1
      exact (Multiset.map_congr rfl hf).trans (Multiset.map_id' _)
    _ = Ideal.span {u} := Ideal.prod_normalizedFactors_eq_self hI

theorem frobenius479_associated (u : 𝓞 K) (hu : u ≠ 0)
    (r : ℕ) (hu599 : u ∣ (599 : 𝓞 K) ^ r) :
    Associated (frobenius479 K • u) u := by
  apply Ideal.span_singleton_eq_span_singleton.mp
  simpa only [Ideal.smul_closure, Set.smul_set_singleton] using
    frobenius479_fixes_divisor_ideal K u hu r hu599

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismDescentUnits.lean =====
section
/-! The unit step of the quadratic descent. The quotient of an integer of
constant complex norm by its Frobenius image is a root of unity. Its sign is
eliminated using the odd order of Frobenius. -/

noncomputable section

namespace HadamardAutomorphism

open NumberField IsCyclotomicExtension
open scoped Pointwise ComplexConjugate

variable (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {479} ℚ K]

theorem norm_embedding_sq_of_norm_cube (u : K)
    (hu : u * conjugation479 K u = (599 : K) ^ 3) (φ : K →+* ℂ) :
    ‖φ u‖ ^ 2 = (599 : ℝ) ^ 3 := by
  have h := congrArg (fun x : K => ‖φ x‖) hu
  simp only [map_mul, norm_mul, embedding_conjugation479, Complex.norm_conj,
    map_pow, map_ofNat, norm_pow, Complex.norm_ofNat] at h
  simpa only [pow_two] using h

theorem norm_embedding_eq_of_norm_cube (u : K)
    (hu : u * conjugation479 K u = (599 : K) ^ 3)
    (φ ψ : K →+* ℂ) : ‖φ u‖ = ‖ψ u‖ := by
  have hφ := norm_embedding_sq_of_norm_cube K u hu φ
  have hψ := norm_embedding_sq_of_norm_cube K u hu ψ
  nlinarith [norm_nonneg (φ u), norm_nonneg (ψ u)]

theorem frobenius_ratio_root (u : 𝓞 K) (hu : u ≠ 0)
    (hnorm : (u : K) * conjugation479 K u = (599 : K) ^ 3) :
    ∃ ε : K, frobenius479 K u = ε * u ∧ ε ^ 958 = 1 := by
  have hdvd : u ∣ (599 : 𝓞 K) ^ 3 := by
    refine ⟨conjugation479 K • u, ?_⟩
    apply RingOfIntegers.ext
    exact hnorm.symm
  obtain ⟨ε, hε⟩ := (frobenius479_associated K u hu 3 hdvd).symm
  have heq : frobenius479 K (u : K) = (ε : K) * u := by
    have h := congrArg (algebraMap (𝓞 K) K) hε
    rw [map_mul] at h
    change (u : K) * (ε : K) = frobenius479 K (u : K) at h
    exact h.symm.trans (mul_comm _ _)
  have hn (φ : K →+* ℂ) : ‖φ (ε : K)‖ = 1 := by
    have hu0 : φ (u : K) ≠ 0 :=
      (map_ne_zero_iff φ φ.injective).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hu)
    have he := norm_embedding_eq_of_norm_cube K (u : K) hnorm
      (φ.comp (frobenius479 K).toRingHom) φ
    change ‖φ (frobenius479 K (u : K))‖ = ‖φ (u : K)‖ at he
    rw [heq, map_mul, norm_mul] at he
    exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr hu0)) (by simpa using he)
  obtain ⟨n, hn0, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one K ℂ
    ε.val.isIntegral_coe hn
  have hfin : IsOfFinOrder (ε : K) := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn0, hpow⟩
  let : NeZero (orderOf (ε : K)) := ⟨hfin.orderOf_pos.ne'⟩
  have hd := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot
    (IsPrimitiveRoot.orderOf (ε : K))
  have ht : NumberField.Units.torsionOrder K = 958 := by
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 479)]
    have hodd : Odd (479 : ℕ) := by decide
    rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
  rw [ht] at hd
  exact ⟨ε, heq, orderOf_dvd_iff_pow_eq_one.mp hd⟩

omit [IsCyclotomicExtension {479} ℚ K] in
theorem automorphism_neg_eigenvector_iterate (σ : K ≃ₐ[ℚ] K) (x : K)
    (hx : σ x = -x) (n : ℕ) : (σ ^ n) x = (-1 : K) ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, map_neg,
      map_one, hx, pow_succ]
    ring

theorem frobenius_ratio_pow479 (u ε : K) (hu : u ≠ 0)
    (hε : frobenius479 K u = ε * u) (hroot : ε ^ 958 = 1) : ε ^ 479 = 1 := by
  have hs : (ε ^ 479) ^ 2 = 1 := by simpa only [← pow_mul] using hroot
  rcases sq_eq_one_iff.mp hs with h | h
  · exact h
  · have hv : frobenius479 K (u ^ 479) = -(u ^ 479) := by
      rw [map_pow, hε, mul_pow, h, neg_one_mul]
    have hi := automorphism_neg_eigenvector_iterate K (frobenius479 K) (u ^ 479) hv 239
    rw [frobenius479_pow, AlgEquiv.one_apply] at hi
    norm_num at hi
    exact False.elim ((pow_ne_zero 479 hu) (by linear_combination (1 / 2 : K) * hi))

theorem root_twist_frobenius_fixed (u ε : K) (hε : frobenius479 K u = ε * u)
    (hroot : ε ^ 479 = 1) :
    ∃ k : ℕ, frobenius479 K ((zeta 479 ℚ K) ^ k * u) = (zeta 479 ℚ K) ^ k * u := by
  obtain ⟨j, _, hj⟩ := (zeta_spec 479 ℚ K).eq_pow_of_pow_eq_one hroot
  refine ⟨161 * j, ?_⟩
  rw [map_mul, map_pow, frobenius479_zeta, hε, ← hj]
  have hexp : 120 * (161 * j) + j = 161 * j + 479 * (40 * j) := by omega
  rw [← mul_assoc, ← pow_mul, ← pow_add, hexp, pow_add,
    pow_mul (zeta 479 ℚ K) 479 (40 * j),
    (zeta_spec 479 ℚ K).pow_eq_one, one_pow, mul_one]

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismCyclotomicGauss.lean =====
section
/-! A literal generator of the quadratic fixed field. The quadratic Gauss
sum has square -479, is fixed by 599-Frobenius, and is negated by conjugation. -/

noncomputable section

namespace HadamardAutomorphism

open NumberField IsCyclotomicExtension

variable (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {479} ℚ K]

local instance gaussPrime479Fact : Fact (Nat.Prime 479) := ⟨prime_479⟩

def quadraticChar479 : MulChar (ZMod 479) K :=
  (quadraticChar (ZMod 479)).ringHomComp (Int.castRingHom K)

def cyclotomicAddChar479 : AddChar (ZMod 479) K :=
  AddChar.zmodChar 479 (zeta_spec 479 ℚ K).pow_eq_one

def quadraticGenerator479 : K := gaussSum (quadraticChar479 K) (cyclotomicAddChar479 K)

omit [NumberField K] [IsCyclotomicExtension {479} ℚ K] in
theorem quadraticChar479_neg_one : quadraticChar479 K (-1) = -1 := by
  have h : quadraticChar (ZMod 479) (-1) = -1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two
      (by rw [ZMod.ringChar_zmod_n]; decide : ringChar (ZMod 479) ≠ 2)
      (neg_ne_zero.mpr one_ne_zero)]
    norm_num [ZMod.card]
    decide
  simp only [quadraticChar479, MulChar.ringHomComp_apply, h,
    Int.coe_castRingHom, Int.cast_neg, Int.cast_one]

omit [NumberField K] [IsCyclotomicExtension {479} ℚ K] in
theorem quadraticChar479_residueUnit : quadraticChar479 K (residueUnit : ZMod 479) = 1 := by
  have h : quadraticChar (ZMod 479) (599 : ZMod 479) = 1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two
      (by rw [ZMod.ringChar_zmod_n]; decide : ringChar (ZMod 479) ≠ 2)
      (by decide : (599 : ZMod 479) ≠ 0)]
    norm_num only [ZMod.card, Nat.reduceDiv, residue_power, ite_true]
  simp only [quadraticChar479, MulChar.ringHomComp_apply, coe_residueUnit,
    h, Int.coe_castRingHom, Int.cast_one]

omit [IsCyclotomicExtension {479} ℚ K] in
theorem quadraticChar479_nontrivial : quadraticChar479 K ≠ 1 := by
  intro h
  have hh := quadraticChar479_neg_one K
  rw [h, MulChar.one_apply isUnit_neg_one] at hh
  exact (by norm_num : (1 : K) ≠ -1) hh

theorem quadraticGenerator479_sq : quadraticGenerator479 K ^ 2 = (-479 : K) := by
  have h := gaussSum_sq (quadraticChar479_nontrivial K)
    ((quadraticChar_isQuadratic (ZMod 479)).comp (Int.castRingHom K))
    (AddChar.zmodChar_primitive_of_primitive_root 479 (zeta_spec 479 ℚ K))
  simpa only [quadraticGenerator479, cyclotomicAddChar479,
    quadraticChar479_neg_one, ZMod.card, Nat.cast_ofNat, neg_one_mul] using h

theorem frobenius479_zeta599 :
    frobenius479 K (zeta 479 ℚ K) = (zeta 479 ℚ K) ^ 599 := by
  rw [frobenius479_zeta, pow_eq_pow_mod 599 (zeta_spec 479 ℚ K).pow_eq_one]

theorem frobenius479_addChar (a : ZMod 479) :
    frobenius479 K (cyclotomicAddChar479 K a) =
      (cyclotomicAddChar479 K).mulShift residueUnit a := by
  change frobenius479 K ((zeta 479 ℚ K) ^ a.val) =
    cyclotomicAddChar479 K ((residueUnit : ZMod 479) * a)
  have hmul : (599 : ZMod 479) * a = 599 • a := by
    simpa only [Nat.cast_ofNat] using (nsmul_eq_mul 599 a).symm
  rw [coe_residueUnit, hmul, AddChar.map_nsmul_eq_pow]
  change frobenius479 K ((zeta 479 ℚ K) ^ a.val) =
    ((zeta 479 ℚ K) ^ a.val) ^ 599
  rw [map_pow, frobenius479_zeta599, pow_right_comm]

theorem quadraticGenerator479_fixed :
    frobenius479 K (quadraticGenerator479 K) = quadraticGenerator479 K := by
  have hmap : frobenius479 K (quadraticGenerator479 K) =
      gaussSum (quadraticChar479 K) ((cyclotomicAddChar479 K).mulShift residueUnit) := by
    simp only [quadraticGenerator479, gaussSum, map_sum, map_mul,
      frobenius479_addChar, quadraticChar479, MulChar.ringHomComp_apply,
      Int.coe_castRingHom, map_intCast]
  rw [hmap]
  simpa only [quadraticChar479_residueUnit, one_mul, quadraticGenerator479] using
    gaussSum_mulShift (quadraticChar479 K) (cyclotomicAddChar479 K) residueUnit

theorem conjugation479_addChar (a : ZMod 479) :
    conjugation479 K (cyclotomicAddChar479 K a) =
      (cyclotomicAddChar479 K).mulShift (-1) a := by
  change conjugation479 K ((zeta 479 ℚ K) ^ a.val) =
    cyclotomicAddChar479 K ((-1 : ZMod 479) * a)
  rw [neg_one_mul, AddChar.map_neg_eq_inv]
  change conjugation479 K ((zeta 479 ℚ K) ^ a.val) =
    ((zeta 479 ℚ K) ^ a.val)⁻¹
  rw [map_pow, conjugation479_zeta, inv_pow]

theorem quadraticGenerator479_conjugate :
    conjugation479 K (quadraticGenerator479 K) = -quadraticGenerator479 K := by
  have hmap : conjugation479 K (quadraticGenerator479 K) =
      gaussSum (quadraticChar479 K) ((cyclotomicAddChar479 K).mulShift (-1)) := by
    simp only [quadraticGenerator479, gaussSum, map_sum, map_mul,
      conjugation479_addChar, quadraticChar479, MulChar.ringHomComp_apply,
      Int.coe_castRingHom, map_intCast]
  have h := gaussSum_mulShift (quadraticChar479 K) (cyclotomicAddChar479 K)
    (-1 : (ZMod 479)ˣ)
  rw [Units.val_neg, Units.val_one, quadraticChar479_neg_one, neg_one_mul, ← hmap] at h
  exact neg_eq_iff_eq_neg.mp h

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismCyclotomicQuadratic.lean =====
section
/-! Rational coordinates of the actual quadratic fixed field. For integral
elements the rational trace coordinate is an integer. -/

noncomputable section

namespace HadamardAutomorphism

open NumberField IsCyclotomicExtension

variable (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {479} ℚ K]

theorem quadraticGenerator479_not_rational (a : ℚ) :
    (a : K) ≠ quadraticGenerator479 K := by
  intro h
  have hc := congrArg (conjugation479 K) h
  rw [map_ratCast, quadraticGenerator479_conjugate] at hc
  have hz : quadraticGenerator479 K = 0 := by
    linear_combination (1 / 2 : K) * hc - (1 / 2 : K) * h
  have hs := quadraticGenerator479_sq K
  rw [hz] at hs
  norm_num at hs

def quadraticGeneratorInFixed479 : quadraticFixedField479 K :=
  ⟨quadraticGenerator479 K,
    (mem_quadraticFixedField479 K _).mpr (quadraticGenerator479_fixed K)⟩

@[simp] theorem quadraticGeneratorInFixed479_coe :
    (quadraticGeneratorInFixed479 K : K) = quadraticGenerator479 K := by
  simp only [quadraticGeneratorInFixed479]

theorem quadraticFixedField479_coordinates (v : K) (hv : v ∈ quadraticFixedField479 K) :
    ∃ a b : ℚ, v = (a : K) + (b : K) * quadraticGenerator479 K := by
  let g : quadraticFixedField479 K := quadraticGeneratorInFixed479 K
  have hg : (g : K) = quadraticGenerator479 K := quadraticGeneratorInFixed479_coe K
  have hli : LinearIndependent ℚ ![(1 : quadraticFixedField479 K), g] := by
    rw [LinearIndependent.pair_iff' one_ne_zero]
    intro a ha
    apply quadraticGenerator479_not_rational K a
    have h := congrArg (fun x : quadraticFixedField479 K => (x : K)) ha
    rw [IntermediateField.coe_smul, IntermediateField.coe_one,
      Algebra.smul_def, mul_one] at h
    rw [eq_ratCast, hg] at h
    exact h
  have hcard : Fintype.card (Fin 2) = Module.finrank ℚ (quadraticFixedField479 K) := by
    rw [Fintype.card_fin, quadraticFixedField479_degree K]
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : (B : Fin 2 → quadraticFixedField479 K) = ![1, g] :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  let w : quadraticFixedField479 K := ⟨v, hv⟩
  refine ⟨B.repr w 0, B.repr w 1, ?_⟩
  have h := B.sum_repr w
  have he : B.repr w 0 • (1 : quadraticFixedField479 K) + B.repr w 1 • g = w := by
    simpa only [Fin.sum_univ_two, hB,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have he' := congrArg (fun x : quadraticFixedField479 K => (x : K)) he
  have hcoe (a b : ℚ) :
      ((a • (1 : quadraticFixedField479 K) + b • g : quadraticFixedField479 K) : K) =
        (a : K) + (b : K) * quadraticGenerator479 K := by
    rw [IntermediateField.coe_add, IntermediateField.coe_smul,
      IntermediateField.coe_smul, IntermediateField.coe_one,
      Algebra.smul_def, Algebra.smul_def, mul_one, eq_ratCast, eq_ratCast, hg]
  exact he'.symm.trans (hcoe _ _)

theorem conjugate_of_quadratic_coordinates (v : K) (a b : ℚ)
    (hv : v = (a : K) + (b : K) * quadraticGenerator479 K) :
    conjugation479 K v = (a : K) - (b : K) * quadraticGenerator479 K := by
  rw [hv, map_add, map_mul, map_ratCast, map_ratCast, quadraticGenerator479_conjugate]
  ring

theorem integer_trace_coordinate (v : 𝓞 K) (a b : ℚ)
    (hv : (v : K) = (a : K) + (b : K) * quadraticGenerator479 K) :
    ∃ A : ℤ, (A : ℚ) = 2 * a := by
  have hi : IsIntegral ℤ ((v : K) + conjugation479 K v) :=
    v.isIntegral_coe.add (map_isIntegral_int (conjugation479 K) v.isIntegral_coe)
  have he : (v : K) + conjugation479 K v = ((2 * a : ℚ) : K) := by
    rw [conjugate_of_quadratic_coordinates K (v : K) a b hv, hv]
    push_cast
    ring
  rw [he, ← eq_ratCast (algebraMap ℚ K), isIntegral_algebraMap_iff (algebraMap ℚ K).injective] at hi
  obtain ⟨A, hA⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact ⟨A, hA⟩

theorem norm_of_quadratic_coordinates (v : K) (a b : ℚ)
    (hv : v = (a : K) + (b : K) * quadraticGenerator479 K) :
    v * conjugation479 K v = ((a ^ 2 + 479 * b ^ 2 : ℚ) : K) := by
  rw [conjugate_of_quadratic_coordinates K v a b hv, hv]
  push_cast
  linear_combination -((b : K) ^ 2) * quadraticGenerator479_sq K

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismArithmetic.lean =====
section
/-! Kernel-checked quadratic-form certificates for the norm obstruction. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace HadamardAutomorphism

private def noSquareCheck (C d B : ℕ) : Bool :=
  (List.range B).all (fun b => decide ((Nat.sqrt (C - d * b ^ 2)) ^ 2 ≠ C - d * b ^ 2))

unseal Nat.sqrt.iter in
private theorem prime_no_square_certificate : noSquareCheck (4 * 599) 479 3 = true := by
  decide

unseal Nat.sqrt.iter in
private theorem cube_no_square_certificate : noSquareCheck (4 * 599 ^ 3) 479 1340 = true := by
  decide

private theorem square_excluded_of_sqrt_certificate (a b C d B : ℕ)
    (hb : b < B)
    (hcert : noSquareCheck C d B = true) :
    a ^ 2 + d * b ^ 2 ≠ C := by
  intro h
  have ha : a ^ 2 = C - d * b ^ 2 := by omega
  have hs : Nat.sqrt (C - d * b ^ 2) = a := by rw [← ha, Nat.sqrt_eq']
  have hne : (Nat.sqrt (C - d * b ^ 2)) ^ 2 ≠ C - d * b ^ 2 := by
    have hall := List.all_eq_true.mp hcert
    exact of_decide_eq_true (hall b (List.mem_range.mpr hb))
  exact hne (by simpa only [hs] using ha)

theorem no_norm_prime_nat (a b : ℕ) : a ^ 2 + 479 * b ^ 2 ≠ 4 * 599 := by
  intro h
  have hb : b < 3 := by
    by_contra hb
    have hb' : 3 ≤ b := by omega
    have hsq := Nat.pow_le_pow_left hb' 2
    nlinarith
  exact square_excluded_of_sqrt_certificate a b (4 * 599) 479 3 hb
    prime_no_square_certificate h

theorem no_norm_cube_nat (a b : ℕ) : a ^ 2 + 479 * b ^ 2 ≠ 4 * 599 ^ 3 := by
  intro h
  have hb : b < 1340 := by
    by_contra hb
    have hb' : 1340 ≤ b := by omega
    have hsq := Nat.pow_le_pow_left hb' 2
    nlinarith
  exact square_excluded_of_sqrt_certificate a b (4 * 599 ^ 3) 479 1340 hb
    cube_no_square_certificate h

theorem no_norm_prime (a b : ℤ) : a ^ 2 + 479 * b ^ 2 ≠ 4 * 599 := by
  intro h
  have hh : (a.natAbs : ℤ) ^ 2 + 479 * (b.natAbs : ℤ) ^ 2 = 4 * 599 := by
    simpa only [Int.natAbs_pow_two] using h
  have hN : a.natAbs ^ 2 + 479 * b.natAbs ^ 2 = 4 * 599 := by exact_mod_cast hh
  exact no_norm_prime_nat _ _ hN

theorem no_norm_cube (a b : ℤ) : a ^ 2 + 479 * b ^ 2 ≠ 4 * 599 ^ 3 := by
  intro h
  have hh : (a.natAbs : ℤ) ^ 2 + 479 * (b.natAbs : ℤ) ^ 2 = 4 * 599 ^ 3 := by
    simpa only [Int.natAbs_pow_two] using h
  have hN : a.natAbs ^ 2 + 479 * b.natAbs ^ 2 = 4 * 599 ^ 3 := by exact_mod_cast hh
  exact no_norm_cube_nat _ _ hN

theorem norm_fifth_witness :
    (8054400 : ℤ) ^ 2 + 479 * 159859 ^ 2 = 599 ^ 5 ∧
      ¬ (599 : ℤ) ∣ 8054400 ∧ ¬ (599 : ℤ) ∣ 159859 := by norm_num

theorem class_exponent_obstruction (a : ℤ) (ha0 : 0 ≤ a) (ha3 : a ≤ 3) :
    ¬ (5 : ℤ) ∣ 239 * (2 * a - 3) := by
  interval_cases a <;> norm_num

theorem class_exponent_sum_three (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsum : a + b = 3) : ¬ (5 : ℤ) ∣ 239 * (a - b) := by
  have h := class_exponent_obstruction a ha (by omega)
  have heq : a - b = 2 * a - 3 := by omega
  simpa only [heq] using h

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismArithmeticRational.lean =====
section
/-! The rational-coordinate version of the quadratic norm obstruction. -/

namespace HadamardAutomorphism

theorem rational_den_one_of_prime_square (B : ℚ) (n : ℤ)
    (h : 479 * B ^ 2 = (n : ℚ)) : B.den = 1 := by
  have hB : B ^ 2 = Rat.divInt n 479 := by
    rw [Rat.divInt_eq_div]
    apply (eq_div_iff (by norm_num : (479 : ℚ) ≠ 0)).mpr
    linarith
  have hdZ : (((B ^ 2).den : ℕ) : ℤ) ∣ 479 := by
    rw [hB]
    exact Rat.den_dvd n 479
  have hdN : B.den ^ 2 ∣ 479 := by
    exact_mod_cast (show ((B.den ^ 2 : ℕ) : ℤ) ∣ 479 by simpa using hdZ)
  have hunit : IsUnit B.den := prime_479.squarefree B.den (by simpa [pow_two] using hdN)
  exact Nat.isUnit_iff.mp hunit

theorem no_norm_cube_rational (A : ℤ) (B : ℚ) :
    (A : ℚ) ^ 2 + 479 * B ^ 2 ≠ 4 * 599 ^ 3 := by
  intro h
  have hden : B.den = 1 := rational_den_one_of_prime_square B (4 * 599 ^ 3 - A ^ 2) (by
    push_cast
    linarith)
  have hB : (B.num : ℚ) = B := Rat.coe_int_num_of_den_eq_one hden
  have hZ : A ^ 2 + 479 * B.num ^ 2 = 4 * 599 ^ 3 := by
    exact_mod_cast (show (A : ℚ) ^ 2 + 479 * (B.num : ℚ) ^ 2 = 4 * 599 ^ 3 by
      rw [hB]
      exact h)
  exact no_norm_cube A B.num hZ

theorem no_norm_prime_rational (A : ℤ) (B : ℚ) :
    (A : ℚ) ^ 2 + 479 * B ^ 2 ≠ 4 * 599 := by
  intro h
  have hden : B.den = 1 := rational_den_one_of_prime_square B (4 * 599 - A ^ 2) (by
    push_cast
    linarith)
  have hB : (B.num : ℚ) = B := Rat.coe_int_num_of_den_eq_one hden
  have hZ : A ^ 2 + 479 * B.num ^ 2 = 4 * 599 := by
    exact_mod_cast (show (A : ℚ) ^ 2 + 479 * (B.num : ℚ) ^ 2 = 4 * 599 by
      rw [hB]
      exact h)
  exact no_norm_prime A B.num hZ

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismDescent.lean =====
section
/-! The norm obstruction in the actual 479th cyclotomic field. No quadratic
descent, norm obstruction, or class group assertion is an input hypothesis. -/

noncomputable section

namespace HadamardAutomorphism

open NumberField IsCyclotomicExtension

variable (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {479} ℚ K]

theorem norm_cube_descends_to_fixed_integer (u : 𝓞 K)
    (hnorm : (u : K) * conjugation479 K u = (599 : K) ^ 3) :
    ∃ v : 𝓞 K, frobenius479 K (v : K) = v ∧
      (v : K) * conjugation479 K v = (599 : K) ^ 3 := by
  have huK : (u : K) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hnorm
    norm_num at hnorm
  have hu : u ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mp huK
  obtain ⟨ε, hε, hroot⟩ := frobenius_ratio_root K u hu hnorm
  have hroot' := frobenius_ratio_pow479 K (u : K) ε huK hε hroot
  obtain ⟨k, hk⟩ := root_twist_frobenius_fixed K (u : K) ε hε hroot'
  have hzint : IsIntegral ℤ (zeta 479 ℚ K) :=
    (zeta_spec 479 ℚ K).isIntegral (by decide)
  have hvint : IsIntegral ℤ ((zeta 479 ℚ K) ^ k * (u : K)) :=
    (hzint.pow k).mul u.isIntegral_coe
  let v : 𝓞 K := ⟨(zeta 479 ℚ K) ^ k * (u : K), hvint⟩
  have hv : (v : K) = (zeta 479 ℚ K) ^ k * (u : K) :=
    RingOfIntegers.coe_mk hvint
  refine ⟨v, ?_, ?_⟩
  · simpa only [hv] using hk
  simp only [hv, map_mul, map_pow, conjugation479_zeta]
  have hz : zeta 479 ℚ K ≠ 0 := (zeta_spec 479 ℚ K).ne_zero (by decide)
  calc
    (zeta 479 ℚ K) ^ k * (u : K) *
        ((zeta 479 ℚ K)⁻¹ ^ k * conjugation479 K (u : K)) =
        ((zeta 479 ℚ K) * (zeta 479 ℚ K)⁻¹) ^ k *
          ((u : K) * conjugation479 K (u : K)) := by rw [mul_pow]; ring
    _ = (599 : K) ^ 3 := by rw [mul_inv_cancel₀ hz, one_pow, one_mul, hnorm]

theorem fixed_integer_norm_cube_impossible (v : 𝓞 K)
    (hfixed : frobenius479 K (v : K) = v) :
    (v : K) * conjugation479 K v ≠ (599 : K) ^ 3 := by
  intro hnorm
  obtain ⟨a, b, hab⟩ := quadraticFixedField479_coordinates K (v : K)
    ((mem_quadraticFixedField479 K _).mpr hfixed)
  obtain ⟨A, hA⟩ := integer_trace_coordinate K v a b hab
  have he := (norm_of_quadratic_coordinates K (v : K) a b hab).symm.trans hnorm
  have hr : a ^ 2 + 479 * b ^ 2 = (599 : ℚ) ^ 3 := by
    exact Rat.cast_injective (by simpa only [Rat.cast_pow, Rat.cast_ofNat] using he)
  apply no_norm_cube_rational A (2 * b)
  rw [hA]
  nlinarith

/-- No algebraic integer in the 479th cyclotomic field has conjugate norm 599³. -/
theorem cyclotomic_norm_cube_impossible (u : 𝓞 K) :
    (u : K) * conjugation479 K u ≠ (599 : K) ^ 3 := by
  intro hnorm
  obtain ⟨v, hv, hn⟩ := norm_cube_descends_to_fixed_integer K u hnorm
  exact fixed_integer_norm_cube_impossible K v hv hn

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismMatrixObstruction.lean =====
section
/-! Assembly of the Fourier determinant obstruction over the actual ring of
integers of the 479th cyclotomic field. All binary supports are extracted from
the given sign matrix. -/

noncomputable section

namespace HadamardAutomorphism

open NumberField IsCyclotomicExtension
open scoped BigOperators Matrix Pointwise

variable (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {479} ℚ K]

local instance obstructionPrime599Fact : Fact (Nat.Prime 599) := ⟨prime_599⟩
local instance obstructionIntegerStarRing479 : StarRing (𝓞 K) := integerCyclotomicStarRing479 K

theorem norm_divisible_of_mem_prime599 (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(599 : ℤ)})] (u : 𝓞 K) (hu : u ∈ P) :
    (599 : 𝓞 K) ∣ u * (conjugation479 K • u) := by
  apply Ideal.mem_span_singleton.mp
  rw [← prime599_ideal_intersection K P]
  exact ⟨P.mul_mem_right _ hu,
    (conjugation479 K • P).mul_mem_left _
      (Ideal.smul_mem_pointwise_smul (conjugation479 K) u P hu)⟩

theorem support_sum_not_mem_prime599 (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(599 : ℤ)})] (D : Finset (ZMod 479))
    (hne : D.Nonempty) (hproper : D ≠ Finset.univ) :
    (∑ a ∈ D, integerCyclotomicChar479 K a) ∉ P := by
  intro hu
  have hd := norm_divisible_of_mem_prime599 K P _ hu
  rcases support_norm_divisible_forces_constant K D hd with he | hf
  · exact hne.ne_empty he
  · exact hproper hf

theorem indicator_nonzero_mod_prime599
    (H : Matrix (OrbitIndex (Fin 5) (ZMod 479))
      (OrbitIndex (Fin 5) (ZMod 479)) (𝓞 K))
    (hX : (indicatorFourierBlock H (integerCyclotomicChar479 K))ᴴ *
      indicatorFourierBlock H (integerCyclotomicChar479 K) =
      (599 : 𝓞 K) • (1 : Matrix (Fin 5) (Fin 5) (𝓞 K)))
    (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(599 : ℤ)})] :
    (indicatorFourierBlock H (integerCyclotomicChar479 K)).map
      (Ideal.Quotient.mk P) ≠ 0 := by
  obtain ⟨i, j, hne, hproper⟩ := indicator_exists_nonconstant H
    (integerCyclotomicChar479 K) (integerCyclotomicChar479_nontrivial K) hX
  intro hz
  have he := congrArg (fun M : Matrix (Fin 5) (Fin 5) ((𝓞 K) ⧸ P) => M i j) hz
  have hm : indicatorFourierBlock H (integerCyclotomicChar479 K) i j ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact he
  exact support_sum_not_mem_prime599 K P (negativeBlock H i j) hne hproper hm

omit [NumberField K] [IsCyclotomicExtension {479} ℚ K] in
theorem prime599_mem_of_liesOver (P : Ideal (𝓞 K))
    [P.LiesOver (Ideal.span {(599 : ℤ)})] : (599 : 𝓞 K) ∈ P := by
  simpa only [map_ofNat] using
    (P.mem_of_liesOver (Ideal.span {(599 : ℤ)}) (599 : ℤ)).mp
      (Ideal.mem_span_singleton_self (599 : ℤ))

/-- The literal five-by-five indicator Fourier matrix gives an impossible
algebraic integer of norm 599 cubed. -/
theorem cyclic_integer_hadamard_impossible
    (H : Matrix (OrbitIndex (Fin 5) (ZMod 479))
      (OrbitIndex (Fin 5) (ZMod 479)) (𝓞 K))
    (hH : Hᴴ * H = (2396 : 𝓞 K) • (1 : Matrix
      (OrbitIndex (Fin 5) (ZMod 479)) (OrbitIndex (Fin 5) (ZMod 479)) (𝓞 K)))
    (hsign : ∀ i j a, H (some (i, 0)) (some (j, a)) = 1 ∨
      H (some (i, 0)) (some (j, a)) = -1)
    (hfixed : ∀ j b, H none (some (j, b)) = H none (some (j, 0)))
    (hblock : ∀ i j a b,
      H (some (i, a)) (some (j, b)) = H (some (i, 0)) (some (j, b - a))) : False := by
  let χ := integerCyclotomicChar479 K
  let X := indicatorFourierBlock H χ
  have hX : Xᴴ * X = (599 : 𝓞 K) • (1 : Matrix (Fin 5) (Fin 5) (𝓞 K)) :=
    indicator_gram_599 H χ (integerCyclotomicChar479_nontrivial K)
      (integerCyclotomicChar479_star_norm K) hH hsign hfixed hblock
  let : (Ideal.span {(599 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 599
  obtain ⟨P, hP, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 K) (Ideal.span {(599 : ℤ)})
  let := hP
  let := hover
  let Q : Ideal (𝓞 K) := conjugation479 K • P
  let : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q
    (Ideal.span {(599 : ℤ)})
  have hdiv : (599 : 𝓞 K) ∣ X.det := determinant_divisible_of_gram_two_primes X P Q
    (prime599_mem_of_liesOver K P) (prime599_mem_of_liesOver K Q)
    (prime599_ideal_intersection K P) hX
    (indicator_nonzero_mod_prime599 K H hX P)
    (indicator_nonzero_mod_prime599 K H hX Q)
  obtain ⟨u, _, hu⟩ := determinant_quotient_norm_cube X (by decide) hX hdiv
  apply cyclotomic_norm_cube_impossible K u
  have h := congrArg (algebraMap (𝓞 K) K) hu
  rw [map_mul, map_pow, map_ofNat] at h
  change (u : K) * conjugation479 K (u : K) = (599 : K) ^ 3 at h
  exact h

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismMain.lean =====
section
/-!
# Order-479 automorphisms of actual Hadamard matrices

The theorem starts with a real sign matrix and its full Hadamard equations.
It removes the signs of an odd-order signed symmetry, proves the forced cycle
counts, labels the actual cycles, and maps the actual matrix to the ring of
integers of the 479th cyclotomic field. The Fourier determinant obstruction
then rules out the signed symmetry.
-/

namespace HadamardAutomorphism

open NumberField
open scoped BigOperators Matrix

set_option backward.isDefEq.respectTransparency false in
/-- A real Hadamard matrix with the forced five cyclic blocks is impossible. -/
theorem real_cyclic_hadamard_impossible
    (H : Matrix StandardIndex StandardIndex ℝ)
    (hsign : ∀ i j, H i j ^ 2 = 1)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then (2396 : ℝ) else 0)
    (hfixed : ∀ j b, H none (some (j, b)) = H none (some (j, 0)))
    (hblock : ∀ i j a b,
      H (some (i, a)) (some (j, b)) = H (some (i, 0)) (some (j, b - a))) : False := by
  let : NeZero (479 : ℚ) := ⟨by norm_num⟩
  let : IsCyclotomicExtension {479} ℚ (CyclotomicField 479 ℚ) :=
    CyclotomicField.isCyclotomicExtension 479 ℚ
  let : StarRing (𝓞 (CyclotomicField 479 ℚ)) :=
    integerCyclotomicStarRing479 (CyclotomicField 479 ℚ)
  let A := signMatrixOver (𝓞 (CyclotomicField 479 ℚ)) H
  apply cyclic_integer_hadamard_impossible (CyclotomicField 479 ℚ) A
  · exact signMatrixOver_conjTranspose_mul (𝓞 (CyclotomicField 479 ℚ))
      H 2396 (by decide) hsign horth
  · intro i j a
    exact signMatrixOver_values (𝓞 (CyclotomicField 479 ℚ)) H (some (i, 0)) (some (j, a))
  · intro j b
    exact congrArg (fun x => (integerSign x : 𝓞 (CyclotomicField 479 ℚ))) (hfixed j b)
  · intro i j a b
    exact congrArg (fun x => (integerSign x : 𝓞 (CyclotomicField 479 ℚ))) (hblock i j a b)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nontrivial ordinary permutation symmetries of exponent 479 do not exist. -/
theorem ordinary_order479_hadamard_impossible
    (H : Matrix ι ι ℝ) (σ τ : Equiv.Perm ι)
    (hcard : Fintype.card ι = 2396)
    (hsign : ∀ i j, H i j ^ 2 = 1)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then (2396 : ℝ) else 0)
    (hinv : ∀ i j, H (σ i) (τ j) = H i j)
    (hσ : σ ^ 479 = 1) (hτ : τ ^ 479 = 1) (hnt : τ ≠ 1) : False := by
  obtain ⟨hfσ, hfτ⟩ :=
    order2396_fixed_points_and_cycles H σ τ hcard horth hsign hinv hσ hτ hnt
  obtain ⟨e, f, hsign', horth', hfixed, hblock⟩ :=
    exists_cyclic_reindex H σ τ hcard hσ hτ hfσ.1 hfτ.1 2396 hsign horth hinv
  exact real_cyclic_hadamard_impossible (orbitReindex H e f) hsign' horth' hfixed hblock

/-- A nontrivial pair of signed permutations preserving a real Hadamard matrix
of order 2396 cannot have exponent 479. -/
theorem signed_order479_hadamard_impossible
    (H : Matrix ι ι ℝ) (σ τ : Equiv.Perm ι) (s t : ι → ℤˣ)
    (hcard : Fintype.card ι = 2396)
    (hsign : ∀ i j, H i j ^ 2 = 1)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then (2396 : ℝ) else 0)
    (hinv : ∀ i j, H (σ i) (τ j) = realSign (s i) * realSign (t j) * H i j)
    (hσ : signedLift σ s ^ 479 = 1) (hτ : signedLift τ t ^ 479 = 1)
    (hnt : signedLift σ s ≠ 1 ∨ signedLift τ t ≠ 1) : False := by
  have hodd : Odd (479 : ℕ) := by decide
  obtain ⟨d, e, hsign', horth', hinv'⟩ :=
    normalize_signed_hadamard H σ τ s t hodd hσ hτ 2396 hsign horth hinv
  have hστ : σ ^ 479 = 1 := (signedLift_pow_eq_one_imp σ s 479 hσ).1
  have hττ : τ ^ 479 = 1 := (signedLift_pow_eq_one_imp τ t 479 hτ).1
  have hτnt : τ ≠ 1 := by
    rcases hnt with hnt | hnt
    · have hσnt : σ ≠ 1 := signedLift_ne_one_imp_ne_one σ s hodd hσ hnt
      have hm : signSwitch H d e * (signSwitch H d e).transpose =
          (2396 : ℝ) • (1 : Matrix ι ι ℝ) := by
        ext i k
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          Matrix.one_apply] using horth' i k
      exact nontrivial_column_of_nontrivial_row (signSwitch H d e) σ τ
        (by norm_num : (2396 : ℝ) ≠ 0) hm hinv' hσnt
    · exact signedLift_ne_one_imp_ne_one τ t hodd hτ hnt
  exact ordinary_order479_hadamard_impossible (signSwitch H d e) σ τ hcard
    hsign' horth' hinv' hστ hττ hτnt

/-- No signed row/column permutation pair of order 479 preserves a real
Hadamard matrix of order 2396. The order is taken in the actual product of
permutation groups acting on signed row and column indices. -/
theorem hadamard_signed_pair_order_ne_479
    (H : Matrix ι ι ℝ) (σ τ : Equiv.Perm ι) (s t : ι → ℤˣ)
    (hcard : Fintype.card ι = 2396)
    (hsign : ∀ i j, H i j ^ 2 = 1)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then (2396 : ℝ) else 0)
    (hinv : ∀ i j, H (σ i) (τ j) = realSign (s i) * realSign (t j) * H i j) :
    orderOf (signedLift σ s, signedLift τ t) ≠ 479 := by
  intro horder
  have hp : (signedLift σ s, signedLift τ t) ^ 479 = 1 := by
    simpa only [horder] using pow_orderOf_eq_one (signedLift σ s, signedLift τ t)
  have hσ : signedLift σ s ^ 479 = 1 := by
    have h := congrArg
      (MonoidHom.fst (Equiv.Perm (ι × ℤˣ)) (Equiv.Perm (ι × ℤˣ))) hp
    rw [map_pow, map_one] at h
    exact h
  have hτ : signedLift τ t ^ 479 = 1 := by
    have h := congrArg
      (MonoidHom.snd (Equiv.Perm (ι × ℤˣ)) (Equiv.Perm (ι × ℤˣ))) hp
    rw [map_pow, map_one] at h
    exact h
  have hnt : signedLift σ s ≠ 1 ∨ signedLift τ t ≠ 1 := by
    by_cases h : signedLift σ s = 1
    · right
      intro h'
      have hone : (signedLift σ s, signedLift τ t) = 1 := Prod.ext h h'
      rw [hone, orderOf_one] at horder
      norm_num at horder
    · exact Or.inl h
  exact signed_order479_hadamard_impossible H σ τ s t hcard hsign horth hinv hσ hτ hnt

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismGroupBasic.lean =====
section
/-!
# The signed Hadamard automorphism group

The carrier consists of all actual signed row/column permutation pairs
preserving the given matrix. Closure is proved from the entrywise invariance
equation, independently of the order-479 obstruction.
-/

namespace HadamardAutomorphism

open scoped BigOperators

variable {ι : Type*}

theorem signedLift_one : signedLift (1 : Equiv.Perm ι) (fun _ => 1) = 1 := by
  apply Equiv.ext
  rintro ⟨i, u⟩
  simp only [signedLift_apply, Equiv.Perm.one_apply, one_mul]

theorem signedLift_mul (σ ρ : Equiv.Perm ι) (s u : ι → ℤˣ) :
    signedLift σ s * signedLift ρ u =
      signedLift (σ * ρ) (fun i => s (ρ i) * u i) := by
  apply Equiv.ext
  rintro ⟨i, v⟩
  simp only [Equiv.Perm.mul_apply, signedLift_apply, mul_assoc]

theorem signedLift_inv (σ : Equiv.Perm ι) (s : ι → ℤˣ) :
    (signedLift σ s)⁻¹ = signedLift σ⁻¹ (fun i => (s (σ⁻¹ i))⁻¹) := by
  ext ⟨i, u⟩ <;> rfl

theorem realSign_inv (u : ℤˣ) : realSign u⁻¹ = realSign u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [realSign]

theorem signed_invariance_inv (H : Matrix ι ι ℝ) (σ τ : Equiv.Perm ι)
    (s t : ι → ℤˣ)
    (hinv : ∀ i j, H (σ i) (τ j) = realSign (s i) * realSign (t j) * H i j) :
    ∀ i j, H (σ⁻¹ i) (τ⁻¹ j) =
      realSign ((s (σ⁻¹ i))⁻¹) * realSign ((t (τ⁻¹ j))⁻¹) * H i j := by
  intro i j
  have h : H i j = realSign (s (σ⁻¹ i)) * realSign (t (τ⁻¹ j)) *
      H (σ⁻¹ i) (τ⁻¹ j) := by
    simpa only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] using hinv (σ⁻¹ i) (τ⁻¹ j)
  rw [realSign_inv, realSign_inv]
  calc
    H (σ⁻¹ i) (τ⁻¹ j) = realSign (s (σ⁻¹ i)) ^ 2 *
        realSign (t (τ⁻¹ j)) ^ 2 * H (σ⁻¹ i) (τ⁻¹ j) := by
      rw [realSign_sq, realSign_sq, one_mul, one_mul]
    _ = realSign (s (σ⁻¹ i)) * realSign (t (τ⁻¹ j)) *
        (realSign (s (σ⁻¹ i)) * realSign (t (τ⁻¹ j)) * H (σ⁻¹ i) (τ⁻¹ j)) := by ring
    _ = realSign (s (σ⁻¹ i)) * realSign (t (τ⁻¹ j)) * H i j :=
      congrArg (fun x : ℝ => realSign (s (σ⁻¹ i)) * realSign (t (τ⁻¹ j)) * x) h.symm

/-- All signed row/column permutation pairs preserving `H`, as an actual subgroup. -/
def signedHadamardAut (H : Matrix ι ι ℝ) :
    Subgroup (Equiv.Perm (ι × ℤˣ) × Equiv.Perm (ι × ℤˣ)) where
  carrier P := ∃ σ τ : Equiv.Perm ι, ∃ s t : ι → ℤˣ,
    P = (signedLift σ s, signedLift τ t) ∧
      ∀ i j, H (σ i) (τ j) = realSign (s i) * realSign (t j) * H i j
  one_mem' := by
    refine ⟨1, 1, (fun _ => 1), (fun _ => 1), ?_, ?_⟩
    · change ((1 : Equiv.Perm (ι × ℤˣ)), (1 : Equiv.Perm (ι × ℤˣ))) = _
      exact Prod.ext signedLift_one.symm signedLift_one.symm
    · intro i j
      simp
  mul_mem' := by
    rintro P Q ⟨σ, τ, s, t, rfl, hP⟩ ⟨ρ, υ, u, v, rfl, hQ⟩
    refine ⟨σ * ρ, τ * υ, (fun i => s (ρ i) * u i),
      (fun j => t (υ j) * v j), ?_, ?_⟩
    · exact Prod.ext (signedLift_mul σ ρ s u) (signedLift_mul τ υ t v)
    · intro i j
      simp only [Equiv.Perm.mul_apply, realSign_mul]
      rw [hP, hQ]
      ring
  inv_mem' := by
    rintro P ⟨σ, τ, s, t, rfl, hinv⟩
    refine ⟨σ⁻¹, τ⁻¹, (fun i => (s (σ⁻¹ i))⁻¹),
      (fun j => (t (τ⁻¹ j))⁻¹), ?_, signed_invariance_inv H σ τ s t hinv⟩
    exact Prod.ext (signedLift_inv σ s) (signedLift_inv τ t)

/-- Every signed symmetry occurs in the automorphism group. -/
theorem signedHadamardAut_mem (H : Matrix ι ι ℝ) (σ τ : Equiv.Perm ι)
    (s t : ι → ℤˣ)
    (hinv : ∀ i j, H (σ i) (τ j) = realSign (s i) * realSign (t j) * H i j) :
    (signedLift σ s, signedLift τ t) ∈ signedHadamardAut H :=
  ⟨σ, τ, s, t, rfl, hinv⟩

end HadamardAutomorphism
end

-- ===== from lean/Conjectures/HadamardAutomorphismGroup.lean =====
section
/-! Cauchy's theorem converts the order-479 obstruction into a statement about
the cardinality of the full signed Hadamard automorphism group. -/

namespace HadamardAutomorphism

open scoped BigOperators

variable {ι : Type*}

/-- The order of the full signed automorphism group of a Hadamard matrix of
order 2396 is not divisible by 479. -/
theorem hadamard_automorphism_card_not_dvd_479 [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hcard : Fintype.card ι = 2396)
    (hsign : ∀ i j, H i j ^ 2 = 1)
    (horth : ∀ i k, ∑ j, H i j * H k j = if i = k then (2396 : ℝ) else 0) :
    ¬ 479 ∣ Nat.card (signedHadamardAut H) := by
  let : Fact (Nat.Prime 479) := ⟨by norm_num⟩
  intro hdiv
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := signedHadamardAut H) 479 hdiv
  obtain ⟨σ, τ, s, t, heq, hinv⟩ := g.property
  have horder : orderOf g.val = 479 :=
    (orderOf_injective (signedHadamardAut H).subtype Subtype.coe_injective g).trans hg
  rw [heq] at horder
  exact hadamard_signed_pair_order_ne_479 H σ τ s t hcard hsign horth hinv horder

/-- The same cardinality obstruction using mathlib's standard Hadamard predicate. -/
theorem isHadamard_automorphism_card_not_dvd_479 [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsHadamard) (hcard : Fintype.card ι = 2396) :
    ¬ 479 ∣ Nat.card (signedHadamardAut H) := by
  apply hadamard_automorphism_card_not_dvd_479 H hcard
  · intro i j
    simpa only [star_trivial, pow_two] using Unitary.mul_star_self_of_mem (hH.apply_mem i j)
  · intro i k
    have h := congrArg (fun M : Matrix ι ι ℝ => M i k) hH.mul_conjTranspose
    simpa [hcard, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply] using h

/-- Every quotient retains the obstruction, including quotienting by the
common sign. The cardinality statement also holds for cosets of a subgroup
that is not normal. -/
theorem isHadamard_automorphism_quotient_card_not_dvd_479 [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsHadamard) (hcard : Fintype.card ι = 2396)
    (N : Subgroup (signedHadamardAut H)) :
    ¬ 479 ∣ Nat.card ((signedHadamardAut H) ⧸ N) := by
  intro hdiv
  exact isHadamard_automorphism_card_not_dvd_479 H hH hcard
    (hdiv.trans N.card_quotient_dvd_card)

end HadamardAutomorphism
end

namespace HadamardBridge
open HadamardAutomorphism Prove2MeHadamard2396Automorphism

def toUnit (b : Bool) : ℤˣ := if b then 1 else -1

lemma realSign_toUnit (b : Bool) : realSign (toUnit b) = ((sign b : ℤ) : ℝ) := by
  cases b <;> simp [realSign, toUnit, sign]

lemma toUnit_injective : Function.Injective toUnit := by
  intro a b h
  cases a <;> cases b <;> simp_all [toUnit]

lemma toUnit_decide (u : ℤˣ) : toUnit (decide (u = 1)) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [toUnit]

lemma sign_mul_self (b : Bool) : ((sign b : ℤ) : ℝ) * ((sign b : ℤ) : ℝ) = 1 := by
  cases b <;> norm_num [sign]

/-- The real sign matrix of a Boolean matrix. -/
def realMatrix (H : Fin 2396 → Fin 2396 → Bool) : Matrix (Fin 2396) (Fin 2396) ℝ :=
  fun i j => ((sign (H i j) : ℤ) : ℝ)

lemma preserves_iff (H : Fin 2396 → Fin 2396 → Bool) (a : SignedAction 2396) :
    Preserves H a ↔ ∀ i j, realMatrix H (a.row i) (a.col j) =
      realSign (toUnit (a.rowSign i)) * realSign (toUnit (a.colSign j)) * realMatrix H i j := by
  unfold Preserves realMatrix
  simp only [realSign_toUnit]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have hr := sign_mul_self (a.rowSign i)
  have hc := sign_mul_self (a.colSign j)
  have key : ∀ x y : ℝ, x * x = 1 → y * y = 1 → ∀ u v : ℝ, (x * y * u = v ↔ u = x * y * v) := by
    intro x y hx hy u v
    constructor
    · intro h; rw [← h]; linear_combination (-(y * y) * u) * hx - u * hy
    · intro h; rw [h]; linear_combination (y * y * v) * hx + v * hy
  rw [← key _ _ hr hc]
  constructor
  · intro h
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h
  · intro h
    exact_mod_cast h

noncomputable def autEquiv (H : Fin 2396 → Fin 2396 → Bool) :
    {a : SignedAction 2396 // Preserves H a} ≃ signedHadamardAut (realMatrix H) := by
  refine Equiv.ofBijective (fun a => ⟨(signedLift a.1.row (fun i => toUnit (a.1.rowSign i)),
      signedLift a.1.col (fun j => toUnit (a.1.colSign j))),
      signedHadamardAut_mem _ _ _ _ _ ((preserves_iff H a.1).1 a.2)⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨r1, c1, rs1, cs1⟩, h1⟩ ⟨⟨r2, c2, rs2, cs2⟩, h2⟩ h
    have h' := congrArg Subtype.val h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨hr, hc⟩ := h'
    have er : ∀ i, r1 i = r2 i ∧ rs1 i = rs2 i := fun i => by
      have := congrArg (fun e : Equiv.Perm (Fin 2396 × ℤˣ) => e (i, 1)) hr
      simp only [signedLift_apply, mul_one, Prod.mk.injEq] at this
      exact ⟨this.1, toUnit_injective this.2⟩
    have ec : ∀ j, c1 j = c2 j ∧ cs1 j = cs2 j := fun j => by
      have := congrArg (fun e : Equiv.Perm (Fin 2396 × ℤˣ) => e (j, 1)) hc
      simp only [signedLift_apply, mul_one, Prod.mk.injEq] at this
      exact ⟨this.1, toUnit_injective this.2⟩
    have e1 : r1 = r2 := Equiv.ext fun i => (er i).1
    have e2 : c1 = c2 := Equiv.ext fun j => (ec j).1
    have e3 : rs1 = rs2 := funext fun i => (er i).2
    have e4 : cs1 = cs2 := funext fun j => (ec j).2
    subst e1 e2 e3 e4
    rfl
  · rintro ⟨P, σ, τ, s, t, rfl, hinv⟩
    let a : SignedAction 2396 := ⟨σ, τ, fun i => decide (s i = 1), fun j => decide (t j = 1)⟩
    have hs : (fun i => toUnit (a.rowSign i)) = s := funext fun i => toUnit_decide (s i)
    have ht : (fun j => toUnit (a.colSign j)) = t := funext fun j => toUnit_decide (t j)
    have hpres : Preserves H a := by
      rw [preserves_iff]
      intro i j
      have := hinv i j
      simp only [a, toUnit_decide]
      exact this
    refine ⟨⟨a, hpres⟩, ?_⟩
    apply Subtype.ext
    simp only
    rw [hs, ht]

lemma hsign (H : Fin 2396 → Fin 2396 → Bool) (i j : Fin 2396) : realMatrix H i j ^ 2 = 1 := by
  rw [pow_two]; exact sign_mul_self _

lemma horth (H : Fin 2396 → Fin 2396 → Bool) (hH : Hadamard H) (i k : Fin 2396) :
    ∑ j, realMatrix H i j * realMatrix H k j = if i = k then (2396 : ℝ) else 0 := by
  by_cases hik : i = k
  · subst hik
    simp only [if_true, realMatrix, sign_mul_self]
    simp
  · rw [if_neg hik]
    have h := hH i k hik
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at h'
    simpa [realMatrix] using h'

end HadamardBridge

open Prove2MeHadamard2396Automorphism

open scoped BigOperators

theorem solution (H : Fin 2396 → Fin 2396 → Bool) (hH : Hadamard H) :
    Nat.Coprime (Set.ncard {a : SignedAction 2396 | Preserves H a}) 479 := by
  have hnd := HadamardAutomorphism.hadamard_automorphism_card_not_dvd_479
    (HadamardBridge.realMatrix H) (by simp) (HadamardBridge.hsign H) (HadamardBridge.horth H hH)
  have hcard : Set.ncard {a : SignedAction 2396 | Preserves H a} =
      Nat.card (HadamardAutomorphism.signedHadamardAut (HadamardBridge.realMatrix H)) := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (HadamardBridge.autEquiv H)
  rw [hcard]
  have hp : Nat.Prime 479 := by norm_num
  exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd))
