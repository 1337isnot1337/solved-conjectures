import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Finiteness statements and Lie brackets used in the global argument

* `finite_intermediate`: for `N ≤ G` with finite quotient there are only finitely many subgroups
  between `N` and `G`; `finite_overorders`: finitely many subrings between `S` and `O` when
  `O / S` is finite ("there are only finitely many overorders", PROOF.md §1).
* `finite_subgroups_index_le`: `ℤ^r` has only finitely many subgroups of index at most `C`
  (PROOF.md §4).
* `so_bracket`: the bracket of the blocks for `σ, τ` and `τ, υ` in `𝔰𝔬` is the block for
  `σ, υ`, on matrix units (PROOF.md §4).
* `nilpotent_two_by_two`: the check of REVIEW.md, a nonzero upper-right entry gives a matrix
  killed by `X²` but by no nonzero polynomial of degree at most one.
-/

namespace SymmetricPowersFixedDegree

section Finiteness

/-- Subgroups containing a subgroup of finite index form a finite set. -/
theorem finite_intermediate {G : Type*} [AddCommGroup G] (N : AddSubgroup G)
    [Finite (G ⧸ N)] : {H : AddSubgroup G | N ≤ H}.Finite := by
  let φ : AddSubgroup G → Set (G ⧸ N) := fun H ↦ (H.map (QuotientAddGroup.mk' N) : Set _)
  refine Set.Finite.of_finite_image (f := φ) (Set.toFinite _) ?_
  intro H hH H' hH' h
  have e1 := AddSubgroup.comap_map_eq_self (f := QuotientAddGroup.mk' N)
    (H := H) (by rw [QuotientAddGroup.ker_mk']; exact hH)
  have e2 := AddSubgroup.comap_map_eq_self (f := QuotientAddGroup.mk' N)
    (H := H') (by rw [QuotientAddGroup.ker_mk']; exact hH')
  have : H.map (QuotientAddGroup.mk' N) = H'.map (QuotientAddGroup.mk' N) :=
    SetLike.coe_injective h
  rw [← e1, ← e2, this]

/-- **Finitely many overorders.**  If `S` is a subring of `O` with `O / S` finite, only
finitely many subrings of `O` contain `S`. -/
theorem finite_overorders {O : Type*} [CommRing O] (S : Subring O)
    [Finite (O ⧸ S.toAddSubgroup)] : {R : Subring O | S ≤ R}.Finite := by
  refine Set.Finite.of_finite_image (f := fun R : Subring O ↦ R.toAddSubgroup)
    ((finite_intermediate S.toAddSubgroup).subset ?_) ?_
  · rintro _ ⟨R, hR, rfl⟩
    exact fun x hx ↦ hR hx
  · intro R _ R' _ h
    exact Subring.toAddSubgroup_injective h

/-- **Subgroups of bounded index.**  `ℤ^r` has only finitely many subgroups of index at most
`C`. -/
theorem finite_subgroups_index_le (r C : ℕ) :
    {H : AddSubgroup (Fin r → ℤ) | H.index ≠ 0 ∧ H.index ≤ C}.Finite := by
  set k := C.factorial with hkdef
  have hk : 0 < k := Nat.factorial_pos C
  have hmem : ∀ H : AddSubgroup (Fin r → ℤ), H.index ≠ 0 → H.index ≤ C →
      ∀ x, k • x ∈ H := by
    intro H h0 hC x
    obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero h0) hC
    rw [hkdef, hq, mul_nsmul]
    exact AddSubgroup.nsmul_mem _ (H.nsmul_index_mem x) _
  let φ : AddSubgroup (Fin r → ℤ) → Set (Fin r → Fin k) :=
    fun H ↦ {y | (fun i ↦ ((y i : ℕ) : ℤ)) ∈ H}
  refine Set.Finite.of_finite_image (f := φ) (Set.toFinite _) ?_
  rintro H ⟨h0, hC⟩ H' ⟨h0', hC'⟩ h
  -- every `x` is a box vector plus `k • z`
  have key : ∀ x : Fin r → ℤ, ∃ y : Fin r → Fin k, ∃ z : Fin r → ℤ,
      x = (fun i ↦ ((y i : ℕ) : ℤ)) + k • z := by
    intro x
    have hk' : (0 : ℤ) < k := by exact_mod_cast hk
    refine ⟨fun i ↦ ⟨(x i % k).toNat, ?_⟩, fun i ↦ x i / k, ?_⟩
    · have h1 := Int.emod_lt_of_pos (x i) hk'
      have h2 := Int.emod_nonneg (x i) hk'.ne'
      omega
    · funext i
      simp only [Pi.add_apply, nsmul_eq_mul]
      have h2 := Int.emod_nonneg (x i) hk'.ne'
      rw [Int.toNat_of_nonneg h2]
      exact (Int.emod_add_mul_ediv (x i) k).symm
  ext x
  obtain ⟨y, z, rfl⟩ := key x
  rw [AddSubgroup.add_mem_cancel_right _ (hmem H h0 hC z),
    AddSubgroup.add_mem_cancel_right _ (hmem H' h0' hC' z)]
  exact Set.ext_iff.mp h y

end Finiteness

section Lie

open Matrix

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The skew matrix unit `E_{στ} - E_{τσ}` of `𝔰𝔬` for basis indices `σ, τ`. The blocks of
PROOF.md §4 are spanned by such elements. -/
def soBlock (σ τ : n) : Matrix n n R := single σ τ 1 - single τ σ 1

/-- For distinct `σ, τ, υ`, the bracket of the blocks for `σ, τ` and `τ, υ` is the block for
`σ, υ`. -/
theorem so_bracket {σ τ υ : n} (h1 : σ ≠ τ) (h2 : τ ≠ υ) (h3 : σ ≠ υ) :
    soBlock σ τ * soBlock τ υ - soBlock τ υ * soBlock σ τ = (soBlock σ υ : Matrix n n R) := by
  have e1 : single τ σ (1 : R) * single τ υ (1 : R) = 0 :=
    single_mul_single_of_ne _ _ _ _ h1 _
  have e2 : single σ τ (1 : R) * single υ τ (1 : R) = 0 :=
    single_mul_single_of_ne _ _ _ _ h2 _
  have e3 : single τ σ (1 : R) * single υ τ (1 : R) = 0 :=
    single_mul_single_of_ne _ _ _ _ h3 _
  have e4 : single τ υ (1 : R) * single σ τ (1 : R) = 0 :=
    single_mul_single_of_ne _ _ _ _ h3.symm _
  have e5 : single υ τ (1 : R) * single σ τ (1 : R) = 0 :=
    single_mul_single_of_ne _ _ _ _ h1.symm _
  have e6 : single τ υ (1 : R) * single τ σ (1 : R) = 0 :=
    single_mul_single_of_ne _ _ _ _ h2.symm _
  simp only [soBlock, sub_mul, mul_sub, single_mul_single_same, mul_one, e1, e2, e3, e4, e5, e6]
  abel

end Lie

/-- The check of REVIEW.md: for `ε ≠ 0` the matrix with upper-right entry `ε` is killed by `X²`,
and by no nonzero polynomial of degree at most one. -/
theorem nilpotent_two_by_two {K : Type*} [Field K] {ε : K} (hε : ε ≠ 0) :
    !![0, ε; 0, 0] * !![0, ε; 0, 0] = (0 : Matrix (Fin 2) (Fin 2) K) ∧
      ∀ a b : K, a • !![0, ε; 0, 0] + b • (1 : Matrix (Fin 2) (Fin 2) K) = 0 → a = 0 ∧ b = 0 := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply], ?_⟩
  intro a b h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp at h00 h01
  exact ⟨h01.resolve_right hε, h00⟩

end SymmetricPowersFixedDegree
