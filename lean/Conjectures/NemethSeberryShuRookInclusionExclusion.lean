import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

/-! Determinant inclusion-exclusion for partial permutations. -/

open Finset
open scoped Matrix

namespace NemethSeberryShu

noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The real sign of a permutation. -/
def realPermSign (σ : Equiv.Perm ι) : ℝ := ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

/-- A sum over assignments constant on the cycles of each labeled permutation. -/
def rookContraction (B : Matrix α α ℝ) (σ τ : Equiv.Perm ι) : ℝ :=
  ∑ x : ι → α, ∑ y : ι → α,
    if (∀ t, x (σ t) = x t) ∧ (∀ t, y (τ t) = y t) then ∏ t, B (x t) (y t) else 0

private def equalityMatrix (x : ι → α) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if x i = x j then 1 else 0

omit [Fintype α] in
private theorem equalityMatrix_det (x : ι → α) :
    (equalityMatrix x).det = if Function.Injective x then 1 else 0 := by
  classical
  by_cases hx : Function.Injective x
  · rw [ite_eq_left hx, show equalityMatrix x = 1 from ?_, Matrix.det_one]
    ext i j
    simp [equalityMatrix, hx.eq_iff, Matrix.one_apply]
  · rw [ite_eq_right hx]
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, x i = x j ∧ i ≠ j := by
      simpa [Function.Injective, not_forall] using hx
    apply Matrix.det_zero_of_row_eq hne
    funext k
    simp [equalityMatrix, hij]

omit [Fintype α] in
private theorem equalityMatrix_det_expansion (x : ι → α) :
    (equalityMatrix x).det = ∑ σ : Equiv.Perm ι, if ∀ t, x (σ t) = x t then realPermSign σ else 0 := by
  rw [Matrix.det_apply']
  apply sum_congr rfl
  intro σ _
  rw [show (∏ t, equalityMatrix x (σ t) t) =
      (if ∀ t, x (σ t) = x t then 1 else 0) from ?_]
  · split <;> simp [realPermSign]
  · simp only [equalityMatrix, Matrix.of_apply, Fintype.prod_ite_zero, prod_const_one]

/-- In the labeled rook coefficient, injectivity on the two sides can be
replaced by an alternating sum over the two cycle partitions. -/
theorem injective_rook_sum_eq_contractions (B : Matrix α α ℝ) :
    (∑ x : ι → α, ∑ y : ι → α,
        if Function.Injective x ∧ Function.Injective y then ∏ t, B (x t) (y t) else 0) =
      ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι,
        realPermSign σ * realPermSign τ * rookContraction B σ τ := by
  classical
  have hentry (x y : ι → α) :
      (if Function.Injective x ∧ Function.Injective y then ∏ t, B (x t) (y t) else 0) =
        (equalityMatrix x).det * (equalityMatrix y).det * ∏ t, B (x t) (y t) := by
    rw [equalityMatrix_det, equalityMatrix_det]
    by_cases hx : Function.Injective x <;> by_cases hy : Function.Injective y <;> simp [hx, hy]
  simp_rw [hentry, equalityMatrix_det_expansion, sum_mul_sum, sum_mul, rookContraction, mul_sum]
  let W (x y : ι → α) (σ τ : Equiv.Perm ι) :=
    (if ∀ t, x (σ t) = x t then realPermSign σ else 0) *
      (if ∀ t, y (τ t) = y t then realPermSign τ else 0) * ∏ t, B (x t) (y t)
  calc
    _ = ∑ xy : (ι → α) × (ι → α), ∑ στ : Equiv.Perm ι × Equiv.Perm ι,
          W xy.1 xy.2 στ.1 στ.2 := by simp [W, Fintype.sum_prod_type]
    _ = ∑ στ : Equiv.Perm ι × Equiv.Perm ι, ∑ xy : (ι → α) × (ι → α),
          W xy.1 xy.2 στ.1 στ.2 := sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro σ _
      apply sum_congr rfl
      intro τ _
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      by_cases hx : ∀ t, x (σ t) = x t <;> by_cases hy : ∀ t, y (τ t) = y t <;> simp [W, hx, hy]

/-- A fixed point in the first cycle partition gives zero when all column
sums vanish. Only contractions with blocks of size at least two survive. -/
theorem rookContraction_eq_zero_of_left_fixed (B : Matrix α α ℝ)
    (hB : ∀ j, ∑ i, B i j = 0) (σ τ : Equiv.Perm ι) {t : ι} (ht : σ t = t) :
    rookContraction B σ τ = 0 := by
  classical
  unfold rookContraction
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  let e := Equiv.funSplitAt t α
  let fill (z : α) (f : {i // i ≠ t} → α) (i : ι) : α :=
    if h : i = t then z else f ⟨i, h⟩
  have hfill (z f) : e.symm (z, f) = fill z f := by
    funext i
    simp only [e, fill, Equiv.funSplitAt_symm_apply]
  rw [← e.symm.sum_comp]
  let term (z : α) (f : {i // i ≠ t} → α) :=
    if (∀ i, e.symm (z, f) (σ i) = e.symm (z, f) i) ∧ (∀ i, y (τ i) = y i) then
      ∏ i, B (e.symm (z, f) i) (y i) else 0
  change (∑ v : α × ({i // i ≠ t} → α), term v.1 v.2) = 0
  rw [Fintype.sum_prod_type_right']
  dsimp only [term]
  apply sum_eq_zero
  intro f _
  have hconst (z : α) :
      (∀ i, fill z f (σ i) = fill z f i) ↔
        (∀ (i : ι) (hi : i ≠ t), f ⟨σ i, fun h => hi (σ.injective (h.trans ht.symm))⟩ = f ⟨i, hi⟩) := by
    constructor
    · intro h i hi
      have hσi : σ i ≠ t := fun h => hi (σ.injective (h.trans ht.symm))
      simpa [fill, hi, hσi] using h i
    · intro h i
      by_cases hi : i = t
      · subst i
        rw [ht]
      · have hσi : σ i ≠ t := fun h => hi (σ.injective (h.trans ht.symm))
        simpa [fill, hi, hσi] using h i hi
  have hprod (z : α) : (∏ i, B (fill z f i) (y i)) =
      (∏ i ∈ univ.erase t, B (fill z f i) (y i)) * B z (y t) := by
    calc
      _ = (∏ i ∈ univ.erase t, B (fill z f i) (y i)) * B (fill z f t) (y t) :=
        (prod_erase_mul _ _ (mem_univ t)).symm
      _ = _ := by simp [fill]
  let ref := ∏ i ∈ univ.erase t, B (fill (y t) f i) (y i)
  have hprod' (z : α) : (∏ i, B (fill z f i) (y i)) = ref * B z (y t) := by
    rw [hprod]
    congr 1
    apply prod_congr rfl
    intro i hi
    simp [fill, ne_of_mem_erase hi]
  simp_rw [hfill, hconst, hprod']
  split_ifs with hh
  · rw [← mul_sum, hB, mul_zero]
  · simp

private theorem rookContraction_transpose (B : Matrix α α ℝ) (σ τ : Equiv.Perm ι) :
    rookContraction Bᵀ σ τ = rookContraction B τ σ := by
  classical
  unfold rookContraction
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  by_cases hx : ∀ t, x (σ t) = x t <;> by_cases hy : ∀ t, y (τ t) = y t <;>
    simp [hx, hy, Matrix.transpose_apply]

/-- A fixed point in the second cycle partition gives zero when all row
sums vanish. -/
theorem rookContraction_eq_zero_of_right_fixed (B : Matrix α α ℝ)
    (hB : ∀ i, ∑ j, B i j = 0) (σ τ : Equiv.Perm ι) {t : ι} (ht : τ t = t) :
    rookContraction B σ τ = 0 := by
  rw [← rookContraction_transpose]
  exact rookContraction_eq_zero_of_left_fixed Bᵀ hB τ σ ht

end

end NemethSeberryShu
