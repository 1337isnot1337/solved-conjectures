/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license.
Adapted for Lean 4.33.1 from Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679,
Mathlib/LinearAlgebra/Matrix/Determinant/TotallyNonneg.lean.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Set.Card
import Mathlib.Order.Hom.Set

/-! The portion of the newer Mathlib API used by the Wang–Yang proof replay. -/

namespace Matrix

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R]
  {M : Matrix ι ι R} {f g : κ → ι}

def IsTotallyNonneg (M : Matrix ι ι R) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃rows cols : Fin n → ι⦄, StrictMono rows → StrictMono cols →
    0 ≤ (M.submatrix rows cols).det

protected theorem IsTotallyNonneg.submatrix (hM : M.IsTotallyNonneg) (hf : StrictMono f)
    (hg : StrictMono g) : (M.submatrix f g).IsTotallyNonneg :=
  fun _ _ _ hrows hcols => by simpa using hM (hf.comp hrows) (hg.comp hcols)

protected theorem IsTotallyNonneg.transpose (hM : M.IsTotallyNonneg) :
    Mᵀ.IsTotallyNonneg := fun _ _ _ hrows hcols => by
  simp [← transpose_submatrix, hM hcols hrows]

private theorem diagonal_isTotallyNonneg [IsOrderedRing R] [DecidableEq ι] {d : ι → R}
    (hd : 0 ≤ d) : (diagonal d).IsTotallyNonneg := by
  intro n rows cols hrows hcols
  by_cases hrange : Set.range rows = Set.range cols
  · have he : OrderEmbedding.ofStrictMono rows hrows = OrderEmbedding.ofStrictMono cols hcols :=
      OrderEmbedding.range_inj.mp hrange
    have hfun : rows = cols := congrArg (fun e : Fin n ↪o ι => (e : Fin n → ι)) he
    rw [hfun, submatrix_diagonal _ _ hcols.injective, det_diagonal]
    exact Finset.prod_nonneg fun _ _ => hd _
  · have hnsub : ¬ Set.range rows ⊆ Set.range cols := by
      intro hsub
      apply hrange
      apply Set.eq_of_subset_of_ncard_le hsub
      rw [Set.ncard_range_of_injective hcols.injective, Set.ncard_range_of_injective hrows.injective]
    obtain ⟨_, ⟨i, _⟩, _⟩ := Set.not_subset.mp hnsub
    have : ∀ j, rows i ≠ cols j := by grind
    simp [det_eq_zero_of_row_eq_zero i, this]

@[simp] protected theorem IsTotallyNonneg.one [IsOrderedRing R] [DecidableEq ι] :
    (1 : Matrix ι ι R).IsTotallyNonneg :=
  diagonal_isTotallyNonneg zero_le_one

end Matrix
