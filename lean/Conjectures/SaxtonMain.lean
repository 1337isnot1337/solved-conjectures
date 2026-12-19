import Conjectures.SaxtonOptimal
import Conjectures.SaxtonQuotient
import Conjectures.SaxtonConstruction
/-! Saxton–Yu and essential covers. The characteristic-zero argument is
algebraic. See `Saxton.Log.logarithmic` for the comparison of forms,
`Saxton.Log.selection` for the coefficient argument, and `Saxton.squarefree`
and `Saxton.quotient` for the two versions of the weighted theorem.
The cube bound `Saxton.essential_lower` is attained by `Saxton.Sharp.upper`.
The rank corollaries are `Saxton.two_blocks`, `Saxton.doubled`, `Saxton.half`
and `Saxton.Sharp.optimal`. -/

namespace Saxton
open Finset
noncomputable section
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field K]

theorem reindex (M : Matrix I I K) (e : I ≃ J) :
    (M.submatrix e.symm e.symm).permanent = M.permanent := by
  rw [Matrix.permanent,Matrix.permanent,← (Equiv.permCongr e).sum_comp]
  refine sum_congr rfl fun σ _ => ?_
  rw [← e.prod_comp]
  simp [Equiv.permCongr_apply]

/-- Saxton's conjecture with the ordinary permanent of a square submatrix.
All rows are kept, and the selected columns are distinct. -/
theorem matrix [CharZero K] (M : Matrix I J K)
    (h : ∀ S : Finset I, S.Nonempty →
      2*S.card ≤ (univ.filter fun j => ∃ i ∈ S, M i j ≠ 0).card + 1) :
    ∃ e : I ↪ J, (M.submatrix id e).permanent ≠ 0 := by
  have hr : regular M univ univ := fun S _ => h S
  obtain ⟨B,_,e,he⟩ := permanent hr
  let u : I ≃ ↥(univ : Finset I) := {
    toFun := fun i => ⟨i,mem_univ i⟩
    invFun := Subtype.val
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let v : I ↪ J := (u.trans e).toEmbedding.trans (Function.Embedding.subtype _)
  have hs : (M.submatrix id v).submatrix u.symm u.symm = square M univ B e := rfl
  exact ⟨v,by rw [← reindex _ u,hs];exact he⟩

end
end Saxton
