import Conjectures.CoverProductTest

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

/-- A solution of the covering product question on an arbitrary
ground set. It includes existence at every entry in the list, both
attained bounds, and a characterization of equality in each using
only the system, the parameters n,r, and the list. -/
theorem covering_product (hr : 3 ≤ r) (hv : r ≤ V.card) :
    (∃ E, Parameters V E r 1 (minimum V.card r)) ∧
    (∀ k ∈ keys V.card r, ∃ E, Parameters V E r k (allowance V.card r k)) ∧
    (∃ E k t, Parameters V E r k t ∧ k*t = maximum V.card r) ∧
    ∀ E, System V E r →
      (∃ k t, Parameters V E r k t) ∧
      ∀ k t, Parameters V E r k t →
        minimum V.card r ≤ k*t ∧ k*t ≤ maximum V.card r ∧
        (k*t = minimum V.card r ↔ Common V E ∧ Covers V E (minimum V.card r)) ∧
        (k*t = maximum V.card r ↔ ∃ j, Retained V.card r j ∧ Passes V E r j) := by
  refine ⟨attain_minimum hv hr,fun _ hk => listed hr hv hk,attain_maximum hr hv,
    fun _ g => ⟨g.measured (by omega),fun _ _ h => ?_⟩⟩
  exact ⟨(minimum_product h hr hv).1,(maximum_product h hr hv).1,
    (minimum_product h hr hv).2,extremal_test h hr hv⟩

theorem examples : maximum 15 8 = 21 ∧ maximum 16 9 = 20 ∧
    (∀ k ∈ keys 15 8, (Retained 15 8 k ↔ k = 7)) ∧
    (∀ k ∈ keys 16 9, (Retained 16 9 k ↔ k = 4 ∨ k = 5)) := by
  unfold Retained
  decide +kernel

end
end CoverProduct
