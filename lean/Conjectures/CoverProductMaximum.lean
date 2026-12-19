import Conjectures.CoverProductAttainment

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

theorem comparison (g : Parameters V E r k t) (hr : 3 ≤ r) (hv : r ≤ V.card)
    (ht : maximum V.card r ≤ k*t) : t ≤ allowance V.card r k := by
  obtain ⟨hp,hl⟩ := g.1.bounds g.2.1 hv (by omega)
  by_cases hc : k+r = V.card+1
  · rw [allowance,ite_eq_left hc,(force_complete g (by omega) hv hc).2]
  by_cases hb : k+r = V.card
  · exact compare_boundary g hr hb hp ht
  obtain ⟨hq,hd,he⟩ := split_key hr hp
  exact le_trans (interior g hr (by omega) he hq hd (by omega)) (ordinary_le (by omega))

/-- The exact upper bound and the full numerical equality test, including ties. -/
theorem maximum_product (g : Parameters V E r k t) (hr : 3 ≤ r) (hv : r ≤ V.card) :
    k*t ≤ maximum V.card r ∧
    (k*t = maximum V.card r ↔ Retained V.card r k ∧ t = allowance V.card r k) := by
  have h := g.1.bounds g.2.1 hv (by omega)
  have hk := (key_iff hr).mpr h
  have hl := le_maximum hk
  have hu : k*t ≤ maximum V.card r := by
    by_contra! ht
    exact ht.not_ge ((Nat.mul_le_mul_left _ (comparison g hr hv ht.le)).trans hl)
  refine ⟨hu,fun he => ?_,fun ⟨he,ht⟩ => by rw [ht,he.2]⟩
  have ht := comparison g hr hv he.ge
  have hi := Nat.mul_le_mul_left k ht
  rw [he] at hi
  have hh := hl.antisymm hi
  exact ⟨⟨hk,hh⟩,Nat.eq_of_mul_eq_mul_left h.1 (he.trans hh.symm)⟩

end
end CoverProduct
