import Conjectures.CoverProductLayer
import Mathlib.Tactic.IntervalCases

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem Bad.local_divides (g : Bad V E r 2 1 1) (hf : AllFull V E r 2 1 1 1) :
    3 ∣ (r+1).choose 2 := by
  obtain ⟨D,C,p⟩ := g.parts hf
  have h := p.first
  have hr := g.large
  obtain ⟨J,hj,hj'⟩ := exists_subset_card_eq (show r-1 ≤ D.card by omega)
  let A := layer V E r C J
  let f := fun X : Finset α => (X ∩ C).powersetCard 2
  have hs : ∀ X ∈ A, f X ⊆ C.powersetCard 2 := by
    intro X _ Y hy
    obtain ⟨hu,ht⟩ := mem_powersetCard.mp hy
    exact mem_powersetCard.mpr ⟨hu.trans inter_subset_right,ht⟩
  have hc : ∀ X ∈ A, (f X).card = 3 := by
    intro X hx
    have he := (mem_filter.mp hx).2.2
    rw [show f X = (X ∩ C).powersetCard 2 from rfl,card_powersetCard,he]
    decide
  have ht : ∀ Y ∈ C.powersetCard 2, ∃! X, X ∈ A ∧ Y ∈ f X := by
    intro Y hy
    obtain ⟨hu,hY⟩ := mem_powersetCard.mp hy
    have hv := union_subset (hj.trans p.centres.1.1) (hu.trans p.centres.2.1)
    have hd := card_union_of_disjoint ((p.disjoint.mono_left hj).mono_right hu)
    have he := fun X => p.layer_iff (X:=X) hf hj (by omega) hu hY
    obtain ⟨X,hX,h'⟩ := g.unique_near hf (mem_powersetCard.mpr ⟨hv,by omega⟩)
    exact ⟨X,(he X).mpr hX,fun Z hz => h' Z ((he Z).mp hz)⟩
  have he := tiled hs hc ht
  rw [card_powersetCard,p.second,mul_comm A.card] at he
  exact ⟨_,he⟩

theorem no_code (hr : 3 ≤ r) (hs : r ≤ 9) (hm : (r+1)*(r+1)+1 ∣ (2*(r+1)).choose (r+1))
    (hl : 3 ∣ (r+1).choose 2) : False := by
  revert hm hl
  interval_cases r <;> decide +kernel

theorem Bad.code (g : Bad V E r 2 1 1) (hf : AllFull V E r 2 1 1 1)
    (hs : r ≤ 9) : False :=
  no_code g.large hs (g.divides hf) (g.local_divides hf)

end
end CoverProduct
