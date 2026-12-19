import Conjectures.CoverProductTriples
import Conjectures.CoverProductWide

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
def Sparse (E : Finset (Finset α)) :=
  ∀ ⦃A B⦄, A ∈ E → B ∈ E → 3 ≤ (A ∩ B).card → A = B

theorem Bad.sparse (g : Bad V E 4 1 2 1) : Sparse E := by
  intro A B ha hb hi
  have hA := g.sys.inside ha
  have hB := g.sys.inside hb
  have hl := card_union_add_card_inter A B
  rw [g.sys.uniform ha,g.sys.uniform hb] at hl
  have hs := card_sdiff_add_card_eq_card (union_subset hA hB)
  have hn := g.order
  have hx : (V \ A) ∩ (V \ B) = V \ (A ∪ B) := by ext;grind
  have he := g.unique_triple (A:=V \ A) (B:=V \ B) (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
    (by rw [hx];omega)
  ext z
  have h : z ∈ V \ A ↔ z ∈ V \ B := by rw [he]
  grind

theorem clique_crowded (hc : Clique E 4 X) (hl : 4 < X.card) : ¬ Sparse E := by
  obtain ⟨T,ht,hT⟩ := exists_subset_card_eq (show 5 ≤ X.card from hl)
  obtain ⟨a,ha,b,hb,hne⟩ := some_two (by omega : 2 ≤ T.card)
  have he := card_erase_add_one ha
  have hf := card_erase_add_one hb
  have hi := card_union_add_card_inter (T.erase a) (T.erase b)
  have hh := card_le_card (union_subset (erase_subset a T) (erase_subset b T))
  intro hs
  have h := hs (hc.edge ((erase_subset a T).trans ht) (by omega))
    (hc.edge ((erase_subset b T).trans ht) (by omega)) (by omega)
  have hx : a ∈ T.erase b := mem_erase.mpr ⟨hne,ha⟩
  rw [← h] at hx
  exact (mem_erase.mp hx).1 rfl

theorem Bad.forced (g : Bad V E 4 2 2 1) : Forced V E 4 2 := by
  intro A ha X hc hl hd
  obtain ⟨R,P,M,i,u⟩ := g.cut (g.sys.one ha) (g.sys.inside ha) (by decide : 1+1=2) le_rfl
  have hi := u.rest.limit
  have hz : i = 0 := by
    by_contra h
    have h1 : i = 1 := by omega
    subst i
    have hh : Clique M 4 X := fun _ h => u.mem.mpr ⟨hc h,hd.mono_left (mem_powersetCard.mp h).1⟩
    exact clique_crowded hh hl u.rest.sparse
  subst i
  exact ⟨R,P,M,u⟩

end
end CoverProduct
