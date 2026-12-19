import Conjectures.CoverProductCounting
import Mathlib.Data.Finset.Prod

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
def exchange (X : Finset α) (p : α × α) := insert p.2 (X.erase p.1)

theorem exchange_pair (ha : a ∈ X) (hb : b ∈ V \ X) :
    X \ exchange X (a,b) = {a} ∧ exchange X (a,b) \ X = {b} := by
  obtain ⟨_,hb⟩ := mem_sdiff.mp hb
  simp only [exchange]
  constructor <;> ext <;> grind

theorem exchange_inj (V X : Finset α) :
    Set.InjOn (exchange X) (↑(X ×ˢ (V \ X)) : Set (α × α)) := by
  rintro ⟨a,b⟩ h1 ⟨c,y⟩ h2 he
  obtain ⟨ha,hb⟩ := mem_product.mp h1
  obtain ⟨hc,hy⟩ := mem_product.mp h2
  obtain ⟨hA,hB⟩ := exchange_pair ha hb
  obtain ⟨hC,hY⟩ := exchange_pair hc hy
  rw [he,hC] at hA
  rw [he,hY] at hB
  simp_all

def ball (V X : Finset α) := insert X ((X ×ˢ (V \ X)).image (exchange X))

theorem ball_card (V X : Finset α) : (ball V X).card = X.card*(V \ X).card+1 := by
  have hx : X ∉ (X ×ˢ (V \ X)).image (exchange X) := by
    intro h
    obtain ⟨⟨a,b⟩,ht,he⟩ := mem_image.mp h
    have hh : b ∈ X := he ▸ (show b ∈ exchange X (a,b) from mem_insert_self _ _)
    exact (mem_sdiff.mp (mem_product.mp ht).2).2 hh
  rw [ball,card_insert_of_notMem hx,card_image_of_injOn (exchange_inj _ _),card_product]

theorem ball_mem (hs : X ⊆ V) :
    Y ∈ ball V X ↔ Y ⊆ V ∧ Y.card = X.card ∧ (Y \ X).card ≤ 1 := by
  constructor
  · intro h
    rcases mem_insert.mp h with rfl | h
    · exact ⟨hs,rfl,by simp⟩
    obtain ⟨⟨a,b⟩,ht,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    refine ⟨insert_subset (mem_sdiff.mp hb).1 ((erase_subset _ _).trans hs),?_,?_⟩
    · simp only [exchange]
      rw [card_insert_of_notMem (fun h => (mem_sdiff.mp hb).2 (mem_erase.mp h).2),
        card_erase_add_one ha]
    rw [(exchange_pair ha hb).2,card_singleton]
  rintro ⟨ht,hc,hd⟩
  by_cases h : X = Y
  · rw [h];exact mem_insert_self _ _
  obtain ⟨a,ha,_,b,hb,hb',he⟩ := one_off hc.symm (by rwa [card_sdiff_comm hc.symm]) h
  exact mem_insert_of_mem (mem_image.mpr ⟨(a,b),
    mem_product.mpr ⟨ha,mem_sdiff.mpr ⟨ht hb,hb'⟩⟩,he.symm⟩)

end
end CoverProduct
