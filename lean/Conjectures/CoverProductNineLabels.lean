import Conjectures.CoverProductNineForm
import Conjectures.CoverProductPalette
import Conjectures.CoverProductMissed

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

open Nine

theorem Blocks.label (g : Blocks V M 3 1) (hv : V.card = 9) :
    ∃ f : Point → α, univ.image f = V ∧ ({0,1,2,3} : Block).image f ∈ M ∧
       ({0,4,5,6} : Block).image f ∈ M := by
  obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0 < V.card)
  obtain ⟨A,ha,_⟩ := g.omitOne hw
  have hA := g.size ha
  have hu := g.inside ha
  have h₁ := card_sdiff_add_card_eq_card hu
  obtain ⟨D,hd,hD⟩ := exists_subset_card_eq (show 3 ≤ (V \ A).card by omega)
  obtain ⟨p,_,_,hp,hpD⟩ := g.paint (g.hits ha) hd (Subset.refl _) hD
  have h₂ := card_erase_add_one hp
  have h₃ := card_sdiff_add_card_eq_card hd
  obtain ⟨a,b,c,_,_,_,he⟩ := card_eq_three.mp (show (A.erase p).card = 3 by omega)
  obtain ⟨d,e,f,_,_,_,hf⟩ := card_eq_three.mp hD
  obtain ⟨y,z,_,hg⟩ := card_eq_two.mp (show ((V \ A) \ D).card = 2 by omega)
  let k : Point → α := fun i => match i.val with
    | 0 => p
    | 1 => a
    | 2 => b
    | 3 => c
    | 4 => d
    | 5 => e
    | 6 => f
    | 7 => y
    | _ => z
  refine ⟨k,?_,?_,?_⟩
  · rw [show (univ : Block) = {0,1,2,3,4,5,6,7,8} by decide +kernel]
    simp only [image_insert,image_singleton]
    change ({p,a,b,c,d,e,f,y,z} : Finset α) = V
    ext t
    have h₄ : t ∈ A.erase p ↔ t ∈ ({a,b,c} : Finset α) := by rw [he]
    have h₅ : t ∈ (V \ A) \ D ↔ t ∈ ({y,z} : Finset α) := by rw [hg]
    grind
  · simp only [image_insert,image_singleton]
    change insert p ({a,b,c} : Finset α) ∈ M
    rwa [← he,insert_erase hp]
  · simp only [image_insert,image_singleton]
    change insert p ({d,e,f} : Finset α) ∈ M
    rwa [← hf]

end
end CoverProduct
