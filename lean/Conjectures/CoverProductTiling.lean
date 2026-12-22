import Conjectures.CoverProductCentre
import Conjectures.CoverProductBall

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
open scoped Classical

def centres (V : Finset α) (E : Finset (Finset α)) (r : ℕ) :=
  (V.powersetCard (r+1)).filter (Clique E r)

omit [DecidableEq α] in
theorem centres_mem : X ∈ centres V E r ↔ Centre V E r X := by
  simp [centres,Centre,and_assoc]

theorem Bad.unique_near (g : Bad V E r 2 1 1) (hf : AllFull V E r 2 1 1 1)
    (hy : Y ∈ V.powersetCard (r+1)) : ∃! X, X ∈ centres V E r ∧ Y ∈ ball V X := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hy
  obtain ⟨D,C,p,hD⟩ := g.parts_near hf hs hc
  have hd := p.centres.1
  refine ⟨D,⟨centres_mem.mpr hd,(ball_mem hd.1).mpr ⟨hs,hc.trans p.first.symm,hD⟩⟩,?_⟩
  rintro X ⟨hx,h⟩
  have hX := centres_mem.mp hx
  have ht := (ball_mem hX.1).mp h
  have h' := ht.2.2
  rw [card_sdiff_comm ht.2.1] at h'
  apply p.distance hf hX
  have hu : X ∩ C ⊆ X \ D :=
    fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp h).1,disjoint_left.mp p.disjoint.symm (mem_inter.mp h).2⟩
  have := card_le_card hu
  have := step_distance X Y D
  omega

theorem Bad.divides (g : Bad V E r 2 1 1) (hf : AllFull V E r 2 1 1 1) :
    (r+1)*(r+1)+1 ∣ (2*(r+1)).choose (r+1) := by
  have hv : V.card = 2*(r+1) := by have := g.order; omega
  have hc : ∀ X ∈ centres V E r, ball V X ⊆ V.powersetCard (r+1) := by
    intro X hx Y hy
    obtain ⟨hs,ht,_⟩ := centres_mem.mp hx
    obtain ⟨hs',ht',_⟩ := (ball_mem hs).mp hy
    exact mem_powersetCard.mpr ⟨hs',ht'.trans ht⟩
  have h : ∀ X ∈ centres V E r, (ball V X).card = (r+1)*(r+1)+1 := by
    intro X hx
    obtain ⟨hs,ht,_⟩ := centres_mem.mp hx
    have hh := card_sdiff_add_card_eq_card hs
    rw [ball_card,ht,show (V \ X).card = r+1 by omega]
  have he := tiled hc h (fun _ => g.unique_near hf)
  rw [card_powersetCard,hv,mul_comm (centres V E r).card] at he
  exact ⟨_,he⟩

end
end CoverProduct
