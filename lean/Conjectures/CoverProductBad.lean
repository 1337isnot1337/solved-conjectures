import Conjectures.CoverProductInterval
import Conjectures.CoverProductCoreNumber

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
/-- Failure of the ordinary bound. Only a lower bound on the transversal
number (expressed as density) is needed. -/
structure Bad (V : Finset α) (E : Finset (Finset α)) (r q d h : ℕ) : Prop where
  sys : System V E r
  order : V.card = q*r+d+h
  dense : Dense V E (r+h)
  high : ¬ Covers V E (q+h)
  large : 3 ≤ r
  pos : 1 ≤ q
  small : d < r

def Adj (E : Finset (Finset α)) (x y : α) := ∃ e ∈ E, x ∈ e ∧ y ∈ e

omit [DecidableEq α] in
theorem Adj.symm (h : Adj E x y) : Adj E y x := by
  obtain ⟨e,he,hx,hy⟩ := h
  exact ⟨e,he,hy,hx⟩

theorem Bad.residue (g : Bad V E r q d h) : 1 ≤ d := by
  have hn := g.order
  by_contra! h'
  exact g.high (residue_zero g.sys g.dense (by omega))

theorem Bad.uncovered (g : Bad V E r q d h) (hs : Covers A E i) :
    q+h < i+(V \ A).card := by
  by_contra! hl
  have hc := hits_cost (U:=V \ A) (E:=E) fun _ hx => g.sys.through (mem_sdiff.mp hx).1
  exact g.high ((hs.add hc).weaken (by grind) hl)

theorem Bad.room (g : Bad V E r q d h) (hs : Covers A E i) (ha : A ⊆ V) :
    A.card + q+h < i + V.card := by
  have := g.uncovered hs
  have := card_sdiff_add_card_eq_card ha
  omega

theorem Bad.maximum (g : Bad V E r q d h) (hs : Packed E r q A) (ha : A ⊆ V)
    (he : e ∈ E) : (e \ A).card ≤ d := by
  have hn := g.order
  have hp := hs.2
  have ht := g.room (hs.1.extend he) (union_subset (g.sys.inside he) ha)
  have := card_sdiff_add_card_inter e A
  have := card_union_add_card_inter e A
  omega

theorem Bad.independent (g : Bad V E r q d h) (hs : Covers A E (q+1))
    (ha : A ⊆ V) (hc : A.card = q*r+d) (hx : x ∈ V \ A) (hy : y ∈ V \ A)
    (hne : x ≠ y) : ¬ Adj E x y := by
  rintro ⟨e,he,hx',hy'⟩
  have ht := g.room (hs.extend he) (union_subset (g.sys.inside he) ha)
  have hi : insert x (insert y A) ⊆ e ∪ A := by grind
  have hl := card_le_card hi
  rw [card_insert_of_notMem (by grind),card_insert_of_notMem (mem_sdiff.mp hy).2] at hl
  have := g.order
  omega

theorem Bad.hole (g : Bad V E r q d h) (hc : Covers (V \ X) E (q+1))
    (hs : X ⊆ V) (ht : X.card = h) (hx : x ∈ X) (hy : y ∈ X)
    (hne : x ≠ y) : ¬ Adj E x y := by
  have := card_sdiff_add_card_eq_card hs
  have := g.order
  exact g.independent hc sdiff_subset (by omega) (by grind) (by grind) hne

end
end CoverProduct
