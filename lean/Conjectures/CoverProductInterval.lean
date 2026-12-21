import Conjectures.CoverProductMatching

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

theorem fill_with (g : System V E r) (hc : Covers T E q) (ht : T ⊆ V)
    (he : e ∈ E) (hs : (V \ T).card ≤ (e ∩ (V \ T)).card + h) : Covers V E (q+1+h) := by
  apply g.fill (hc.extend he) _ (union_subset (g.inside he) ht)
  have hx := card_sdiff_add_card_eq_card ht
  have hy := card_union_of_disjoint (s:=e ∩ (V \ T)) (t:=T)
    (disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 h2)
  have hl := card_le_card (union_subset_union (inter_subset_left : e ∩ (V \ T) ⊆ e)
    (Subset.refl T))
  omega

/-- The generic bound. It also applies when density is known without a
witness for the exact independence number. -/
theorem interval_upper (g : System V E r) (hd : Dense V E (r+h))
    (hn : V.card = q*r+d+h) (hv : r+h ≤ V.card) (hr : d ≤ r) :
    Covers V E (q+h+1) := by
  obtain ⟨T,ht,hT⟩ := packing g hd (Subset.refl V) (by omega : q*r+h ≤ V.card)
  have hc := card_sdiff_add_card_eq_card ht
  rw [hT.2] at hc
  obtain ⟨e,he,hf⟩ := g.partial_edge hd (sdiff_subset (t:=T))
    (by omega : (V \ T).card = d+h) hr hv
  rw [show q+h+1=q+1+h by omega]
  exact fill_with g hT.1 ht he (by omega)

theorem residue_zero (g : System V E r) (hd : Dense V E (r+h))
    (hn : V.card = q*r+h) : Covers V E (q+h) := by
  obtain ⟨T,ht,hT⟩ := packing g hd (Subset.refl V) hn.ge
  exact g.fill hT.1 (by rw [hT.2,hn]) ht

theorem bounds (g : Parameters V E r k t) (hn : V.card = q*r+d+h)
    (hk : k+r = q*r+d+1) (hq : 1 ≤ q) (hr : d < r) :
    t ≤ q+h+1 ∧ (d=0 → t ≤ q+h) := by
  have hd := g.1.density g.2.1 (by omega : V.card+1=k+(r+h))
  have hl : r ≤ q*r := by simpa using Nat.mul_le_mul_right r hq
  exact ⟨g.2.2.2 _ (interval_upper g.1 hd hn (by omega) hr.le),
    fun hz => g.2.2.2 _ (residue_zero g.1 hd (by omega : V.card = q*r+h))⟩

end
end CoverProduct
