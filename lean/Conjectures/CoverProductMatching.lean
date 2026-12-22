import Conjectures.CoverProductDense

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

/-- A set packed by q edges. Its size forces any such cover to be disjoint. -/
def Packed (E : Finset (Finset α)) (r q : ℕ) (U : Finset α) :=
  Covers U E q ∧ U.card = q*r

theorem Packed.add (h : Packed E r q U) (h' : Packed E r t T) (hd : Disjoint U T) :
    Packed E r (q+t) (U ∪ T) :=
  ⟨h.1.add h'.1,by rw [card_union_of_disjoint hd,h.2,h'.2,Nat.add_mul]⟩

theorem System.one (g : System V E r) (he : e ∈ E) : Packed E r 1 e :=
  ⟨⟨{e},singleton_subset_iff.mpr he,by simp,under (mem_singleton_self e)⟩,
    by rw [one_mul,g.uniform he]⟩

theorem pack_zero (E : Finset (Finset α)) (r : ℕ) : Packed E r 0 ∅ :=
  ⟨empty_cover E,by simp⟩

theorem pack (g : System V E r) (hd : Dense V E n) (hu : U ⊆ V)
    (hk : (q-1)*r+n ≤ U.card ∨ q = 0) : ∃ T ⊆ U, Packed E r q T := by
  induction q with
  | zero => exact ⟨∅,empty_subset _,pack_zero _ _⟩
  | succ q ih =>
    have h : q*r + n ≤ U.card := by simpa using hk
    have hl : (q-1)*r ≤ q*r := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    obtain ⟨T,ht,hT⟩ := ih (.inl (by omega))
    have hc := card_sdiff_add_card_eq_card ht
    rw [hT.2] at hc
    obtain ⟨e,he,hs⟩ := hd (U \ T) (sdiff_subset.trans hu) (by omega)
    exact ⟨T ∪ e,union_subset ht (hs.trans sdiff_subset),
      hT.add (g.one he) (disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hs hy)).2 hx)⟩

theorem packing (g : System V E r) (hd : Dense V E (r+h)) (hu : U ⊆ V)
    (hk : q*r+h ≤ U.card) : ∃ T ⊆ U, Packed E r q T := by
  apply pack g hd hu
  cases q with
  | zero => exact Or.inr rfl
  | succ q =>
    rw [Nat.succ_mul] at hk
    left
    simpa only [Nat.add_sub_cancel,Nat.add_assoc] using hk

theorem System.partial_edge (g : System V E r) (hd : Dense V E (r+h))
    (hu : U ⊆ V) (hh : U.card = d+h) (hd' : d ≤ r) (hv : r+h ≤ V.card) :
    ∃ e ∈ E, d ≤ (e ∩ U).card := by
  obtain ⟨T,ht,hT,hc⟩ := exists_subsuperset_card_eq hu (by omega : U.card ≤ r+h) hv
  obtain ⟨e,he,hs⟩ := hd T hT hc.ge
  have hl := (card_le_card (union_subset hs ht))
  have hy := card_union_add_card_inter e U
  rw [g.uniform he] at hy
  exact ⟨e,he,by omega⟩

end
end CoverProduct
