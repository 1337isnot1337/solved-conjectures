import Conjectures.CoverProductDeletion

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
structure TwoParts (V : Finset α) (E : Finset (Finset α)) (r d : ℕ)
    (D C : Finset α) : Prop where
  split : V = D ∪ C
  disjoint : Disjoint D C
  first : D.card = r+1
  second : C.card = r+d
  left : Clique E r D
  right : Clique E r C

/-- Every deletion preserving a complete set of size more than r
has complete support. This also covers the possible seven-point residual. -/
def Forced (V : Finset α) (E : Finset (Finset α)) (r d : ℕ) :=
  ∀ A ∈ E, ∀ X, Clique E r X → r < X.card → Disjoint X A →
    ∃ R P M, Cut V E r 2 d 1 A 1 R P M 1 0

theorem Cut.make_parts (u : Cut V E r 2 d 1 A 1 R P M 1 0)
    (hx : x ∈ P) (hc : Clique E r (insert x A)) : TwoParts V E r d (insert x A) R := by
  have hs := u.part hx
  have ht := u.core
  have hh := u.excess
  have hP := eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by rw [card_singleton];omega)
  have ha := u.all
  rw [← hP] at ha
  have hn := u.matching.2
  have hv := u.isolated
  rw [hv] at hx
  refine ⟨by rw [ha];ext;grind,disjoint_left.mpr (by grind),?_,?_,hc,u.clique⟩
  · rw [card_insert_of_notMem (mem_sdiff.mp hs).2,hn,one_mul]
  simpa using u.rest.order

theorem Bad.parts (g : Bad V E r 2 d 1) (hf : AllFull V E r 2 d 1 1) :
    ∃ D C, TwoParts V E r d D C := by
  obtain ⟨A,ha⟩ := g.some_edge
  obtain ⟨R,P,M,u⟩ := hf A ha
  have hh := u.excess
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < P.card)
  exact ⟨_,_,u.make_parts hx (u.replace hf ha hx)⟩

theorem TwoParts.exclude (p : TwoParts V E r d D C) (hf : Forced V E r d)
    (hd : 1 ≤ d) (hz : z ∈ D) (he : e ∈ E) (hs : e ⊆ insert z C) : z ∉ e := by
  have hl := p.first
  have ht := p.second
  have ha := p.left.edge (erase_subset z D) (by rw [card_erase_of_mem hz,hl];omega)
  obtain ⟨R,P,M,u⟩ := hf _ ha C p.right (by omega) (p.disjoint.symm.mono_right (erase_subset _ _))
  have hc := u.keep p.right (by omega) (p.disjoint.symm.mono_right (erase_subset _ _))
  have hR := u.rest.order
  rw [one_mul] at hR
  have heq := eq_of_subset_of_card_le hc (by omega)
  have h : Disjoint e (D.erase z) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact disjoint_left.mp p.disjoint (mem_erase.mp hy).2
      ((mem_insert.mp (hs hx)).resolve_left (mem_erase.mp hy).1)
  intro h'
  have hx := u.live he h h'
  exact disjoint_left.mp p.disjoint hz (heq.symm ▸ hx)

end
end CoverProduct
