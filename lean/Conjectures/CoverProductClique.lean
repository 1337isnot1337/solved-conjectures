import Conjectures.CoverProductSwitch

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
def Clique (E : Finset (Finset α)) (r : ℕ) (X : Finset α) := X.powersetCard r ⊆ E

def AllFull (V : Finset α) (E : Finset (Finset α)) (r q d h m : ℕ) :=
  ∀ A ∈ E, ∃ R P M, Cut V E r q d h A 1 R P M m 0

omit [DecidableEq α] in
theorem Clique.mono (hc : Clique E r X) (hu : Y ⊆ X) : Clique E r Y := by
  intro e he
  obtain ⟨hs,ht⟩ := mem_powersetCard.mp he
  exact hc (mem_powersetCard.mpr ⟨hs.trans hu,ht⟩)

omit [DecidableEq α] in
theorem Clique.edge (hc : Clique E r X) (hu : e ⊆ X) (he : e.card = r) : e ∈ E :=
  hc (mem_powersetCard.mpr ⟨hu,he⟩)

omit [DecidableEq α] in
theorem Clique.through (hc : Clique E r X) (hx : x ∈ X) (hr : 0 < r)
    (hs : r ≤ X.card) : ∃ e ∈ E, x ∈ e ∧ e ⊆ X := by
  obtain ⟨e,he,h⟩ := (complete_system hr hs).through hx
  exact ⟨e,hc he,h,(mem_powersetCard.mp he).1⟩

theorem Cut.clique (u : Cut V E r q d h A j R P M m 0) : Clique E r R :=
  u.rest.full.trans u.family

theorem Cut.keep (u : Cut V E r q d h A j R P M m i) (hc : Clique E r X)
    (hs : r ≤ X.card) (hd : Disjoint X A) : X ⊆ R :=
  u.supported hd fun _ hx => hc.through hx (by have := u.orig.large;omega) hs

theorem Cut.outside (u : Cut V E r q d h A 1 R P M m 0) (he : e ∈ E) (hx : x ∈ P)
    (hu : x ∈ e) : ∃ F ∈ E, F ⊆ R ∧ Disjoint e F := by
  have hl := u.limited hx he hu
  have hn := u.rest.order
  have hr : r ≤ m*r := by simpa using Nat.mul_le_mul_right r u.rest.pos
  have ht := card_sdiff_add_card_inter R e
  rw [inter_comm] at ht
  obtain ⟨F,hf,hc⟩ := exists_subset_card_eq (show r ≤ (R \ e).card by omega)
  have hs := hf.trans sdiff_subset
  exact ⟨F,u.clique.edge hs hc,hs,disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp (hf hz)).2 hy⟩

theorem Cut.second (u : Cut V E r q d h A 1 R P M m 0) (hf : AllFull V E r q d h m)
    (ha : A ∈ E) (hx : x ∈ P) :
    ∃ S, Clique E r S ∧ S.card = m*r+d ∧ insert x A ⊆ S := by
  obtain ⟨e,he,hu⟩ := u.orig.sys.through (mem_sdiff.mp (u.part hx)).1
  obtain ⟨F,hF,hs,hd⟩ := u.outside he hx hu
  obtain ⟨S,U,N,v⟩ := hf _ hF
  have hh : Disjoint A F := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (u.core (hs h2))).2 h1
  exact ⟨S,v.clique,by simpa using v.rest.order,insert_subset (v.live he hd hu) (v.live ha hh)⟩

theorem Cut.replace (u : Cut V E r q d h A 1 R P M m 0) (hf : AllFull V E r q d h m)
    (ha : A ∈ E) (hx : x ∈ P) : Clique E r (insert x A) := by
  obtain ⟨_,hc,_,hs⟩ := u.second hf ha hx
  exact hc.mono hs

end
end CoverProduct
