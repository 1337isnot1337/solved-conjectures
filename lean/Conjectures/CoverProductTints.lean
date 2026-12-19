import Conjectures.CoverProductPair

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
def Tint (V : Finset α) (E : Finset (Finset α)) (r : ℕ) (a b : α) (X : Finset α) (x : α) :=
  X ⊆ rest V a b ∧ X.card = r-1 ∧ (x = a ∨ x = b) ∧ insert x X ∈ E

theorem Apart.colour (s : Apart V E a b) (g : Bad V E r q d 1) (hx : x = a ∨ x = b) :
    ∃ T, Tint V E r a b T x := by
  have h : x ∈ V := hx.elim (fun e => e.symm ▸ s.left) fun e => e.symm ▸ s.right
  obtain ⟨e,he,hu⟩ := g.sys.through h
  have hs := g.sys.inside he
  have hn := s.at_most he
  refine ⟨e.erase x,?_,by rw [card_erase_of_mem hu,g.sys.uniform he],hx,by rwa [insert_erase hu]⟩
  intro y hy
  rw [rest_mem]
  grind

theorem Apart.tints (s : Apart V E a b) (g : Bad V E r q d 1) :
    Lists (rest V a b) (r-1) (Tint V E r a b) := by
  obtain ⟨A,ha⟩ := s.colour g (Or.inl rfl)
  obtain ⟨B,hb⟩ := s.colour g (Or.inr rfl)
  refine ⟨fun _ _ hx => ⟨hx.1,hx.2.1⟩,?_,A,B,a,b,ha,hb,s.neq⟩
  intro X hx hc
  have hu : ∀ z ∈ X, z ∈ V ∧ z ≠ a ∧ z ≠ b := fun _ hz => rest_mem.mp (hx hz)
  have h1 := s.left
  have h2 := s.right
  have h3 := s.neq
  have hr := g.large
  have ht : (insert a (insert b X)).card = r+1 := by
    rw [card_insert_of_notMem (by grind),card_insert_of_notMem (by grind)]
    omega
  obtain ⟨e,he,hs⟩ := g.dense _ (by grind : insert a (insert b X) ⊆ V) ht.ge
  have hf := g.sys.uniform he
  rcases s.at_most he with h | h
  · have hh := eq_of_subset_of_card_le (show e ⊆ insert b X by grind)
      (by rw [card_insert_of_notMem (by grind)];omega)
    exact ⟨b,hx,hc,Or.inr rfl,hh ▸ he⟩
  have hh := eq_of_subset_of_card_le (show e ⊆ insert a X by grind)
    (by rw [card_insert_of_notMem (by grind)];omega)
  exact ⟨a,hx,hc,Or.inl rfl,hh ▸ he⟩

theorem Apart.colors (s : Apart V E a b) (g : Bad V E r q d 1) (hs : X ⊆ rest V a b)
    (hc : X.card ≤ r-1) : ∃ e ∈ E, X ⊆ e := by
  have hl := s.count
  have hn := g.order
  have hr : r ≤ q*r := by simpa using Nat.mul_le_mul_right r g.pos
  obtain ⟨T,ht,hu,hT⟩ := exists_subsuperset_card_eq hs hc (by omega : r-1 ≤ (rest V a b).card)
  obtain ⟨x,hx⟩ := (s.tints g).total _ hu hT
  exact ⟨_,hx.2.2.2,ht.trans (subset_insert _ _)⟩

end
end CoverProduct
