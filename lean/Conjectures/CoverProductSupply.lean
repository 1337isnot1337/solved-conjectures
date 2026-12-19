import Conjectures.CoverProductSparse

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

def supply (E : Finset (Finset α)) (A : Finset α) (p x : α) :=
  (A.powersetCard 2).filter (fun T => insert p (insert x T) ∈ E)

variable {p : α}

theorem supply_mem : T ∈ supply E A p x ↔
    T ⊆ A ∧ T.card = 2 ∧ insert p (insert x T) ∈ E := by
  simp [supply,and_assoc]

theorem Sparse.obtain_pair (s : Sparse M) (g : System V M 4) (hd : Dense V M 5)
    (ha : A ∈ M) (hp : p ∈ V) (hx : x ∈ V) (hn : p ∉ A) (ho : x ∉ A) (hne : x ≠ p)
    (ha' : a ∈ A) : ∃ T ∈ supply M A p x, a ∉ T := by
  have hu := g.inside ha
  have hf : p ∉ insert x (A.erase a) := by grind
  obtain ⟨e,he,hs⟩ := hd (insert p (insert x (A.erase a))) (by grind)
    (by rw [card_insert_of_notMem hf,card_insert_of_notMem (by grind : x ∉ A.erase a)]
        have := card_erase_add_one ha'
        rw [g.uniform ha] at this
        omega)
  have h₁ : e ≠ A := by
    intro h
    rw [h] at hs
    have := hs ha'
    grind
  have h₂ : (e ∩ A).card < 3 := by
    by_contra! h
    exact h₁ (s he ha h)
  have hc := g.uniform he
  have h₃ := card_sdiff_add_card_inter e A
  have h₄ : e \ A ⊆ {p,x} := by grind
  have h₅ := card_le_card h₄
  have h₆ : ({p,x} : Finset α).card = 2 := by
    rw [card_insert_of_notMem (by simpa using hne.symm),card_singleton]
  have h₇ := eq_of_subset_of_card_le h₄ (by omega)
  refine ⟨e ∩ A,supply_mem.mpr ⟨inter_subset_right,by omega,?_⟩,?_⟩
  · have ht : insert p (insert x (e ∩ A)) = ({p,x} : Finset α) ∪ (e ∩ A) := by ext;grind
    rw [ht,← h₇,show e \ A ∪ (e ∩ A) = e by ext;grind]
    exact he
  · grind

theorem Sparse.two_pairs (s : Sparse M) (g : System V M 4) (hd : Dense V M 5)
    (ha : A ∈ M) (hp : p ∈ V) (hx : x ∈ V) (hn : p ∉ A) (ho : x ∉ A)
    (hne : x ≠ p) (hs : M ⊆ E) : 2 ≤ (supply E A p x).card := by
  have sub : supply M A p x ⊆ supply E A p x := by
    intro e he
    obtain ⟨h₁,h₂,h₃⟩ := supply_mem.mp he
    exact supply_mem.mpr ⟨h₁,h₂,hs h₃⟩
  obtain ⟨a,ha'⟩ := card_pos.mp (by rw [g.uniform ha]; decide : 0 < A.card)
  obtain ⟨T,ht,_⟩ := s.obtain_pair g hd ha hp hx hn ho hne ha'
  obtain ⟨hT,hc,_⟩ := supply_mem.mp ht
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨U,hu,hbu⟩ := s.obtain_pair g hd ha hp hx hn ho hne (hT hb)
  exact two_cards (sub ht) (sub hu) (by rintro rfl;exact hbu hb)

end
end CoverProduct
