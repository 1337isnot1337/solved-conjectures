import Conjectures.CoverProductSupply

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

variable {p : α}

theorem Sparse.separate (s : Sparse M) (hp : p ∉ A) (hx : x ∉ A) (hne : x ≠ p)
    (hxy : x ≠ y) (ht : T ⊆ A) (hc : T.card = 2)
    (he : insert p (insert x T) ∈ M) (hf : insert p (insert y T) ∈ M) : False := by
  have hl : 3 ≤ (insert p (insert x T) ∩ insert p (insert y T)).card := by
    have h₁ : insert p T ⊆ insert p (insert x T) ∩ insert p (insert y T) := by grind
    have h₂ := card_le_card h₁
    rw [card_insert_of_notMem (by grind : p ∉ T),hc] at h₂
    exact h₂
  have h := s he hf hl
  have ha : x ∈ insert p (insert x T) := by simp
  rw [h] at ha
  grind

theorem no_supply (hc : A.card = 4) (hl : 4 ≤ X.card)
    (h : ∀ x ∈ X, 2 ≤ (supply E A p x).card)
    (hs : (X : Set α).PairwiseDisjoint (supply E A p)) : False := by
  have hu : X.biUnion (supply E A p) ⊆ A.powersetCard 2 := by
    intro T hT
    obtain ⟨x,_,ht⟩ := mem_biUnion.mp hT
    exact (mem_filter.mp ht).1
  have hb := card_le_card hu
  rw [card_biUnion hs,card_powersetCard,hc] at hb
  have hn := (sum_le_sum h).trans hb
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at hn
  have : Nat.choose 4 2 = 6 := by decide
  omega

theorem Bad.crowded (g : Bad V E 4 2 2 1) : ¬ Sparse E := by
  intro s
  have hn := g.order
  obtain ⟨A,ha,_⟩ := g.dense V Subset.rfl (by omega)
  have hc := g.sys.uniform ha
  have hu := card_sdiff_add_card_eq_card (g.sys.inside ha)
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < (V \ A).card)
  have hx := card_erase_add_one hp
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
  refine no_supply (E:=E) (p:=p) hc (show 4 ≤ ((V \ A).erase p).card by omega) ?_ ?_
  · intro x h
    obtain ⟨hne,hx⟩ := mem_erase.mp h
    obtain ⟨hv,ho⟩ := mem_sdiff.mp hx
    exact s.two_pairs g.sys g.dense ha h₁ hv h₂ ho hne Subset.rfl
  · intro x h y _ hxy
    refine disjoint_left.mpr ?_
    intro T ht hu
    obtain ⟨hne,hx⟩ := mem_erase.mp h
    exact s.separate h₂ (mem_sdiff.mp hx).2 hne hxy (supply_mem.mp ht).1
      (supply_mem.mp ht).2.1 (supply_mem.mp ht).2.2 (supply_mem.mp hu).2.2

end
end CoverProduct
