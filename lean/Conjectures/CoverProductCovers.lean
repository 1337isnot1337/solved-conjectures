import Conjectures.CoverProductCore

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

omit [DecidableEq α] in
theorem Contains.mono (h : Contains E U) (hs : U ⊆ V) : Contains E V := by
  obtain ⟨e,he,hu⟩ := h
  exact ⟨e,he,hu.trans hs⟩

theorem Covers.weaken (h : Covers U E t) (hs : V ⊆ U) (hl : t ≤ i) : Covers V E i := by
  obtain ⟨M,hm,ht,hc⟩ := h
  exact ⟨M,hm,ht.trans hl,hs.trans hc⟩

theorem Covers.extend (h : Covers U E t) (he : e ∈ E) : Covers (e ∪ U) E (t+1) := by
  obtain ⟨M,hm,ht,hc⟩ := h
  exact ⟨insert e M,insert_subset he hm,(card_insert_le _ _).trans (by omega),
    by rw [union_insert]; exact union_subset_union (Subset.refl _) hc⟩

theorem Covers.add (h : Covers U E t) (h' : Covers V E i) : Covers (U ∪ V) E (t+i) := by
  obtain ⟨M,hm,ht,hc⟩ := h
  obtain ⟨N,hn,hi,hd⟩ := h'
  exact ⟨M ∪ N,union_subset hm hn,(card_union_le _ _).trans (by omega),
    by rw [union_union]; exact union_subset_union hc hd⟩

theorem Covers.enlarge (h : Covers U E t) (hs : E ⊆ M) : Covers U M t := by
  obtain ⟨N,hn,ht,hc⟩ := h
  exact ⟨N,hn.trans hs,ht,hc⟩

theorem empty_cover (E : Finset (Finset α)) : Covers ∅ E 0 :=
  ⟨∅, empty_subset _,by simp,empty_subset _⟩

theorem hits_cost (h : ∀ x ∈ U, ∃ e ∈ E, x ∈ e) : Covers U E U.card := by
  induction U using Finset.induction_on with
  | empty => simpa only [card_empty] using empty_cover E
  | @insert x U hx ih =>
    obtain ⟨e,he,hx'⟩ := h x (mem_insert_self _ _)
    have hc := (ih (fun y hy => h y (mem_insert_of_mem hy))).extend he
    exact hc.weaken (insert_subset (mem_union_left _ hx') (subset_union_right))
      (by rw [card_insert_of_notMem hx])

theorem System.fill (g : System V E r) (h : Covers A E t) (hs : V.card ≤ A.card + i)
    (ha : A ⊆ V) : Covers V E (t+i) := by
  have h' := hits_cost (U:=V \ A) (E:=E) fun _ hx => g.through (mem_sdiff.mp hx).1
  refine (h.add h').weaken ?_ ?_
  · rw [union_sdiff_of_subset ha]
  rw [card_sdiff_of_subset ha]
  omega

theorem System.edge_bound (g : System V E r) (h : Covers A E t) :
    A.card ≤ t*r := by
  obtain ⟨M,hm,ht,hc⟩ := h
  refine (card_le_card hc).trans ?_
  exact (card_biUnion_le_card_mul M id r fun _ he => (g.uniform (hm he)).le).trans
    (Nat.mul_le_mul_right _ ht)

end
end CoverProduct
