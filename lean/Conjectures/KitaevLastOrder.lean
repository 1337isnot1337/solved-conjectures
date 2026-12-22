import Conjectures.KitaevBlocks

/-! Insert one vertex at a time to order any finite semicomplete digraph. -/

namespace KitaevTours.Last

variable {α : Type*} {R : α → α → Prop}

private theorem insertAfter (a z : α) (l : List α) (az : R a z)
    (ok : (a :: l).IsChain R) (pair : ∀ x ∈ l, R z x ∨ R x z) :
    ∃ s : List α, s.Perm (z :: l) ∧ (a :: s).IsChain R := by
  induction l generalizing a with
  | nil => exact ⟨_, List.Perm.refl _, List.isChain_cons_cons.mpr ⟨az, by simp⟩⟩
  | cons b l ih =>
    obtain ⟨ab,tail⟩ := List.isChain_cons_cons.mp ok
    rcases pair b List.mem_cons_self with h|h
    · exact ⟨_, List.Perm.refl _, List.isChain_cons_cons.mpr
        ⟨az,List.isChain_cons_cons.mpr ⟨h,tail⟩⟩⟩
    obtain ⟨s,perm,adj⟩ := ih b h tail fun x hx => pair x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: s, (perm.cons b).trans (List.Perm.swap _ _ _),
      List.isChain_cons_cons.mpr ⟨ab,adj⟩⟩

theorem arrange (l : List α) (pair : l.Pairwise fun x y => R x y ∨ R y x) :
    ∃ s : List α, s.Perm l ∧ s.IsChain R := by
  induction l with
  | nil => exact ⟨[], List.Perm.refl _, by simp⟩
  | cons z l ih =>
    obtain ⟨both,tail⟩ := List.pairwise_cons.mp pair
    obtain ⟨s,perm,adj⟩ := ih tail
    cases s with
    | nil => exact ⟨_, perm.cons z, by simp⟩
    | cons a s =>
      rcases both a (perm.mem_iff.mp List.mem_cons_self) with za|az
      · exact ⟨_, perm.cons z, List.isChain_cons_cons.mpr ⟨za,adj⟩⟩
      obtain ⟨t,p,c⟩ := insertAfter a z s az adj fun x hx =>
        both x (perm.mem_iff.mp (List.mem_cons_of_mem _ hx))
      exact ⟨_, ((p.cons a).trans (List.Perm.swap _ _ _)).trans (perm.cons z),c⟩

end KitaevTours.Last
