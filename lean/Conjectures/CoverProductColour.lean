import Conjectures.CoverProductExchange

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
variable {β : Type*} {L : Finset α → β → Prop} {u v : β}

structure Lists (U : Finset α) (d : ℕ) (L : Finset α → β → Prop) : Prop where
  valid : ∀ ⦃X u⦄, L X u → X ⊆ U ∧ X.card = d
  total : ∀ X ⊆ U, X.card = d → ∃ u, L X u
  mixed : ∃ X Y u v, L X u ∧ L Y v ∧ u ≠ v

def Rigidity (L : Finset α → β → Prop) :=
  ∀ ⦃X Y u v⦄, L X u → L Y v → Disjoint X Y → u = v

omit [DecidableEq α] in
theorem Lists.unique (g : Lists U d L) (hr : Rigidity L) (hn : 2*d ≤ U.card)
    (hu : L X u) (hv : L X v) : u = v := by
  classical
  obtain ⟨hs,hc⟩ := g.valid hu
  obtain ⟨Y,hy,hd,he⟩ := disjoint_partner hs (by omega : X.card + d ≤ U.card)
  obtain ⟨w,hw⟩ := g.total _ hy hd
  exact (hr hu hw he).trans (hr hv hw he).symm

theorem Lists.change (g : Lists U d L) (hr : Rigidity L) (hn : 2*d ≤ U.card) :
    ∃ A B u v, L A u ∧ L B v ∧ u ≠ v ∧ (A ∪ B).card = d+1 := by
  obtain ⟨X,Y,x,y,hx,hy,h⟩ := g.mixed
  obtain ⟨hs,hc⟩ := g.valid hx
  obtain ⟨ht,he⟩ := g.valid hy
  obtain ⟨A,_,B,hb,_,hB,hab,ha,hb'⟩ :=
    near_step (P:=fun T => L T x) hs ht (hc.trans he.symm) hx
      (fun h' => h (g.unique hr hn h' hy))
  obtain ⟨z,hz⟩ := g.total _ hb (hB.trans hc)
  exact ⟨A,B,x,z,ha,hz,fun e => hb' (e.symm ▸ hz),by omega⟩

omit [DecidableEq α] in
theorem Lists.tight (g : Lists U d L) (hr : Rigidity L) : U.card ≤ 2*d := by
  classical
  by_contra! h
  obtain ⟨A,B,u,v,ha,hb,he,hl⟩ := g.change hr h.le
  obtain ⟨T,ht,hc,hd⟩ := disjoint_partner
    (union_subset (g.valid ha).1 (g.valid hb).1) (by omega : (A ∪ B).card+d ≤ U.card)
  obtain ⟨w,hw⟩ := g.total _ ht hc
  exact he ((hr ha hw (hd.mono_left subset_union_left)).trans
    (hr hb hw (hd.mono_left subset_union_right)).symm)

omit [DecidableEq α] in
theorem Lists.different (g : Lists U d L) (hn : 2*d < U.card) :
    ∃ A B u v, L A u ∧ L B v ∧ u ≠ v ∧ Disjoint A B := by
  by_contra h
  apply hn.not_ge
  apply g.tight
  intro A B u v ha hb hd
  by_contra he
  exact h ⟨A,B,u,v,ha,hb,he,hd⟩

theorem Lists.flip (g : Lists U d L) (hr : Rigidity L) (hn : U.card = 2*d)
    (ha : L A u) : L (U \ A) u := by
  obtain ⟨hs,hc⟩ := g.valid ha
  have := card_sdiff_add_card_eq_card hs
  obtain ⟨v,hv⟩ := g.total (U \ A) sdiff_subset (by omega)
  rwa [hr ha hv (disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 h1)]

end
end CoverProduct
