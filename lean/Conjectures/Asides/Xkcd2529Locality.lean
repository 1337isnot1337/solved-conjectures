import Conjectures.Asides.Xkcd2529Patch

/-! # An edit changes only a bounded number of opportunities -/

namespace MarbleWalk.Patterns
open Polynomial Slots Finset
open scoped Classical
noncomputable section

def cost (L : ℕ) := (vertices (2*L+18)).card

theorem near_head {v : Path} {p x : Point} (hv : v.IsChain Adj) (hp : v.head? = some p)
    (hx : x ∈ v) : taxicab (x-p) ≤ v.length := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hp
  exact (chain_close hv hx).trans (Nat.le_succ _)

private theorem meet {a b : Path} {p q x : Point} {L : ℕ}
    (ha : a.IsChain Adj) (hp : a.head? = some p) (hx : x ∈ a)
    (hb : b.IsChain Adj) (hq : b.head? = some q) (hx' : x ∈ b)
    (len : a.length + b.length ≤ 2*L+18) :
    q ∈ (vertices (2*L+18)).image (p+·) := by
  have h₁ := near_head ha hp hx
  have h₂ := near_head hb hq hx'
  refine mem_image.mpr ⟨q-p,mem_vertices.mpr ?_,add_sub_cancel _ _⟩
  simp only [taxicab, Prod.fst_sub,Prod.snd_sub] at h₁ h₂ ⊢
  omega

variable {f : Bool} {w u v a b : Path} {p : Point} {L n : ℕ}

private theorem near_slot {x : Point} {q : Point}
    (hv : v.IsChain Adj) (hp : v.head? = some p) (len : v.length ≤ L)
    (hs : (slot f x).IsChain Adj) (hq : (slot f x).head? = some q)
    (far : q ∉ (vertices (2*L+18)).image (p+·)) :
    ∀ y ∈ slot f x, y ∉ v := by
  intro y hy h
  apply far
  refine meet hv hp h hs hq hy ?_
  rw [slot_length]
  have : size f ≤ 18 := by cases f <;> decide
  omega

theorem Patch.spots (h : Patch f L (a ++ u ++ b) p u v) (hw' : SAW n (a ++ v ++ b)) :
    (Patterns.spots f (a ++ v ++ b)).card ≤ (Patterns.spots f (a ++ u ++ b)).card + cost L := by
  let B := (vertices (2*L+18)).image (p+·)
  have incl : Patterns.spots f (a ++ v ++ b) ⊆ Patterns.spots f (a ++ u ++ b) ∪ B := by
    intro q hq
    by_cases he : q ∈ B
    · exact mem_union_right _ he
    obtain ⟨x,hs,head⟩ := (mem_filter.mp hq).2
    have e := near_slot h.chain h.vfirst h.newLen (factor_chain hw'.chain hs) head he
    exact mem_union_left _ (Spot.mem ⟨x,retain h.new_ne hs e u,head⟩)
  exact (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (show B.card ≤ cost L from card_image_le) _))

theorem Patch.rooms (h : Patch f L (a ++ u ++ b) p u v) (hw : SAW n (a ++ u ++ b)) :
    (room f L (a ++ u ++ b)).card ≤ (room f L (a ++ v ++ b)).card + cost L := by
  let B := (vertices (2*L+18)).image (p+·)
  have incl : room f L (a ++ u ++ b) ⊆ room f L (a ++ v ++ b) ∪ B := by
    intro q hq
    by_cases he : q ∈ B
    · exact mem_union_right _ he
    obtain ⟨s,t,g⟩ := (mem_filter.mp hq).2
    have old : ∀ x ∈ s, x ∉ u := by
      intro x hx hu
      exact he (meet (factor_chain hw.chain h.old) h.first hu (factor_chain hw.chain g.old)
        g.first hx (by have := h.oldLen; have := g.oldLen; omega))
    have new : ∀ x ∈ t, x ∉ v := by
      intro x hx hv
      exact he (meet h.chain h.vfirst hv g.chain g.vfirst hx
        (by have := h.newLen; have := g.newLen; omega))
    apply mem_union_left
    apply Patch.mem (u := s) (v := t)
    refine ⟨retain h.old_ne g.old old v,g.first,g.same,g.last,g.oldLen,g.newLen,
      g.simple,g.chain,?_,g.pat⟩
    intro x hx hx'
    apply g.fresh x hx
    simp only [List.mem_append] at hx' ⊢
    exact hx'.imp_left (fun hh => Or.inl (hh.resolve_right (new x hx)))
  exact (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (show B.card ≤ cost L from card_image_le) _))

end
end MarbleWalk.Patterns
