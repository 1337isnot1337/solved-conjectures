import Conjectures.KitaevTwin
import Conjectures.KitaevLeaf
import Conjectures.KitaevRestoreOne

/-!
# The degree and twin reduction for a marked independent set

The induction hypothesis on each deletion suffices to handle an isolate,
a leaf or a nonadjacent twin. Thus omission only needs to be applied
when there are enough distinct neighbors.
-/

namespace KitaevTours
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {S X : Finset V} {w : List V} {k : ℕ}

theorem OnSet.isolated (old : OnSet G S k w) (hk : 2 ≤ k) (nx : x ∉ S)
    (isolated : ∀ y ∈ S, ¬G.Adj x y) :
    ∃ z, OnSet G (insert x S) k z := by
  have fresh : x ∉ w := fun hx => nx (old.inside _ hx)
  have copies : (List.replicate k x).count x = k := by simp
  refine ⟨List.replicate k x ++ w,old.extend nx ?_ ?_ ?_⟩
  · have drop : (List.replicate k x).filter (fun a => decide (a ≠ x)) = [] := by
      refine List.filter_eq_nil_iff.mpr ?_
      intro a ha
      simp [(List.mem_replicate.mp ha).2]
    rw [List.filter_append,drop,List.nil_append,CopyLetter.remove_eq fresh]
  · rw [List.count_append,copies,List.count_eq_zero_of_not_mem fresh,add_zero]
  intro y hy
  constructor
  · intro h
    have none : y ∉ List.replicate k x := fun he => nx ((List.mem_replicate.mp he).2 ▸ hy)
    have bound := (h [] (List.replicate k x) w rfl).1
    rw [copies,List.count_eq_zero_of_not_mem none] at bound
    omega
  exact fun e => (isolated _ hy e).elim

namespace Surplus
variable [Fintype V]

private theorem finish_deletion (hn : 4 ≤ Fintype.card V)
    (done : ∃ z, OnSet G (insert x (univ.erase x)) (Fintype.card V / 2) z) :
    WithinBound G := by
  obtain ⟨z,word⟩ := done
  rw [insert_erase (mem_univ _)] at word
  have copies (v) := word.copies v (mem_univ v)
  refine ⟨z,copies,fun v => List.count_pos_iff.mp (by rw [copies]; omega),?_⟩
  intro y v ne
  rw [← alternates_iff ne,word.adj _ (mem_univ _) _ (mem_univ _) ne]

omit [DecidableEq V] in
private theorem neighbor_iff : y ∈ neighbors G {x} ↔ G.Adj x y := by
  simp [mem_neighbors]

theorem Deletions.reduce (hn : 4 ≤ Fintype.card V)
    (h : Deletions G (Fintype.card V / 2))
    (ind : ∀ a ∈ X, ∀ b ∈ X, ¬G.Adj a b) :
    WithinBound G ∨ ((∀ a ∈ X, 2 ≤ (neighbors G {a}).card) ∧
      ∀ a ∈ X, ∀ b ∈ X, a ≠ b → neighbors G {a} ≠ neighbors G {b}) := by
  have hk : 2 ≤ Fintype.card V / 2 := by omega
  by_cases large : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card
  · by_cases distinct : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → neighbors G {a} ≠ neighbors G {b}
    · exact .inr ⟨large,distinct⟩
    push Not at distinct
    obtain ⟨a,ha,b,hb',ne,eq⟩ := distinct
    have no := ind _ ha _ hb'
    obtain ⟨w,old⟩ := h.word a
    have hb : b ∈ univ.erase a := mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩
    refine .inl (finish_deletion hn (old.twin hk (notMem_erase _ _) hb ?_))
    intro v _
    by_cases same : v = b
    · subst v; exact iff_of_false no (G.loopless.irrefl _)
    rw [← neighbor_iff,eq,neighbor_iff]
  push Not at large
  obtain ⟨a,_,small⟩ := large
  obtain ⟨w,old⟩ := h.word a
  left
  by_cases zero : (neighbors G {a}).card = 0
  · have empty := card_eq_zero.mp zero
    refine finish_deletion hn (old.isolated hk (notMem_erase _ _) ?_)
    intro y _
    rw [← neighbor_iff,empty]
    exact notMem_empty _
  obtain ⟨b,eq⟩ := card_eq_one.mp (show (neighbors G {a}).card = 1 by omega)
  have adj : G.Adj a b := neighbor_iff.mp (by rw [eq]; exact mem_singleton_self _)
  have hb : b ∈ univ.erase a := mem_erase.mpr ⟨adj.ne.symm,mem_univ _⟩
  refine finish_deletion hn (old.leaf hk (notMem_erase _ _) hb ?_)
  intro v _
  rw [← neighbor_iff,eq,mem_singleton]

end Surplus
end
end KitaevTours
