import Conjectures.KitaevExtension

/-!
# Restoring a leaf

Place copies on both sides of its neighbor's first occurrence and before
every occurrence after the second. The two-letter projection on the
leaf and its neighbor alternates. The first two copies witness failure
of alternation with every other letter.
-/

namespace KitaevTours
open Finset CopyLetter
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {S : Finset V} {w : List V} {k : ℕ}

namespace CopyLetter

private def Prefix (x y : V) (w : List V) :=
  ∀ p q, w = p ++ q → p.count y ≤ p.count x ∧ p.count x ≤ p.count y + 1

private theorem Prefix.alternates (h : Prefix x y w) : Alternates x y w := by
  intro p q r hw
  have := h p (q ++ r) (by rw [← List.append_assoc]; exact hw)
  have h' := h (p ++ q) r hw
  rw [List.count_append,List.count_append] at h'
  omega

private theorem Prefix.pair (h : Prefix x y w) (ne : x ≠ y) : Prefix x y (x :: y :: w) := by
  intro p q hp
  cases p with
  | nil => simp
  | cons a p =>
    obtain ⟨ha,h₁⟩ := List.cons.inj hp
    subst a
    cases p with
    | nil => simp [ne]
    | cons b p =>
      obtain ⟨hb,h₂⟩ := List.cons.inj h₁
      subst b
      have := h p q h₂
      simp only [List.count_cons_self,List.count_cons_of_ne ne,List.count_cons_of_ne ne.symm]
      omega

private def both (x y a : V) := decide (a = x ∨ a = y)

private theorem project (ne : x ≠ y) (nx : x ∉ w) :
    Prefix x y ((beforeEach x y w).filter (both x y)) := by
  induction w with
  | nil =>
    intro p q h
    have := (List.append_eq_nil_iff.mp h.symm).1
    simp [this]
  | cons a vs ih =>
    have ax : a ≠ x := fun h => nx (List.mem_cons.mpr (.inl h.symm))
    have next := ih (fun h => nx (List.mem_cons_of_mem _ h))
    by_cases e : a = y
    · subst a
      simpa [beforeEach,both] using next.pair ne
    simpa [beforeEach,both,e,ax] using next

private theorem skip_pair (nx : x ∉ w) (ny : y ∉ w) : w.filter (both x y) = [] := by
  refine List.filter_eq_nil_iff.mpr fun a ha => ?_
  simp only [both,decide_eq_true_eq]
  exact fun h => h.elim (fun e => nx (e ▸ ha)) (fun e => ny (e ▸ ha))

end CopyLetter

theorem OnSet.leaf (old : OnSet G S k w) (hk : 2 ≤ k) (nx : x ∉ S) (hy : y ∈ S)
    (leaf : ∀ v ∈ S, G.Adj x v ↔ v = y) :
    ∃ z, OnSet G (insert x S) k z := by
  have ne : x ≠ y := fun e => nx (e.symm ▸ hy)
  obtain ⟨p,q,r,rfl,np,nq⟩ := two_occurrences (hk.trans_eq (old.copies y hy).symm)
  have px : x ∉ p := fun h => nx (old.inside x (by simp [h]))
  have qx : x ∉ q := fun h => nx (old.inside x (by simp [h]))
  have rx : x ∉ r := fun h => nx (old.inside x (by simp [h]))
  let z := p ++ x :: y :: x :: (q ++ y :: beforeEach x y r)
  refine ⟨z,old.extend nx ?_ ?_ ?_⟩
  · simp only [z,List.filter_append,List.filter_cons,remove_eq px,remove_eq qx,keep ne rx]
    simp [ne.symm]
  · have copies := old.copies y hy
    simp only [z,List.count_append,List.count_cons_self,List.count_cons_of_ne ne.symm,
      List.count_eq_zero_of_not_mem px,List.count_eq_zero_of_not_mem qx,
      List.count_eq_zero_of_not_mem np,List.count_eq_zero_of_not_mem nq,count ne rx] at copies ⊢
    omega
  intro v hv
  rw [leaf v hv]
  constructor
  · intro h
    have sep := ((alternates_iff (show x ≠ v from fun e => nx (e.symm ▸ hv))).mp h).1
    exact List.mem_singleton.mp (sep p [y] (q ++ y :: beforeEach x y r) rfl)
  intro eq
  subst y
  have h := ((project ne rx).pair ne).pair ne
  apply (alternates_filter (both x v) (by simp [both]) (by simp [both])).mp
  have drop₁ := skip_pair px np
  have drop₂ := skip_pair qx nq
  have first : both x v x = true := by simp [both]
  have second : both x v v = true := by simp [both]
  simpa only [z,List.filter_append,List.filter_cons,first,second,ite_true,
    drop₁,drop₂,List.nil_append] using h.alternates

end
end KitaevTours
