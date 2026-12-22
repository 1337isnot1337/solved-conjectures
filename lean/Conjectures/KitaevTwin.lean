import Conjectures.KitaevExtension
import Mathlib.Logic.Equiv.Basic

/-!
# Restoring a nonadjacent twin

Replace each occurrence of the partner by a pair. Reverse the first
pair so the partners do not alternate. Erasing either one recovers the
old word up to a transposition of the alphabet.
-/

namespace KitaevTours
open Finset CopyLetter
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {S : Finset V} {w : List V} {k : ℕ}

private theorem swapped (ne : x ≠ y) (nx : x ∉ w) :
    (beforeEach x y w).filter (fun a => decide (a ≠ y)) = w.map (Equiv.swap x y) := by
  induction w with
  | nil => rfl
  | cons a vs ih =>
    have fresh : a ≠ x := fun h => nx (List.mem_cons.mpr (.inl h.symm))
    have n : x ∉ vs := fun h => nx (List.mem_cons_of_mem _ h)
    by_cases e : a = y
    · subst a
      rw [beforeEach,ite_eq_left (rfl : y = y)]
      simp only [List.filter_cons,ih n]
      simp [ne]
    rw [beforeEach,ite_eq_right e]
    simp only [List.filter_cons,ih n]
    simp [e,Equiv.swap_apply_of_ne_of_ne fresh e]

private theorem unchanged (nx : x ∉ w) (ny : y ∉ w) : w.map (Equiv.swap x y) = w := by
  refine Eq.trans (List.map_congr_left ?_) (List.map_id w)
  exact fun a ha => Equiv.swap_apply_of_ne_of_ne (fun e => nx (e ▸ ha)) (fun e => ny (e ▸ ha))

theorem OnSet.twin (old : OnSet G S k w) (hk : 2 ≤ k) (nx : x ∉ S) (hy : y ∈ S)
    (twin : ∀ v ∈ S, G.Adj x v ↔ G.Adj y v) :
    ∃ z, OnSet G (insert x S) k z := by
  have ne : x ≠ y := fun e => nx (e.symm ▸ hy)
  obtain ⟨p,q,r,rfl,np,nq⟩ := two_occurrences (hk.trans_eq (old.copies y hy).symm)
  have px : x ∉ p := fun h => nx (old.inside x (by simp [h]))
  have qx : x ∉ q := fun h => nx (old.inside x (by simp [h]))
  have rx : x ∉ r := fun h => nx (old.inside x (by simp [h]))
  let z := p ++ y :: x :: (q ++ x :: y :: beforeEach x y r)
  refine ⟨z,old.extend nx ?_ ?_ ?_⟩
  · simp only [z,List.filter_append,List.filter_cons,remove_eq px,remove_eq qx,keep ne rx]
    simp [ne.symm]
  · have copies := old.copies y hy
    simp only [z,List.count_append,List.count_cons_self,List.count_cons_of_ne ne.symm,
      List.count_eq_zero_of_not_mem px,List.count_eq_zero_of_not_mem qx,
      List.count_eq_zero_of_not_mem np,List.count_eq_zero_of_not_mem nq,count ne rx] at copies ⊢
    omega
  intro v hv
  rw [twin _ hv]
  by_cases e : v = y
  · subst v
    constructor
    · intro h
      have sep := ((alternates_iff ne).mp h).1
      exact (nq (sep (p ++ [y]) q (y :: beforeEach x y r) (by simp [z]))).elim
    exact fun e => (e.ne rfl).elim
  have vx : v ≠ x := fun h => nx (h ▸ hv)
  have eq : z.filter (fun a => decide (a ≠ y)) =
      (p ++ y :: (q ++ y :: r)).map (Equiv.swap x y) := by
    simp only [z,List.filter_append,List.filter_cons,remove_eq np,remove_eq nq,swapped ne rx,
      List.map_append,List.map_cons,unchanged px np,unchanged qx nq]
    simp [ne]
  have alt := alternates_map (w := p ++ y :: (q ++ y :: r))
    (x := y) (y := v) (Equiv.swap x y) (Equiv.swap x y).injective
  rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne vx e] at alt
  rw [← alternates_filter (fun a => decide (a ≠ y)) (decide_eq_true ne)
    (decide_eq_true e),eq,alt,old.adj y hy v hv (Ne.symm e)]

end
end KitaevTours
