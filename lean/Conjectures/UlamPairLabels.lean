import Conjectures.UlamPairPartite
import Conjectures.UlamCodegree

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Pairs
open Duo Real Filter
variable [DecidableEq V] {A B Q R : System V} {T U : Finset V} {g : Finset V → Finset V}
  {s h d j b : ℕ} {p : Equiv.Perm V}

open UnavoidablePartite UnavoidableBranching

variable [Fintype V]

structure Projection (B R : System V) (g : Finset V → Finset V) (s : ℕ) : Prop where
  pairs : ∀ e ∈ R, e.card = 2
  edges : ∀ e ∈ R, ∀ v ∈ g e, v ∉ supp R ∧ insert v e ∈ B
  sites : ∀ e ∈ R, (g e).card ≤ s
  local_bound : ∀ x l, (R.filter fun e => x ∈ e ∧ l ∈ g e).card ≤ s

omit [Fintype V] in
theorem project (pairs : ∀ e ∈ R, e.card = 2)
    (edges : ∀ e ∈ R, ∀ v ∈ g e, v ∉ supp R ∧ insert v e ∈ B)
    (sm : ∀ e : Finset V, e.card = 2 → codegree B e ≤ s) :
    Projection B R g s := by
  refine ⟨pairs,edges,?_,?_⟩
  · intro e he
    apply le_trans _ (sm e (pairs e he))
    refine card_le_card_of_injOn (fun v => insert v e)
      (fun v hv => mem_filter.mpr ⟨(edges e he v hv).2,subset_insert _ _⟩) ?_
    intro v hv w _ eq
    change insert v e = insert w e at eq
    have a : v ∈ insert w e := eq ▸ mem_insert_self v e
    exact (mem_insert.mp a).resolve_right fun b => (edges e he v hv).1 (cover he b)
  intro x l
  let D := R.filter fun e => x ∈ e ∧ l ∈ g e
  rcases D.eq_empty_or_nonempty with z|⟨e,he⟩
  · exact (congrArg card z).le.trans (Nat.zero_le _)
  obtain ⟨a,b,c⟩ := mem_filter.mp he
  have ne : x ≠ l := fun eq => (edges e a l c).1 (eq ▸ cover a b)
  apply le_trans _ (sm {x,l} (card_pair_eq_two_iff.mpr ne))
  refine card_le_card_of_injOn (fun e => insert l e) ?_ ?_
  · intro f hf
    obtain ⟨i,j,k⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨(edges f i l k).2,insert_subset (mem_insert_of_mem j)
      (singleton_subset_iff.mpr (mem_insert_self _ _))⟩
  intro f hf f' hf' eq
  have free (u) (h : u ∈ D) : l ∉ u := by
    obtain ⟨i,_,k⟩ := mem_filter.mp h
    exact fun a => (edges u i l k).1 (cover i a)
  simpa only [erase_insert (free f hf),erase_insert (free f' hf')] using
    congrArg (fun u : Finset V => u.erase l) eq

end Pairs

end
end Ulam
