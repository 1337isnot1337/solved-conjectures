import Conjectures.UlamLink

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {A B M : System V}

theorem Matching.mono (h : Matching A) (sub : B ⊆ A) : Matching B :=
  by
    intro x hx y hy n
    exact h (sub hx) (sub hy) n

theorem Matching.disjoint (h : Matching M) {p q : Finset V} (a : p ∈ M) (c : q ∈ M)
    (ne : p ≠ q) : Disjoint p q := h a c ne

variable [DecidableEq V]

theorem Matching.add (h : Matching M) {p : Finset V}
    (a : ∀ q ∈ M, Disjoint p q) : Matching (insert p M) := by
  rw [Matching,coe_insert]
  exact Set.PairwiseDisjoint.insert h fun q hq _ => a q hq

omit [DecidableEq V] in
theorem maximum_matching (A : System V) :
    ∃ M ⊆ A, Matching M ∧ ∀ N ⊆ A, Matching N → N.card ≤ M.card := by
  classical
  let F := A.powerset.filter Matching
  have h : (∅ : System V) ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Matching]⟩
  obtain ⟨M,hm,maximal⟩ := exists_max_image F card ⟨_,h⟩
  obtain ⟨a,b⟩ := mem_filter.mp hm
  exact ⟨M,mem_powerset.mp a,b,fun N sub hn =>
    maximal N (mem_filter.mpr ⟨mem_powerset.mpr sub,hn⟩)⟩

variable [Fintype V] [Nonempty V]

theorem largest_star (A : System V) :
    ∃ (x : V) (M : System V), M ⊆ link A x ∧ Matching M ∧ StarBound A M.card := by
  choose N sub dis bound using fun x => maximum_matching (link A x)
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => (N x).card) univ_nonempty
  exact ⟨x,N x,sub x,dis x,fun y M hM hm =>
    (bound y M hM hm).trans (hx y (mem_univ _))⟩

end
end Ulam
