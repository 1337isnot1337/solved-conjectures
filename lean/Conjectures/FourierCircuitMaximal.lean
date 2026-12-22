import Conjectures.FourierCircuitBasic

namespace FourierDim.Circuits
open Finset
open scoped Classical
noncomputable section

variable {G : Type} [DecidableEq G]

/-- The union of a maximum disjoint family meets every candidate. -/
theorem maximal_apart (A : Finset (Finset G)) (ne : ∀ T ∈ A, T.Nonempty) :
    ∃ F ⊆ A, Apart F ∧ ∀ T ∈ A, ∃ x ∈ T, x ∈ F.biUnion id := by
  let choices := A.powerset.filter Apart
  have empty : ∅ ∈ choices := by
    refine mem_filter.mpr ⟨empty_mem_powerset A,?_⟩
    intro T t
    exact (notMem_empty T t).elim
  obtain ⟨F,hF,best⟩ := exists_max_image choices card ⟨_,empty⟩
  obtain ⟨sub,dis⟩ := mem_filter.mp hF
  have sub' := mem_powerset.mp sub
  refine ⟨F,sub',dis,?_⟩
  intro T t
  by_contra! miss
  have apart (U : Finset G) (u : U ∈ F) : Disjoint T U :=
    disjoint_left.mpr fun x a b => miss x a (mem_biUnion.mpr ⟨U,u,b⟩)
  have out : T ∉ F := by
    obtain ⟨x,hx⟩ := ne T t
    exact fun h => disjoint_left.mp (apart T h) hx hx
  have more : insert T F ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset t sub'),?_⟩
    intro U u V v diff
    rcases mem_insert.mp u with rfl|hu <;> rcases mem_insert.mp v with rfl|hv
    · exact (diff rfl).elim
    · exact apart _ hv
    · exact (apart _ hu).symm
    · exact dis hu hv diff
  have h := best _ more
  rw [card_insert_of_notMem out] at h
  exact Nat.not_succ_le_self _ h

end
end FourierDim.Circuits
