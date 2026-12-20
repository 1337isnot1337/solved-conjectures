import Conjectures.UlamPartition

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

variable (p : Fin k → Equiv.Perm V)

def remainder (H : Fin k → System V) (p : Fin k → Equiv.Perm V) (F : System V) :=
  fun i => H i \ copy (p i) F

theorem residual (g : ∀ i, copy (p i) F ⊆ H i) (h : Inputs H m) :
    Inputs (remainder H p F) (m - F.card) := by
  intro i
  refine ⟨fun e he => (h i).1 _ (mem_sdiff.mp he).1,?_⟩
  simp only [remainder,card_sdiff_of_subset (g i),copy_card,(h i).2]

theorem prepend (g : ∀ i, copy (p i) F ⊆ H i) (ne : F.Nonempty)
    (s : Split (remainder H p F) r) : Split H (r+1) := by
  obtain ⟨I,_,P,q,size,live,sub,dis,all⟩ := s
  let A : Option I → System V := fun o => o.elim F P
  let f : Option I → Fin k → Equiv.Perm V := fun o => o.elim p q
  refine ⟨Option I,inferInstance,A,f,by rw [Fintype.card_option,size],?_,?_,?_,?_⟩
  · rintro (_|t)
    · exact ne
    exact live t
  · rintro (_|t) i
    · exact g i
    exact (sub t i).trans sdiff_subset
  · have apart (t : I) (i : Fin k) : Disjoint (copy (p i) F) (copy (q t i) (P t)) :=
      disjoint_left.mpr fun _ he ht => (mem_sdiff.mp (sub t i ht)).2 he
    rintro i (_|t) (_|u) h
    · exact False.elim (h rfl)
    · exact apart u i
    · exact (apart t i).symm
    · exact dis i (fun e => h (congrArg some e))
  intro i e he
  by_cases h : e ∈ copy (p i) F
  · exact ⟨none,h⟩
  obtain ⟨t,ht⟩ := all i e (mem_sdiff.mpr ⟨he,h⟩)
  exact ⟨some t,ht⟩

end
end Ulam
