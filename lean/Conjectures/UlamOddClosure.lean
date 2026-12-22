import Conjectures.UlamOddAssign

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

namespace Rule
variable {A : System (Fin n)} {X : Finset ℕ}

theorem guide_of_missing (a : Uniform r A) (miss : sizes A r h ⊆ X) :
    ∃ C, Guide r X A C ∧ ∀ T, (C T).card ≤ r*h := by
  have chooseList (T : Finset (Fin n)) : ∃ L : Finset (Fin n), L.card ≤ r*h ∧
      ∀ e ∈ A, T ⊆ e → T.card < r → T.card ∉ X → ∃ x ∈ e, x ∉ T ∧ x ∈ L := by
    by_cases p : T.card < r ∧ T.card ∉ X
    · have no : ¬ Petals A T h := fun pet => p.2 (miss (mem_sizes.mpr ⟨p.1,T,rfl,pet⟩))
      obtain ⟨L,len,dis,get⟩ := missing a p.1 no
      refine ⟨L,len,?_⟩
      intro e he sub _ _
      obtain ⟨x,j,k⟩ := get _ he sub
      exact ⟨x,k,disjoint_left.mp dis j,j⟩
    exact ⟨∅,by simp,fun _ _ _ l u => (p ⟨l,u⟩).elim⟩
  choose C s c using chooseList
  exact ⟨C,fun e he T ht => c T e he ht,s⟩

theorem allowed {f : Rule r} (act : Active r X f) (S : Finset (Fin r))
    (fix : cl f S = S) (ne : S ≠ univ) : S.card ∈ X := by
  have l := card_lt_card (show S ⊂ univ from ssubset_univ_iff.mpr ne)
  rw [card_univ,Fintype.card_fin] at l
  by_contra miss
  obtain ⟨x,out,p⟩ := act S l miss
  have c := closed f S
  rw [fix] at c
  exact out (c S (Subset.refl _) _ p)

end Rule

end
end Ulam.Odd
