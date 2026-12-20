import Conjectures.UlamGlue
import Mathlib.Combinatorics.Hall.Basic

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

omit [DecidableEq V] in
theorem enough (F : System V) (g : Finset V → Finset V)
    (size : ∀ e ∈ F, F.card*s ≤ (g e).card) :
    ∃ f : ↥F × Fin s ↪ V, ∀ x, f x ∈ g x.1.val := by
  let a := fun x : ↥F × Fin s => g x.1.val
  have hall (L : Finset (↥F × Fin s)) : L.card ≤ (L.biUnion a).card := by
    rcases L.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    have n : L.card ≤ F.card*s := by
      simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using card_le_univ L
    exact n.trans ((size _ x.1.property).trans (card_le_card (subset_biUnion_of_mem a hx)))
  obtain ⟨f,i,l⟩ := (all_card_le_biUnion_card_iff_exists_injective a).mp hall
  exact ⟨⟨f,i⟩,l⟩

omit [DecidableEq V] in
theorem unique_labels (dis : (↑F : Set _).PairwiseDisjoint g)
    (sz : ∀ e ∈ F, s ≤ (g e).card) :
    ∃ f : ↥F × Fin s ↪ V, ∀ x, f x ∈ g x.1.val := by
  have get (e : ↥F) : Nonempty (Fin s ↪ ↥(g e.val)) :=
    Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,Fintype.card_coe]; exact sz _ e.property)
  let f := fun x : ↥F × Fin s => ((get x.1).some x.2).val
  have occ (x : ↥F × Fin s) : f x ∈ g x.1.val := ((get x.1).some x.2).property
  have inj : Injective f := by
    rintro ⟨e,i⟩ ⟨a,j⟩ eq
    have same : e = a := by
      by_contra ne
      exact disjoint_left.mp (dis e.property a.property (fun h => ne (Subtype.ext h)))
        (occ (e,i)) (eq.symm ▸ occ (a,j))
    subst a
    exact congrArg (Prod.mk e) ((get e).some.injective (Subtype.ext eq))
  exact ⟨⟨f,inj⟩,occ⟩

end Pairs

end
end Ulam
