import Conjectures.UlamMatching

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {M : System V} {r s : ℕ}

/-- Index a submatching by row, with its vertices indexed by column. -/
theorem Matching.index (d : Matching M) (uniform : ∀ e ∈ M, e.card = r)
    (size : s ≤ M.card) :
    ∃ f : Fin s × Fin r ↪ V, ∀ i, univ.image (fun j => f (i,j)) ∈ M := by
  obtain ⟨p⟩ : Nonempty (Fin s ↪ ↥M) := Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_fin,Fintype.card_coe])
  let e (i : Fin s) : Fin r ≃ ↥(p i).val :=
    (Finset.equivFinOfCardEq (uniform _ (p i).property)).symm
  let u (ij : Fin s × Fin r) : V := (e ij.1 ij.2).val
  have hi : Injective u := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    change (e i j).val = (e k l).val at h
    have eq : i = k := by
      by_contra no
      have a := d.disjoint (p i).property (p k).property
        (fun eq => no (p.injective (Subtype.ext eq)))
      exact disjoint_left.mp a (e i j).property (h.symm ▸ (e k l).property)
    subst k
    rw [(e i).injective (Subtype.ext h)]
  refine ⟨⟨u,hi⟩,?_⟩
  intro i
  have eq : univ.image (fun j => u (i,j)) = (p i).val := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact (e i j).property
    intro hx
    obtain ⟨j,hj⟩ := (e i).surjective ⟨x,hx⟩
    exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩
  change univ.image (fun j => u (i,j)) ∈ M
  exact eq.symm ▸ (p i).property

end
end Ulam
