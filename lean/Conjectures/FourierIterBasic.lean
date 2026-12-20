import Conjectures.FourierCircuitBasic

/-! Class counts in successive quotients of the original support. -/

namespace FourierDim.Iter
open Finset Module
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

def classes (S : Finset G) (A : Submodule (ZMod 2) G) : ℕ := (S.image A.mkQ).card

def lift (A : Submodule (ZMod 2) G) (D : Submodule (ZMod 2) (G ⧸ A)) :=
  LinearMap.ker (D.mkQ.comp A.mkQ)

theorem classes_lift (S : Finset G) (A : Submodule (ZMod 2) G)
    (D : Submodule (ZMod 2) (G ⧸ A)) :
    classes S (lift A D) = ((S.image A.mkQ).image D.mkQ).card := by
  let f := D.mkQ.comp A.mkQ
  have sur : Function.Surjective f := D.mkQ_surjective.comp A.mkQ_surjective
  let e := f.quotKerEquivOfSurjective sur
  unfold classes lift
  rw [← card_image_of_injective _ e.injective, image_image, image_image]
  rfl

variable [Fintype G]

theorem rank_lift (A : Submodule (ZMod 2) G) (D : Submodule (ZMod 2) (G ⧸ A)) :
    finrank (ZMod 2) (lift A D) = finrank (ZMod 2) A + finrank (ZMod 2) D := by
  let f := D.mkQ.comp A.mkQ
  have sur : Function.Surjective f := D.mkQ_surjective.comp A.mkQ_surjective
  have h := (lift A D).finrank_quotient_add_finrank
  rw [(show finrank (ZMod 2) (G ⧸ lift A D) = finrank (ZMod 2) ((G ⧸ A) ⧸ D)
        from (f.quotKerEquivOfSurjective sur).finrank_eq)] at h
  have hA := A.finrank_quotient_add_finrank
  have hD := D.finrank_quotient_add_finrank
  omega

/-- Representatives of the remaining classes together with a basis of
the queried space suffice to span the original support. -/
theorem span_le (S : Finset G) (A : Submodule (ZMod 2) G) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set G)) ≤
      finrank (ZMod 2) A + classes S A := by
  let D := Submodule.span (ZMod 2) (S.image A.mkQ : Set (G ⧸ A))
  have le : Submodule.span (ZMod 2) (S : Set G) ≤ lift A D := by
    apply Submodule.span_le.mpr
    intro x hx
    change D.mkQ (A.mkQ x) = 0
    exact (Submodule.Quotient.mk_eq_zero D).mpr
      (Submodule.subset_span (mem_image_of_mem _ hx))
  refine (Submodule.finrank_mono le).trans ?_
  rw [rank_lift]
  exact Nat.add_le_add_left (finrank_span_finset_le_card (S.image A.mkQ)) _

end
end FourierDim.Iter
