import HookKills

/-!
# Building a sequence one element at a time
-/

namespace HookAudit.Forms
open RingTheory.Sequence

variable {R : Type} [CommRing R]

inductive Chain (cond : Ideal R → R → Prop) : List R → Prop
  | nil : Chain cond []
  | snoc {l : List R} {x : R} (h : Chain cond l) (hi : cond (Ideal.ofList l) x) :
      Chain cond (l ++ [x])

abbrev Free : List R → Prop := Chain RegularMod

abbrev LocalFree (P : Ideal R) : List R → Prop := Chain (Near P)

theorem to_local (P : Ideal R) [P.IsPrime] {l : List R} (h : Free l) : LocalFree P l := by
  induction h with
  | nil => exact .nil
  | snoc _ hx ih => exact .snoc ih (near P hx)

theorem weak {l : List R} (h : Free l) : IsWeaklyRegular R l := by
  induction h with
  | nil => exact IsWeaklyRegular.nil R R
  | @snoc l x _ hx ih =>
    rw [isWeaklyRegular_append_iff,isWeaklyRegular_singleton_iff]
    have e : (Ideal.ofList l • ⊤ : Submodule R R) = Ideal.ofList l := by
      exact Ideal.mul_top _
    rw [e]
    exact ⟨ih,regular_iff.mp hx⟩

end HookAudit.Forms
