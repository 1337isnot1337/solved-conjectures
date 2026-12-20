import Conjectures.UlamLinkPiece
import Conjectures.UlamEmbedRows

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Duo
open Ulam.Embed
variable [DecidableEq V] {Q R A B : System V} {T : Finset V} {z : ℕ} {p : Equiv.Perm V} {x y : V}

theorem remove_point (x : V) (hx : x ∈ supp R) :
    (supp (avoid R {x})).card < (supp R).card := by
  apply card_lt_card
  constructor
  · intro v hv
    obtain ⟨e,h,hv⟩ := mem_biUnion.mp hv
    exact cover (avoid_sub _ _ h) hv
  · intro h
    obtain ⟨e,he,ex⟩ := mem_biUnion.mp (h hx)
    exact disjoint_left.mp (mem_avoid.mp he).2 ex (mem_singleton_self _)

theorem prune [Fintype V] (h : z*Fintype.card V < R.card) :
    ∃ A ⊆ R, A.Nonempty ∧ ∀ x ∈ supp A, z < degree A x := by
  let good (A : System V) := z*(supp A).card < A.card
  let S := R.powerset.filter good
  have base : R ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_univ _)) h⟩
  obtain ⟨A,hA,minimal⟩ := exists_min_image S (fun K => (supp K).card) ⟨R,base⟩
  obtain ⟨s,a⟩ := mem_filter.mp hA
  have high : z*(supp A).card < A.card := a
  refine ⟨A,mem_powerset.mp s,card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) high),?_⟩
  intro x hx
  by_contra! low
  have loss := avoid_loss A {x}
  rw [sum_singleton] at loss
  have shr := remove_point x hx
  have bound := Nat.mul_le_mul_left z (Nat.succ_le_of_lt shr)
  rw [Nat.mul_succ] at bound
  apply (not_le.mpr shr) (minimal _ ?_)
  exact mem_filter.mpr ⟨mem_powerset.mpr ((avoid_sub _ _).trans (mem_powerset.mp s)),
    show z*(supp (avoid A {x})).card < (avoid A {x}).card by omega⟩

end Duo

end
end Ulam
