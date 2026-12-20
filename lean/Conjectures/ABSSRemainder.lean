import Conjectures.ABSSGuard

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)
variable (ω : V → Option V)

/-- Indices retained only because a proposal was rejected. -/
def back (b : Bool) (U : Finset V) :=
  U.filter fun x => A.avail ω b x ∧ probed A.P (atIndex b x) ω

theorem back_le (b : Bool) (U : Finset V) :
    (A.back ω b U).card ≤ (rejects A.P G.block (S.slice b U) ω).card := by
  apply le_trans _ (card_image_le (f:=side b))
  apply card_le_card
  intro x h
  obtain ⟨hx,keep,z,i,k,e⟩ := mem_filter.mp h
  have m : S.allowed (z,i) := A.M.supp z i k.2
  have hit : rejected A.P G.block (z,i) ω := by
    by_contra n
    exact keep (z,i) ⟨k,n⟩ e
  exact mem_image.mpr ⟨(z,i),mem_filter.mpr ⟨S.mem_slice.mpr ⟨m,by rw [show side b (z,i) = x from e]; exact hx⟩,hit⟩,e⟩

theorem can_keep {b : Bool} {x : V} (h : ¬probed A.P (atIndex b x) ω) :
    A.avail ω b x := fun a v e => h ⟨a.1,a.2,v.1,e⟩

theorem was_hit {b : Bool} {x : V} {U : Finset V} (hx : x ∈ U)
    (kept : A.avail ω b x) (h : x ∉ A.back ω b U) : ¬probed A.P (atIndex b x) ω :=
  fun e => h (mem_filter.mpr ⟨hx,kept,e⟩)

theorem back_sub {b : Bool} {U T : Finset V} (h : U ⊆ T) :
    A.back ω b U ⊆ A.back ω b T := filter_subset_filter _ h

end Round

end
end ABSS
