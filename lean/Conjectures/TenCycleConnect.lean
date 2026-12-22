import Conjectures.TenCycleDefs

/-! Two disjoint lines admit at most r² possible connectors. The
two points chosen on a connector are distinct and determine it by
linearity. This counts candidates before sampling. -/

namespace DukeErdosRodlTenCycles.Sample

open Finset
open scoped Classical
noncomputable section

variable {Λ P : Type} [Fintype Λ]

variable {pts : Λ → Finset P} {r : ℕ}

theorem connectors_card (LH : LineHyp pts r) {L L' : Λ} (hd : ¬ Meets pts L L') :
    (connectors pts L L').card ≤ r^2 := by
  let S := connectors pts L L'
  have ex (R : S) : ∃ a b, a ∈ pts L ∧ b ∈ pts L' ∧ a ∈ pts R ∧ b ∈ pts R := by
    obtain ⟨⟨a,ha,hl⟩,⟨b,hb,hl'⟩⟩ := mem_connectors.mp R.property
    exact ⟨a,b,hl,hl',ha,hb⟩
  choose a b he using ex
  let f : S → ↥(pts L ×ˢ pts L') :=
    fun R => ⟨(a R,b R), mem_product.mpr ⟨(he R).1,(he R).2.1⟩⟩
  have inj : Function.Injective f := by
    intro R Q eq
    have ea : a R = a Q := congrArg (fun x => x.val.1) eq
    have eb : b R = b Q := congrArg (fun x => x.val.2) eq
    obtain ⟨ha,hb,hr,hr'⟩ := he R
    obtain ⟨_,_,hq,hq'⟩ := he Q
    rw [← ea] at hq
    rw [← eb] at hq'
    have ne : a R ≠ b R := fun h => hd ⟨a R,ha,h.symm ▸ hb⟩
    exact Subtype.ext (LH.linear R Q (a R) (b R) ne hr hr' hq hq')
  simpa only [card_product, LH.card, sq, S] using card_le_card_of_injective inj

theorem connectors_selected [DecidableEq Λ] (pts : Λ → Finset P) (L L' : Λ)
    (ω : Λ → Bool) :
    connectors pts L L' ∩ selected ω =
      (selected ω).filter fun R => Meets pts R L ∧ Meets pts R L' := by
  ext R
  rw [mem_inter,mem_connectors,mem_filter,and_comm]

end
end DukeErdosRodlTenCycles.Sample
