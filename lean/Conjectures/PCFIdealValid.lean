import Conjectures.PCFIdealDefs

/-! At a fresh vertex at most one palette symbol per other member
has been used. Each assignment preserves injectivity in the group. -/

namespace PCF
open Finset Real
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D]

variable {M : System V D} {x y v : V} {c d : D} {f : V → Option D}

theorem System.room (M : System V D) (hv : f v = none) : (M.remaining f v).Nonempty := by
  by_contra bad
  have hit (c : D) (hc : c ∈ M.colors v) : ∃ y ∈ (M.group v).erase v, f y = some c := by
    by_contra! miss
    refine bad ⟨c,mem_remaining.mpr ⟨hc,?_⟩⟩
    intro y hy
    by_cases eq : y = v
    · simp [eq,hv]
    exact miss y (mem_erase.mpr ⟨eq,hy⟩)
  have sub : (M.colors v).image (fun c => some c) ⊆ ((M.group v).erase v).image f := by
    intro _ hm
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr (hit c hc)
  have le := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective (f:=@Option.some D) _ (fun _ _ h => Option.some.inj h)] at le
  exact (card_erase_lt_of_mem (M.member v)).not_ge ((M.size v).trans le)

variable [Fintype D]

theorem System.Valid.insert (h : M.Valid f) (ω : V → Equiv.Perm D) (v : V) :
    M.Valid (M.insert ω f v) := by
  constructor
  · intro z c e
    by_cases eq : z = v
    · subst z
      rw [System.insert,Function.update_self] at e
      exact (mem_remaining.mp (pick_mem e)).1
    exact h.listed z c (by simpa [System.insert,eq] using e)
  intro z y hy c ez ey
  by_cases eq : z = v
  · subst z
    rw [System.insert,Function.update_self] at ez
    by_contra ne
    exact (mem_remaining.mp (pick_mem ez)).2 y hy (by simpa [System.insert,ne] using ey)
  have hz : f z = some c := by simpa [System.insert,eq] using ez
  by_cases e : y = v
  · subst y
    rw [System.insert,Function.update_self] at ey
    exact ((mem_remaining.mp (pick_mem ey)).2 z (System.symm hy) hz).elim
  exact h.inj _ _ hy c hz (by simpa [System.insert,e] using ey)

end
end PCF
