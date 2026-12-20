import Conjectures.PCFRound

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq C] {L : Finset C}
    {w : Equiv.Perm (C ⊕ V)} {c : C}

omit [Fintype V] [Fintype C] [DecidableEq C] in
@[simp] theorem liftSet_card (V : Type) (L : Finset C) : (liftSet V L).card = L.card :=
  card_map _

omit [Fintype V] [Fintype C] [DecidableEq C] in
@[simp] theorem mem_liftSet : (Sum.inl c : C ⊕ V) ∈ liftSet V L ↔ c ∈ L := by
  simp [liftSet]

omit [Fintype V] [Fintype C] [DecidableEq C] in
@[simp] theorem out_liftSet (x : V) : Sum.inr x ∉ liftSet V L := by
  simp [liftSet]

omit [DecidableEq C] in
theorem pick_lift (L : Finset C) (w : Equiv.Perm (C ⊕ V)) :
    pick (liftSet V L) w = (select L w).map Sum.inl := by
  unfold select
  cases e : pick (liftSet V L) w with
  | none => rfl
  | some v =>
    cases v with
    | inl y => rfl
    | inr x => exact False.elim (out_liftSet _ (pick_mem e))

omit [DecidableEq C] in
theorem select_some : select L w = some c ↔ pick (liftSet V L) w = some (Sum.inl c) := by
  rw [pick_lift]
  cases select L w <;> simp

omit [DecidableEq C] in
theorem select_mem (e : select L w = some c) : c ∈ L :=
  mem_liftSet.mp (pick_mem (select_some.mp e))

omit [DecidableEq C] in
theorem select_nonempty (h : L.Nonempty) (w : Equiv.Perm (C ⊕ V)) : select L w ≠ none := by
  intro e
  have z := pick_lift L w
  rw [e,Option.map_none] at z
  have := liftSet_card V L
  rw [pick_none.mp z,card_empty] at this
  exact (card_pos.mpr h).ne this

theorem select_prob (V : Type) [Fintype V] [DecidableEq V] (hc : c ∈ L) :
    prob (fun w : Equiv.Perm (C ⊕ V) => select L w = some c) = (L.card:ℝ)⁻¹ := by
  simp only [select_some,pick_prob (mem_liftSet.mpr hc),liftSet_card]

end
end PCF
