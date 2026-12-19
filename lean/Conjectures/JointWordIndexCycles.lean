import Conjectures.JointWordCycleSlots

/-! The distribution of the slot containing a uniform label is its
mass. This also identifies the residue and the relation on labels. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {P J G : Type} {k m N : ℕ}

theorem index_cycles (W : Perm (Fin (N+1))) :
    ∃ π : Fin (N+1) → ℕ,
      (∀ i j, W.SameCycle i j ↔ π i = π j) ∧
      (∀ i, rankedCycles N W (π i) = localMass W i) ∧
      ∀ a, fraction (fun i => π i = a) = rankedCycles N W a := by
  obtain ⟨e,he⟩ := cycle_slots W
  have get (i) : ∃ j : ↥(firstLetters W), W.SameCycle i j := by
    obtain ⟨j,hj,h,_⟩ := long_cycle_representative W i (le_refl _)
    exact ⟨⟨j,hj⟩,h⟩
  choose rep hr using get
  let π := fun i => (e (rep i)).val
  have rel (i j) : W.SameCycle i j ↔ π i = π j := by
    constructor
    · intro hij
      have hs := (hr i).symm.trans (hij.trans (hr j))
      have eq : rep i = rep j := Subtype.ext (le_antisymm
        ((mem_filter.mp (rep i).property).2 _ hs) ((mem_filter.mp (rep j).property).2 _ hs.symm))
      exact congrArg (fun v => (e v).val) eq
    · intro hij
      have eq : rep i = rep j := e.injective (Subtype.ext hij)
      have h := hr i
      rw [eq] at h
      exact h.trans (hr j).symm
  refine ⟨π,rel,fun i => (he _).trans (mass_within (hr i)).symm,?_⟩
  intro a
  by_cases ha : a ∈ range (firstLetters W).card
  · obtain ⟨j,hj⟩ := e.surjective ⟨a,ha⟩
    have eq : (fun i => π i = a) = W.SameCycle j := by
      funext i
      apply propext
      have hj' : π j = a := by
        have hrep : rep j = j := Subtype.ext (le_antisymm
          ((mem_filter.mp (rep j).property).2 _ (hr j).symm)
          ((mem_filter.mp j.property).2 _ (hr j)))
        simp [π,hrep,hj]
      rw [rel,hj',eq_comm]
    have hh := he j
    rw [hj] at hh
    rw [eq,cycle_fraction]
    exact hh.symm
  · have eq : (fun i => π i = a) = fun _ => False :=
      funext fun i => propext ⟨fun h => ha (h ▸ (e (rep i)).property),False.elim⟩
    rw [eq,ranked_zero W (not_lt.mp (mt mem_range.mpr ha)),← mean_event]
    simp [uniformMean]


end
end FerayNonpower.Joint
