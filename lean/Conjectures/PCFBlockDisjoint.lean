import Conjectures.PCFBlockMaximal

/-! Assign every uncovered rigid vertex to one intersecting core.
The appended sets are disjoint from each other and every core. -/

namespace PCF
open Finset
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]

variable {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {a : ℝ} {x y z : V}

theorem Centers.assign [Fintype V] {I : Finset V} (h : Centers N A Q a I) :
    ∃ E : V → Finset V,
      (∀ i ∈ I, Disjoint (core N A Q a i) (E i)) ∧
      (∀ i ∈ I, ∀ z ∈ E i, ¬ Disjoint (core N A Q a i) (core N A Q a z)) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        Disjoint (core N A Q a i ∪ E i) (core N A Q a j ∪ E j)) ∧
      (∀ z, Rigid N A Q a z → ∃ i ∈ I, z ∈ core N A Q a i ∪ E i) := by
  classical
  let f (z : V) (hz : Rigid N A Q a z) := (h.meet z hz).choose
  let E (i : V) := univ.filter fun z =>
    (∀ j ∈ I, z ∉ core N A Q a j) ∧ ∃ hz : Rigid N A Q a z, f z hz = i
  have away (i : V) (hi : i ∈ I) (j : V) : Disjoint (core N A Q a i) (E j) :=
    disjoint_left.mpr fun z hz he => (mem_filter.mp he).2.1 i hi hz
  refine ⟨E,fun i hi => away i hi i,?_,?_,?_⟩
  · intro i _ z hz
    obtain ⟨hr,eq⟩ := (mem_filter.mp hz).2.2
    rw [← eq]
    exact (h.meet z hr).choose_spec.2
  · intro i hi j hj hne
    refine disjoint_left.mpr fun z hz hz' => ?_
    rcases mem_union.mp hz with hc|he <;> rcases mem_union.mp hz' with hc'|he'
    · exact disjoint_left.mp (h.disjoint i hi j hj hne) hc hc'
    · exact disjoint_left.mp (away i hi j) hc he'
    · exact disjoint_left.mp (away j hj i) hc' he
    obtain ⟨hr,rfl⟩ := (mem_filter.mp he).2.2
    obtain ⟨hr',eq⟩ := (mem_filter.mp he').2.2
    exact hne eq
  intro z hz
  by_cases hc : ∃ i ∈ I, z ∈ core N A Q a i
  · obtain ⟨i,hi,he⟩ := hc
    exact ⟨i,hi,mem_union_left _ he⟩
  push Not at hc
  exact ⟨f z hz,(h.meet z hz).choose_spec.1,
    mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hc,hz,rfl⟩)⟩

end
end PCF
