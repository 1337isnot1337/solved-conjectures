import Conjectures.PCFReach

/-! Overlap of two sets of input coordinates can be detected by
walking twice the radius from just one of the tests. -/

namespace PCF
open Finset

variable {V : Type} [DecidableEq V] {N : V → Finset V} {B : Finset (Finset V)}
  {S U : Finset V}

theorem reach_near (N : V → Finset V) (B : Finset (Finset V)) (r : ℕ) (S : Finset V) :
    reach N B r (near N B S) = near N B (reach N B r S) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [reach,ih,reach]

theorem near_overlap (simple : Simple N) (h : ¬ Disjoint S (near N B U)) :
    ¬ Disjoint (near N B S) U := by
  obtain ⟨x,hx,hu⟩ := not_disjoint_iff.mp h
  apply not_disjoint_iff.mpr
  rcases mem_union.mp hu with hu|hu
  · rcases mem_union.mp hu with hu|hu
    · exact ⟨x,subset_near N B S hx,hu⟩
    · obtain ⟨y,hy,he⟩ := mem_biUnion.mp hu
      exact ⟨y,mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨x,hx,simple.symm he⟩)),hy⟩
  · obtain ⟨y,hy,he⟩ := mem_biUnion.mp hu
    obtain ⟨D,hd,hxd⟩ := mem_biUnion.mp he
    obtain ⟨hb,hyd⟩ := mem_filter.mp hd
    exact ⟨y,mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr
      ⟨D,mem_filter.mpr ⟨hb,hxd⟩,hyd⟩⟩),hy⟩

theorem reach_overlap (simple : Simple N) {r : ℕ} (h : ¬ Disjoint S (reach N B r U)) :
    ¬ Disjoint (reach N B r S) U := by
  induction r generalizing S with
  | zero => exact h
  | succ r ih =>
    rw [reach,← reach_near]
    exact ih (near_overlap simple h)

def dependencies (N : V → Finset V) (B T : Finset (Finset V)) (r : ℕ) (S : T) : Finset T :=
  univ.filter fun U => ¬ Disjoint (reach N B r S) (reach N B r U)

theorem dependency_incidence (simple : Simple N) (B T : Finset (Finset V))
    (r : ℕ) (S : T) {U : T} (h : U ∈ dependencies N B T r S) :
    U.val ∈ (reach N B r (reach N B r S)).biUnion (incidence T) := by
  obtain ⟨x,hx,hU⟩ := not_disjoint_iff.mp (reach_overlap simple (mem_filter.mp h).2)
  exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨U.property,hU⟩⟩

end PCF
