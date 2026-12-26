import GPAnticompleteCuts
import GPGeodesics

/-! # General position on either side of a cut vertex -/

namespace GPInterval.Rank
open Finset

variable {V : Type*}

/-- Only vertices in A can be selected. All walks are taken inside A. -/
noncomputable def scoreOn (D : Arcs V) (A : Finset V) : ℕ := by
  classical
  exact (A.powerset.filter (General (restricted D A))).sup Finset.card

theorem scoreOn_max (D : Arcs V) (A : Finset V) :
    ∃ S ⊆ A, General (restricted D A) S ∧ S.card = scoreOn D A := by
  classical
  have ne : (A.powerset.filter (General (restricted D A))).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [General]⟩⟩
  obtain ⟨S, hs, size⟩ := exists_mem_eq_sup _ ne card
  exact ⟨S, mem_powerset.mp (mem_filter.mp hs).1, (mem_filter.mp hs).2, size.symm⟩

theorem scoreOn_bound (D : Arcs V) (A S : Finset V) (sub : S ⊆ A)
    (h : General (restricted D A) S) : S.card ≤ scoreOn D A := by
  classical
  unfold scoreOn
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub, h⟩)

/-- Adjoin a sink z to the orientation induced by D on A. -/
def sideWithSink (U D : Arcs V) (A : Finset V) (z : V) : Arcs V :=
  fun x y => restricted D A x y ∨ x ∈ A ∧ y = z ∧ U x z

/-- A maximum set on this side can include z as one extra vertex. -/
def sinkBonus [DecidableEq V] (U D : Arcs V) (A : Finset V) (z : V) : Prop :=
  ∃ S ⊆ A, S.card = scoreOn D A ∧ General (sideWithSink U D A z) (insert z S)

end GPInterval.Rank
