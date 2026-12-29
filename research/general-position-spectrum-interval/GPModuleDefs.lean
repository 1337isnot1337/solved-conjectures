import GPHamilton
import GPApexLeafTwo
import GPInducedSide
import GPSinkGlueDefs

/-! # A module on one side of a cut -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A partition of the vertices with identical external neighbourhoods in B. -/
structure ModuleCut (U : Arcs V) (A B : Finset V) : Prop where
  sym : ∀ u v, U u v ↔ U v u
  loopless : ∀ u, ¬ U u u
  cover : A ∪ B = univ
  dis : Disjoint A B
  hom : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, U a b ↔ U a c

/-- L and R are the endpoints of the left path. The first contact
with the right path is w. The right path runs from f to h. -/
structure ModuleOrder (U : Arcs V) (A B : Finset V) (r s : V → ℕ)
    (L R w f h : V) : Prop extends ModuleCut U A B where
  left : PathOrder U A r
  right : PathOrder U B s
  nontrace : ¬ HasPath U univ
  hL : L ∈ A
  hR : R ∈ A
  hw : w ∈ A
  hf : f ∈ B
  hh : h ∈ B
  rL : r L = 0
  rR : r R + 1 = A.card
  sf : s f = 0
  sh : s h + 1 = B.card
  big : 2 ≤ B.card
  contact : ∀ b ∈ B, U w b
  first : ∀ a ∈ A, ∀ b ∈ B, U a b → r w ≤ r a
  mid : r L < r w ∧ r w < r R
  missL : ∀ b ∈ B, ¬ U L b
  missR : ∀ b ∈ B, ¬ U R b

/-- The two path orders point forwards, their chords backwards, and
the only arc from B into A is h to w. -/
structure ModuleArc (U D : Arcs V) (A B : Finset V) (r s : V → ℕ)
    (L R w f h : V) : Prop extends ModuleOrder U A B r s L R w f h where
  o : Orients U D
  stepA : ∀ x ∈ A, ∀ y ∈ A, D x y → r y ≤ r x + 1
  stepB : ∀ x ∈ B, ∀ y ∈ B, D x y → s y ≤ s x + 1
  nextA : ∀ x ∈ A, ∀ y ∈ A, r x + 1 = r y → D x y
  nextB : ∀ x ∈ B, ∀ y ∈ B, s x + 1 = s y → D x y
  back : D h w
  only : ∀ b ∈ B, ∀ a ∈ A, D b a → b = h ∧ a = w

end GPInterval.Rank.Pair.Top

/-! ## General position with a prescribed sink -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V]

/-- The maximum number of vertices in A that can be selected together with
a prescribed sink z. The sink itself is excluded from the count when z ∉ A. -/
noncomputable def sinkScore (U D : Arcs V) (A : Finset V) (z : V) : ℕ := by
  classical
  exact (A.powerset.filter fun S => General (sideWithSink U D A z) (insert z S)).sup Finset.card

theorem sinkScore_max (U D : Arcs V) (A : Finset V) (z : V) :
    ∃ S ⊆ A, General (sideWithSink U D A z) (insert z S) ∧ S.card = sinkScore U D A z := by
  classical
  have ne : (A.powerset.filter fun S => General (sideWithSink U D A z) (insert z S)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [General]⟩⟩
  obtain ⟨S, hs, size⟩ := exists_mem_eq_sup _ ne card
  exact ⟨S, mem_powerset.mp (mem_filter.mp hs).1, (mem_filter.mp hs).2, size.symm⟩

theorem sinkScore_bound (U D : Arcs V) (A : Finset V) (z : V) (S : Finset V) (sub : S ⊆ A)
    (g : General (sideWithSink U D A z) (insert z S)) : S.card ≤ sinkScore U D A z := by
  classical
  unfold sinkScore
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub, g⟩)

end GPInterval.Rank.Pair.Top
