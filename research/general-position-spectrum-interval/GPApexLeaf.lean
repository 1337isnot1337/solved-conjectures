import GPApexLeafClose
import GPApexLeafTwo

/-!
# The exact interval after adjoining a leaf to a graph with a Hamilton path

All scores from three to the transitive capacity occur. The score two
occurs precisely when a Hamilton path can include the leaf. The
score-two criterion applies to any finite simple graph with a leaf.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V]

/-- In a finite simple graph with a leaf, score two is attainable exactly
when the whole graph has a Hamilton path. -/
theorem leaf_two_iff (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (z c : V) (zc : U z c) (leaf : ∀ v, U z v → v = c) :
    (∃ D, Orients U D ∧ score D = 2) ↔ HasPath U univ := by
  constructor
  · rintro ⟨_,o,eq⟩
    exact leaf_two_path sym o eq.le zc leaf
  intro path
  have ne : z ≠ c := fun h => loopless _ (h ▸ zc)
  have size : 2 ≤ Fintype.card V := Nat.succ_le_iff.mpr
    (Fintype.one_lt_card_iff.mpr ⟨z,c,ne⟩)
  exact (Track.traceable_no_consecutive U sym loopless path size).2.1

variable [DecidableEq V]

/-- A spanning path after deleting the leaf suffices for every target
from three up to the maximum. -/
theorem omitted_leaf_band (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (z c : V) (zc : U z c) (leaf : ∀ v, U z v → v = c)
    (path : HasPath U (univ \ {z})) (t : ℕ) (lo : 3 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  by_contra bad
  have miss : Bip.Missing U t := fun D o eq => bad ⟨D,o,eq⟩
  obtain ⟨_,ord⟩ := path
  obtain ⟨_,_,_,_,_,ctx,_⟩ := Pair.Top.leaf_path sym loopless rfl ord zc lo hi miss
  exact Pair.Top.apex_leaf_contradiction ctx leaf

/-- The spectrum starts at two in the traceable case and three otherwise.
In both cases it ends at the maximum induced comparability order. -/
theorem omitted_leaf_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (z c : V) (zc : U z c) (leaf : ∀ v, U z v → v = c)
    (path : HasPath U (univ \ {z})) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔
      2 ≤ t ∧ t ≤ cap U univ ∧ (t = 2 → HasPath U univ) := by
  constructor
  · rintro ⟨D,o,rfl⟩
    have ne : z ≠ c := fun h => loopless _ (h ▸ zc)
    have gen : General D {z,c} := by
      intro u hu v hv w hw uv vw uw
      exact (card_le_two.not_gt (two_lt_card_iff.mpr ⟨u,v,w,hu,hv,hw,uv,uw,vw⟩)).elim
    obtain ⟨S,g,sz⟩ := score_max D
    exact ⟨(card_pair ne).symm.trans_le (score_bound D {z,c} gen),
      sz.symm.trans_le (cap_upper U D o univ S (subset_univ _) g),
      fun eq => leaf_two_path sym o eq.le zc leaf⟩
  rintro ⟨lo,hi,two⟩
  by_cases eq : t = 2
  · rw [eq]
    exact (leaf_two_iff U sym loopless z c zc leaf).mpr (two eq)
  exact omitted_leaf_band U sym loopless z c zc leaf path t (by omega) hi

/-- Adjoining a leaf at any vertex of a graph with a Hamilton path
preserves the interval property. -/
theorem omitted_leaf_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (z c : V) (zc : U z c) (leaf : ∀ v, U z v → v = c)
    (path : HasPath U (univ \ {z})) : Interval U := by
  intro D E od oe t dt te
  have spec := omitted_leaf_spectrum U sym loopless z c zc leaf path
  obtain ⟨lo,_,two⟩ := (spec _).mp ⟨D,od,rfl⟩
  have hi := ((spec _).mp ⟨E,oe,rfl⟩).2.1
  exact (spec t).mpr ⟨lo.trans dt,te.trans hi,fun _ => two (by omega)⟩

end GPInterval.Rank
