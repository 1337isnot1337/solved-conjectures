import Conjectures.ABSSOuterShape
import Conjectures.PathPairMinimize

/-! The bounded minimum degree-parameter range uses the minimum-conflict exchange lemma. -/

namespace ABSS.Outer
open Finset
open scoped Classical
noncomputable section

open Real Filter Equiv

variable {V : Type} [Fintype V] [DecidableEq V]
open SimpleGraph

omit [DecidableEq V] in
theorem crude (F H : SimpleGraph V)
    (room : 2 + 2*F.maxDegree*H.maxDegree < Fintype.card V) :
    Packs F.Adj H.Adj := by
  obtain ⟨f,h⟩ := PathPair.Packing.pack F H room
  refine ⟨f,?_⟩
  intro x y xy e
  have m : s(x,y) ∈ F.edgeSet := xy
  have n : s(x,y) ∈ (PathPair.Packing.reindex H f).edgeSet :=
    (PathPair.Packing.reindex_adj H f x y).mpr e
  exact Set.disjoint_left.mp h m n

omit [Fintype V] [DecidableEq V] in
theorem swap {F H : SimpleGraph V} (packing : Packs H.Adj F.Adj) :
    Packs F.Adj H.Adj := by
  obtain ⟨f,good⟩ := packing
  refine ⟨f.symm,?_⟩
  intro x y a b
  exact good b (by simpa only [Equiv.apply_symm_apply] using a)

end
end ABSS.Outer
