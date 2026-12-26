import Mathlib

open scoped Topology

namespace Prove2MePachRazSolymosi

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Flexible {V : Type*} (G : SimpleGraph V) (p : V → Plane) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ q ∈ U,
    (∀ u v, G.Adj u v → dist (q u) (q v) = dist (p u) (p v)) ∧
    ∃ u v, u ≠ v ∧ dist (q u) (q v) ≠ dist (p u) (p v)

end Prove2MePachRazSolymosi
