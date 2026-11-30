import Mathlib

namespace Prove2MeAverageDegreeOccupancy

def TriangleFree {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a

noncomputable def avgDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) / Fintype.card V

noncomputable def independentSets {V : Type} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.powerset.filter
    (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)

noncomputable def occupancy {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℝ) : ℝ :=
  let sets := independentSets G
  (∑ S ∈ sets, (S.card : ℝ) * t^S.card) / (∑ S ∈ sets, t^S.card) / Fintype.card V

noncomputable def W (x : ℝ) : ℝ :=
  sSup {w : ℝ | 0 ≤ w ∧ w * Real.exp w = x}

end Prove2MeAverageDegreeOccupancy
