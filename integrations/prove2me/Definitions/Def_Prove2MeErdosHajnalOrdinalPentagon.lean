import Mathlib

namespace Prove2MeErdosHajnalOrdinalPentagon

noncomputable def targetOrdinal : Ordinal.{0} :=
  Ordinal.omega 1 ^ (Ordinal.omega0 + 1)

abbrev Vertex := {i : Ordinal.{0} // i < targetOrdinal}

def HasFullIndependentSet (G : SimpleGraph Vertex) : Prop :=
  ∃ f : Vertex → Vertex, StrictMono f ∧
    ∀ i j : Vertex, ¬ G.Adj (f i) (f j)

def FinitelyColorableRadiusThreeBall (G : SimpleGraph Vertex) (v : Vertex) : Prop :=
  ∃ n : ℕ, (G.induce {w : Vertex | G.edist v w ≤ 3}).Colorable n

def HasCycleOfLength (G : SimpleGraph Vertex) (m : ℕ) : Prop :=
  ∃ v : Vertex, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = m

end Prove2MeErdosHajnalOrdinalPentagon
