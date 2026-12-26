import Mathlib

namespace Prove2MeGirthSix

def ForbiddenSubgraph {n : ℕ} {G : SimpleGraph (Fin n)} (H : G.Subgraph) : Prop :=
  H ≠ ⊤ ∧ H.verts.Nonempty ∧ ∀ v ∈ H.verts, 3 ≤ (H.neighborSet v).ncard

def InducedAdmissible {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  6 ≤ G.egirth ∧ ¬ ∃ H : G.Subgraph, H.IsInduced ∧ ForbiddenSubgraph H

def LiteralAdmissible {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  6 ≤ G.egirth ∧ ¬ ∃ H : G.Subgraph, ForbiddenSubgraph H

-- The two parts are points (false) and lines (true), indexed modulo seven.
def IsHeawood {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : (Bool × ZMod 7) ≃ Fin n,
    (∀ b i j, ¬ G.Adj (f (b, i)) (f (b, j))) ∧
    ∀ i j, G.Adj (f (false, i)) (f (true, j)) ↔ i - j ∈ ({0, 1, 3} : Set (ZMod 7))

end Prove2MeGirthSix
