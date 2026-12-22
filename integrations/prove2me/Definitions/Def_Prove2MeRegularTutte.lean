import Mathlib

open Filter
open scoped Classical Topology

namespace Prove2MeRegularTutte

noncomputable def components {n : ℕ} (S : Finset (Sym2 (Fin n))) : ℕ :=
  Nat.card (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).ConnectedComponent

noncomputable def tutteValue {n : ℕ} (G : SimpleGraph (Fin n)) (x y : ℝ) : ℝ :=
  ∑ A ∈ G.edgeFinset.powerset,
    (x-1)^(components A - components G.edgeFinset) * (y-1)^(A.card + components A - n)

noncomputable def shortFraction {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) : ℝ :=
  ((Finset.univ.filter fun x => ∃ w : G.Walk x x, w.IsCycle ∧ w.length ≤ L).card : ℝ) / n

end Prove2MeRegularTutte
