import StarFourLocal
import StarBeyondDefs

/-!
# Triples and cliques crossing the boundary of a block

A pair of distinct host triples in a four-clique determines that clique.
We count pairs of triples leaving a set at each vertex of the set.
-/

namespace Stars.Ten
open Finset

variable {A : Type*} [DecidableEq A]

/-- Host triples through x that leave the block C. -/
def outside (H : Finset (Finset A)) (C : Finset A) (x : A) :=
  H.filter fun T => x ∈ T ∧ ¬ T ⊆ C

/-- Members of E meeting the block C without lying in it. -/
def crossing (E : Finset (Finset A)) (C : Finset A) :=
  E.filter fun T => ¬ Disjoint T C ∧ ¬ T ⊆ C

end Stars.Ten
