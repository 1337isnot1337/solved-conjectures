import StarVertexCliques

/-!
# Clique components for larger vertex degree bounds

When large intersecting cliques must overlap in more than half their
points, intersection is transitive. We can then describe a component
by a single representative and record its vertices as a finite union.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A]

/-- Members of E meeting X. -/
def touching (E : Finset (Finset A)) (X : Finset A) : Finset (Finset A) :=
  E.filter fun Y => ¬ Disjoint X Y

/-- All vertices used by members meeting X. -/
def zone (E : Finset (Finset A)) (X : Finset A) : Finset A :=
  (touching E X).biUnion id

/-- Missing host edges of size s inside V. -/
def missingInside (H : Finset (Finset A)) (V : Finset A) (s : ℕ) : Finset (Finset A) :=
  powersetCard s V \ H

/-- Degree at an old point of a complete k-set when a new point completes
one extra r-clique. The host has uniformity j+1. -/
def extraCliqueCost (k r j : ℕ) : ℕ :=
  (k-1).choose j + (r-2).choose (j-1)

end Stars
