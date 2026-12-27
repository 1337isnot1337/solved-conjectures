import StarEqualLight

/-!
# The two triple families at a point

Triples through a point correspond to the pairs in its host link.
The opposite triples in the four-sets through the same point form
a disjoint family. We record equality in the incidence bounds on the
neighbours outside the common four-set.
-/

namespace Stars.Eleven.Light
open Finset

variable {A : Type*} [DecidableEq A]

/-- All triples contributed by the four-sets through a point. -/
def patch (E H : Finset (Finset A)) (x : A) :=
  H.filter ({x} ⊆ ·) ∪ linkFamily E {x}

/-- The two private neighbours account for ten incidences in the link
pairs and eleven in the opposite triples. -/
structure Tight (E H : Finset (Finset A)) (x : A) (W : Finset A) : Prop where
  sub : W ⊆ nbr E x
  four : W.card = 4
  six : (nbr E x).card = 6
  dx : linkDegree E {x} = 7
  ex : linkDegree H {x} = 11
  pairs : (∑ P ∈ linkFamily H {x}, (P ∩ (nbr E x \ W)).card) = 10
  triples : (∑ T ∈ linkFamily E {x}, (T ∩ (nbr E x \ W)).card) = 11

end Stars.Eleven.Light
