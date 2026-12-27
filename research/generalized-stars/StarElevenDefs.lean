import StarTen

/-!
# Four-clique families at maximum vertex degree eleven

For an arbitrary family of four-cliques we retain only the host triples
used by its members. The family need not contain every resulting clique.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A]

/-- The host consists exactly of the triples used by the four-sets. -/
structure Setup (E H : Finset (Finset A)) (V : Finset A) : Prop where
  uniform : Uniform E 4
  inside : ∀ F ∈ E, F ⊆ V
  shadow : H = E.biUnion (powersetCard 3)
  degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 11

/-- A six-set whose deletion costs at most fifteen members. -/
def Removable (E : Finset (Finset A)) (V : Finset A) : Prop :=
  ∃ C ⊆ V, C.card = 6 ∧ (E.filter fun T => ¬ Disjoint T C).card ≤ 15

/-- Other vertices in the four-sets through x. -/
def nbr (E : Finset (Finset A)) (x : A) : Finset A :=
  (linkFamily E {x}).biUnion id

/-- Two complete five-sets sharing a triple in the host. -/
structure Group (H : Finset (Finset A)) (V L R : Finset A) : Prop where
  left : L ⊆ V
  right : R ⊆ V
  fiveL : L.card = 5
  fiveR : R.card = 5
  three : (L ∩ R).card = 3
  fullL : powersetCard 3 L ⊆ H
  fullR : powersetCard 3 R ⊆ H

end Stars.Eleven
