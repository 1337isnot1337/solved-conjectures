import StarSevenOverlap

/-!
# The two possible remainders for optimal four-cliques at degree seven

Partition off disjoint complete five-sets. The remaining cliques are
either all four-sets of at most four points, or six four-sets on nine
points obtained by adjoining one of three leaves to either of two
disjoint triples.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A]

/-- Four-cliques of E at one point. -/
def sevenAt (E : Finset (Finset A)) (x : A) : Finset (Finset A) :=
  E.filter ({x} ⊆ ·)

/-- Vertices of clique degree three in V. -/
def sevenHigh (V : Finset A) (E : Finset (Finset A)) : Finset A :=
  V.filter (fun x => linkDegree E {x} = 3)

/-- Groups of three cliques at a point, counted once per distinct group. -/
def sevenGroups (V : Finset A) (E : Finset (Finset A)) : Finset (Finset (Finset A)) :=
  (sevenHigh V E).image (sevenAt E)

/-- Vertices of clique degree three with a specified group of cliques. -/
def sevenCore (V : Finset A) (E G : Finset (Finset A)) : Finset A :=
  (sevenHigh V E).filter (fun x => sevenAt E x = G)

/-- The exceptional clique family on nine points. -/
def SevenNine (V : Finset A) (E : Finset (Finset A)) : Prop :=
  ∃ P Q L : Finset A, P.card = 3 ∧ Q.card = 3 ∧ L.card = 3 ∧
    Disjoint P Q ∧ Disjoint P L ∧ Disjoint Q L ∧ V = P ∪ Q ∪ L ∧
      E = L.image (fun x => insert x P) ∪ L.image (fun x => insert x Q)

/-- Starting from either allowed remainder, adjoin any number of complete
five-sets on fresh vertices. The elements of E are the resulting four-sets. -/
inductive SevenPattern : Finset A → Finset (Finset A) → Prop
  | small {V : Finset A} (size : V.card < 5) : SevenPattern V (V.powersetCard 4)
  | nine {V : Finset A} {E : Finset (Finset A)} (special : SevenNine V E) : SevenPattern V E
  | add {X V : Finset A} {E : Finset (Finset A)}
      (size : X.card = 5) (apart : Disjoint X V) (rest : SevenPattern V E) :
      SevenPattern (X ∪ V) (X.powersetCard 4 ∪ E)

variable {V : Finset A} {E : Finset (Finset A)}

/-- Each group consists of three members of E. -/
theorem seven_group_data {G : Finset (Finset A)} (g : G ∈ sevenGroups V E) :
    G ⊆ E ∧ G.card = 3 := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp g
  exact ⟨filter_subset _ _, (mem_filter.mp hx).2⟩

/-- Every member of the group contains its core. -/
theorem seven_core_subset {G : Finset (Finset A)} {F : Finset A} (f : F ∈ G) :
    sevenCore V E G ⊆ F := by
  intro x hx
  have h : F ∈ sevenAt E x := by rw [(mem_filter.mp hx).2]; exact f
  exact singleton_subset_iff.mp (mem_filter.mp h).2

end Stars
