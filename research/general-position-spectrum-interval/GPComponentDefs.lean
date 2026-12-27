import GPTwinPath
import GPSinkGlueDefs

/-!
# Selecting an attachment costs a vertex in a clique

Loss records a geodesic d,a,p forced if the attachment p is selected
along with a largest general position set in the designated piece.
-/

namespace GPInterval.Rank.Pair
open Finset
open scoped Classical

variable {V : Type*}

def Mixed (U : Arcs V) (p : V) (X : Finset V) : Prop :=
  (∃ a ∈ X, U a p) ∧ (∃ d ∈ X, ¬ U d p)

def Loss (U D : Arcs V) (p : V) (X : Finset V) : Prop :=
  ∀ T ⊆ X, General (restricted D X) T → T.card = scoreOn D X →
    ∃ d ∈ T, ∃ a ∈ T, ¬ U d p ∧ U a p ∧ D d a

/-- Two distinct cliques can be assigned to the respective attachments. -/
structure ComponentSplit [Fintype V] [DecidableEq V] (U : Arcs V) (X C F : Finset V)
    (p q : V) : Prop where
  cut : Gap.Boundary U X p q
  clX : Clique U X
  clC : Clique U C
  clF : Clique U F
  union : C ∪ F = ((univ \ X).erase p).erase q
  dis : Disjoint C F
  sep : ∀ c ∈ C, ∀ f ∈ F, ¬ U c f
  assign : ∃ P ∈ ({X,C,F} : Finset (Finset V)), ∃ Q ∈ ({X,C,F} : Finset (Finset V)),
    P ≠ Q ∧ Mixed U p P ∧ Mixed U q Q

end GPInterval.Rank.Pair
