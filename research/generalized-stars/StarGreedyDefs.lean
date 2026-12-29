import StarExtraMax

/-!
# Two intersection statements for a greedy specification order

Rows are complements of F i in I. Neither of these hypotheses makes
any reference to the relation, degree sequence or obstruction.
-/

namespace Stars.Extras
open Finset

/-- Select rows with q further rows containing their intersection. -/
def GreedyRows (r : ℕ) : Prop :=
  ∀ (I X : Finset (Fin r)) (F : Fin r → Finset (Fin r)) (q d : ℕ),
    2*q+1 ≤ d → I.card+d+q ≤ X.card → ExtraRows I X F q d

/-- Select nested sets of indices with shifts d and d+g. -/
def GreedyNested (r : ℕ) : Prop :=
  ∀ (I X : Finset (Fin r)) (F : Fin r → Finset (Fin r)) (g d : ℕ),
    0 < g → g+1 ≤ d → I.card+d+g ≤ X.card →
    ∃ P ⊆ X, P.Nonempty ∧ (I \ P.biUnion F).card + d = P.card ∧
      ∃ Q ⊆ X, P ⊆ Q ∧ (I \ Q.biUnion F).card + (d+g) = Q.card

end Stars.Extras
