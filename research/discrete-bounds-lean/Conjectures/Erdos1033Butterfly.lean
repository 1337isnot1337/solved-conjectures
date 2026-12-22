import Conjectures.Erdos1033Runs
import Conjectures.Erdos1033Circulant
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# A finite butterfly with specified block sizes

A, P, X and W are disjoint by construction. There are three complete
bipartite pieces, one matrix of consecutive runs, and one circulant.
-/

namespace Erdos1033
open scoped Classical
open Finset SimpleGraph

noncomputable section

abbrev Blocks (a p x w : ℕ) := Fin a ⊕ Fin p ⊕ Fin x ⊕ Fin w

variable {a p x w k d : ℕ}

/-- The two partial graphs use k columns per row and d neighbors on each side. -/
def linked (k d : ℕ) : Blocks a p x w → Blocks a p x w → Prop
  | .inl _, .inr (.inl _) => True
  | .inr (.inl _), .inl _ => True
  | .inl i, .inr (.inr (.inl j)) => inRun k i j
  | .inr (.inr (.inl j)), .inl i => inRun k i j
  | .inl _, .inr (.inr (.inr _)) => True
  | .inr (.inr (.inr _)), .inl _ => True
  | .inr (.inl _), .inr (.inr (.inl _)) => True
  | .inr (.inr (.inl _)), .inr (.inl _) => True
  | .inr (.inr (.inr i)), .inr (.inr (.inr j)) => circlePair d i j
  | _, _ => False

lemma linked_symm {u v : Blocks a p x w} (h : linked k d u v) : linked k d v u := by
  rcases u with i | i | i | i <;> rcases v with j | j | j | j <;> first
    | exact h
    | exact circlePair_symm h

lemma linked_irrefl (u : Blocks a p x w) : ¬ linked k d u u := by
  rcases u with i | i | i | i <;> first
    | exact id
    | exact circlePair_irrefl i

def butterfly (a p x w k d : ℕ) : SimpleGraph (Blocks a p x w) where
  Adj := linked k d
  symm := ⟨fun _ _ ↦ linked_symm⟩
  loopless := ⟨linked_irrefl⟩

/-- A count formula valid also when the graph is pulled back along a bijection. -/
lemma degree_count {V : Type} [Fintype V] (G : SimpleGraph V) (u : V) :
    G.degree u = ∑ v, if G.Adj u v then 1 else 0 := by
  rw [sum_boole, Nat.cast_id, ← G.card_neighborFinset_eq_degree u]
  congr 1
  ext
  simp

lemma degree_blocks (u : Blocks a p x w) (k d : ℕ) :
    (butterfly a p x w k d).degree u = ∑ v, if linked k d u v then 1 else 0 :=
  degree_count _ _

theorem degree_A (i : Fin a) (hk : k ≤ x) :
    (butterfly a p x w k d).degree (.inl i) = p + (k + w) := by
  rw [degree_blocks]
  simp [Fintype.sum_sum_type, linked]
  exact run_row hk i

theorem degree_P (i : Fin p) :
    (butterfly a p x w k d).degree (.inr (.inl i)) = a + x := by
  rw [degree_blocks]
  simp [Fintype.sum_sum_type, linked]

theorem degree_X (j : Fin x) :
    (butterfly a p x w k d).degree (.inr (.inr (.inl j))) =
      (∑ i : Fin a, if inRun k i j then 1 else 0) + p := by
  rw [degree_blocks]
  simp [Fintype.sum_sum_type, linked, -sum_boole]
  rfl

theorem degree_W (i : Fin w) (hd : 2*d < w) :
    (butterfly a p x w k d).degree (.inr (.inr (.inr i))) = a + 2*d := by
  rw [degree_blocks]
  simp [Fintype.sum_sum_type, linked]
  exact circle_degree hd i

lemma degree_pull {V U : Type} [Fintype V] [Fintype U] (G : SimpleGraph V) (e : U ≃ V) (u : U) :
    (G.comap e).degree u = G.degree (e u) := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (e.subtypeEquiv fun _ ↦ Iff.rfl)

end
end Erdos1033
