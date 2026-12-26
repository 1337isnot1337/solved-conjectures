import Mathlib

namespace Prove2MeChungErdosGrahamUlamDecompositions

def graphsWithEdges (n m : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | Nat.card G.edgeSet = m}

def commonPieceCounts {n : ℕ} (F : Set (SimpleGraph (Fin n))) : Set ℕ :=
  {r | ∃ H : Fin r → SimpleGraph (Fin n),
    (∀ i, (H i).edgeSet.Nonempty) ∧
    ∀ G ∈ F, ∃ P : Fin r → SimpleGraph (Fin n),
      (⋃ i, (P i).edgeSet) = G.edgeSet ∧
      Pairwise (fun i j => Disjoint (P i).edgeSet (P j).edgeSet) ∧
      ∀ i, Nonempty (SimpleGraph.Iso (P i) (H i))}

def kGraphMinima (n k : ℕ) : Set ℕ :=
  {r | ∃ (m : ℕ) (F : Set (SimpleGraph (Fin n))),
    F ⊆ graphsWithEdges n m ∧ Nat.card F = k ∧ IsLeast (commonPieceCounts F) r}

def fullFamilyMinima (n : ℕ) : Set ℕ :=
  {r | ∃ m : ℕ, (graphsWithEdges n m).Nonempty ∧
    IsLeast (commonPieceCounts (graphsWithEdges n m)) r}

noncomputable def familyValue (n : ℕ) : ℕ :=
  ⌊(3 * (n : ℝ) - 1 - Real.sqrt ((n : ℝ) - 1)) / 4⌋₊

end Prove2MeChungErdosGrahamUlamDecompositions
