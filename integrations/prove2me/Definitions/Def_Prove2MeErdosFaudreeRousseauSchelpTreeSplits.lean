import Mathlib

namespace Prove2MeErdosFaudreeRousseauSchelpTreeSplits

def HasSplit {n : ℕ} (G : SimpleGraph (Fin n)) (h s : ℕ) : Prop :=
  ∃ A B : Finset (Fin n), Disjoint A B ∧ A.card = s ∧ A.card + B.card + h = n ∧
    ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y

def missingSizes {n : ℕ} (G : SimpleGraph (Fin n)) (h : ℕ) : Set ℕ :=
  {s | s + h ≤ n ∧ ¬ HasSplit G h s}

def HasGap {n : ℕ} (G : SimpleGraph (Fin n)) (h w a : ℕ) : Prop :=
  1 ≤ w ∧ Set.Ico a (a + w) ⊆ missingSizes G h

def gapOrders (h w : ℕ) : Set ℕ :=
  {n | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ ∃ a : ℕ, HasGap T h w a}

end Prove2MeErdosFaudreeRousseauSchelpTreeSplits
