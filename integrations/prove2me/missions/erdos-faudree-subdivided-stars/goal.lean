import Definitions.Def_Prove2MeErdosFaudreeSubdividedStars

open Prove2MeErdosFaudreeSubdividedStars

theorem Prove2MeErdosFaudreeSubdividedStars.size_ramsey_minimum
    (d t : ℕ) (hd : 3 ≤ d) (ht : 1 ≤ t) :
    (∃ (n : ℕ) (F : SimpleGraph (Fin n)),
      ArrowsMatchingStar F d t ∧ Nat.card F.edgeSet = (d + 1) * t) ∧
    ∀ (V : Type*) (F : SimpleGraph V), Finite V → ArrowsMatchingStar F d t →
      (d + 1) * t ≤ Nat.card F.edgeSet := by sorry
