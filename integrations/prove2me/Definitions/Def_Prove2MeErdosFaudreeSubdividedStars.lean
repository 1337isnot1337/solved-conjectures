import Mathlib

namespace Prove2MeErdosFaudreeSubdividedStars

def HasMatching {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ f : (Fin t × Bool) ↪ V, ∀ i : Fin t, G.Adj (f (i, false)) (f (i, true))

def HasSubdividedStar {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ f : (Fin d ⊕ Bool) ↪ V,
    (∀ i : Fin d, G.Adj (f (Sum.inr false)) (f (Sum.inl i))) ∧
    ∃ j : Fin d, G.Adj (f (Sum.inl j)) (f (Sum.inr true))

def ArrowsMatchingStar {V : Type*} (F : SimpleGraph V) (d t : ℕ) : Prop :=
  ∀ R : SimpleGraph V, R ≤ F → HasMatching R t ∨ HasSubdividedStar (F \ R) d

end Prove2MeErdosFaudreeSubdividedStars
