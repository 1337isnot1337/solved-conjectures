import Mathlib

namespace Prove2MeTranslativeStar

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def tileAt {d : ℕ} (K : Set (Space d)) (x : Space d) : Set (Space d) :=
  (fun u : Space d => u + x) '' K

def IsTranslativeTiling {d : ℕ} (K X : Set (Space d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
  (∀ z : Space d, ∃ x ∈ X, z ∈ tileAt K x) ∧
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (interior (tileAt K x)) (interior (tileAt K y))

def starVectors {d : ℕ} (K X : Set (Space d)) (x : Space d) : Set (Space d) :=
  {y ∈ X | (tileAt K x ∩ tileAt K y).Nonempty}

end Prove2MeTranslativeStar
