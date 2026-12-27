import Mathlib

namespace Prove2MeNguyenSplitting

def PureBetween {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) : Prop :=
  (∀ u ∈ A, ∀ v ∈ B, G.Adj u v) ∨ (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)

def HasPureBlockade {n : ℕ} (G : SimpleGraph (Fin n)) (ℓ : ℕ) (w : ℝ) : Prop :=
  ∃ k : ℕ, ℓ ≤ k ∧ ∃ B : Fin k → Finset (Fin n),
    (∀ i, (B i).Nonempty ∧ w ≤ ((B i).card : ℝ)) ∧
    ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ PureBetween G (B i) (B j)

def DirectedFour {n : ℕ} (G : SimpleGraph (Fin n)) (Y X : Finset (Fin n)) : Prop :=
  ∃ a ∈ Y, ∃ b ∈ X, ∃ c ∈ X, ∃ d ∈ X,
    [a, b, c, d].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
    ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d

def FourSplittable {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : ℝ) : Prop :=
  ∀ X Y : Finset (Fin n), X ∪ Y = S → Disjoint X Y →
    x * (S.card : ℝ) ≤ (X.card : ℝ) → Y.Nonempty → DirectedFour G Y X

end Prove2MeNguyenSplitting
