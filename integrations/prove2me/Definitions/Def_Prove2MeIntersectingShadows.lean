import Mathlib

namespace Prove2MeIntersectingShadows

noncomputable section

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def Uniform {n : ℕ} (k : ℕ) (A : Family n) : Prop :=
  ∀ X ∈ A, X.card = k

def Meets {n : ℕ} (t : ℕ) (A : Family n) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ A, t ≤ (X ∩ Y).card

def shadow {n : ℕ} (j : ℕ) (A : Family n) : Family n :=
  A.biUnion fun X => X.powersetCard (X.card - j)

def ratio (t j w : ℕ) : ℝ :=
  ((t+2*w).choose (t+w-j) : ℝ) / (t+2*w).choose (t+w)

def score {n : ℕ} (j : ℕ) (g : ℝ) (A : Family n) : ℝ :=
  g * A.card - (shadow j A).card

open scoped Classical in
def bad (n k t j : ℕ) (g : ℝ) : ℕ :=
  (Finset.univ.filter fun A : Family n => Uniform k A ∧ Meets t A ∧ 0 < score j g A).sup
    Finset.card

def Candidates (t j d m : ℕ) (g : ℝ) : Set ℝ :=
  {x | x = m.choose d ∨ ∃ (A B : Family m) (l : ℕ),
    A.Nonempty ∧ B.Nonempty ∧ Uniform d A ∧ t ≤ l ∧ l < d ∧ Uniform l B ∧
    Meets t (A ∪ B) ∧ 0 < score j g A ∧ score j g B < 0 ∧
    x = A.card + score j g A / (((shadow j B).card : ℝ) / B.card - g)}

end

end Prove2MeIntersectingShadows
