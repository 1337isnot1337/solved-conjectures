import Mathlib

namespace Prove2MeStarEdgeMatchingThreshold

-- Rows and columns are separate parts. A missing edge has entry none.
abbrev EdgeTable (n t : ℕ) := Fin n → Fin n → Option (Fin t)

-- The first and last row may coincide, which includes four-cycles.
def NoAlternation {n t : ℕ} (f : EdgeTable n t) : Prop :=
  ∀ (x₀ x₁ x₂ y₀ y₁ : Fin n) (a b : Fin t), a ≠ b →
    f x₀ y₀ = some a → f x₁ y₀ = some b → f x₁ y₁ = some a → f x₂ y₁ ≠ some b

def AColoring (n t : ℕ) (f : EdgeTable n t) : Prop :=
  (∀ (x y z : Fin n) (a : Fin t), f x y = some a → f x z = some a → y = z) ∧
  (∀ (x y z : Fin n) (a : Fin t), f x y = some a → f z y = some a → x = z) ∧
  NoAlternation f ∧ NoAlternation (fun y x => f x y)

def Square {n t : ℕ} (f : EdgeTable n t) (x x' y y' : Fin n) (a b c d : Fin t) : Prop :=
  x ≠ x' ∧ y ≠ y' ∧ f x y = some a ∧ f x' y = some b ∧
    f x' y' = some c ∧ f x y' = some d

def CColoring (n t : ℕ) (f : EdgeTable n t) : Prop :=
  AColoring n t f ∧ ∀ x x' y y' a b c d, Square f x x' y y' a b c d →
    ({a, b, c, d} : Finset (Fin t)).card = 4

def SquareFreeStar (n t : ℕ) (f : EdgeTable n t) : Prop :=
  AColoring n t f ∧ ∀ x x' y y' a b c d, ¬ Square f x x' y y' a b c d

def fractions (P : ∀ n t : ℕ, EdgeTable n t → Prop) (t : ℕ) : Set ℚ :=
  {q : ℚ | ∃ n r : ℕ, 0 < n ∧ 0 < r ∧ q = (r : ℚ) / n ∧
    ∃ f : EdgeTable n t, P n t f ∧ ∀ a : Fin t,
      (Finset.univ.filter (fun e : Fin n × Fin n => f e.1 e.2 = some a)).card = r}

def unboundedFractions (P : ∀ n t : ℕ, EdgeTable n t → Prop) : Set ℚ :=
  {q : ℚ | ∀ k : ℕ, ∃ t : ℕ, k < t ∧ q ∈ fractions P t}

def optimum (t : ℕ) : ℚ :=
  let s : ℚ := ↑(t / 3 : ℕ)
  if t % 3 = 2 then 3 * (s + 1) * (2 * s + 1) / (3 * s + 2) ^ 2
  else (2 * s + 1) / (3 * s + 1)

end Prove2MeStarEdgeMatchingThreshold
