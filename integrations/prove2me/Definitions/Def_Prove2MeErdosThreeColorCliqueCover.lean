import Mathlib

namespace Prove2MeErdosThreeColorCliqueCover

-- Unordered pairs. Values on the diagonal are ignored.
abbrev ThreeColoring (n : ℕ) := Sym2 (Fin n) → Fin 3

-- A clique has its own color. An edge may occur in several cliques.
def IsMonochromaticCover {n : ℕ} (χ : ThreeColoring n) (C : Finset (Finset (Fin n))) : Prop :=
  (∀ K ∈ C, 2 ≤ K.card ∧ ∃ c : Fin 3,
    ∀ x ∈ K, ∀ y ∈ K, x ≠ y → χ s(x, y) = c) ∧
  ∀ x y : Fin n, x ≠ y → ∃ K ∈ C, x ∈ K ∧ y ∈ K

noncomputable def coverNumber {n : ℕ} (χ : ThreeColoring n) : ℕ :=
  sInf {k : ℕ | ∃ C, IsMonochromaticCover χ C ∧ C.card = k}

def partSize {n : ℕ} (p : Fin n → Fin 5) (i : Fin 5) : ℕ :=
  (Finset.univ.filter fun x => p x = i).card

-- σ 0 is green, σ 1 red, and σ 2 blue. The labels of the parts run around the red cycle.
def HasPentagonForm {n : ℕ} (χ : ThreeColoring n) : Prop :=
  ∃ (p : Fin n → Fin 5) (σ : Equiv.Perm (Fin 3)),
    Function.Surjective p ∧
    (∀ i j : Fin 5, partSize p i ≤ partSize p j + 1) ∧
    (∀ x y : Fin n, x ≠ y → p x = p y → χ s(x, y) = σ 0) ∧
    (∀ x y : Fin n, p x ≠ p y →
      χ s(x, y) = σ 0 ∨
      χ s(x, y) = (if (SimpleGraph.cycleGraph 5).Adj (p x) (p y) then σ 1 else σ 2)) ∧
    -- Between any two parts the green edges form a matching.
    (∀ x y z : Fin n, p x ≠ p y → p y = p z →
      χ s(x, y) = σ 0 → χ s(x, z) = σ 0 → y = z) ∧
    -- No green triangle has vertices in three different parts.
    ∀ x y z : Fin n, p x ≠ p y → p x ≠ p z → p y ≠ p z →
      χ s(x, y) = σ 0 → χ s(x, z) = σ 0 → χ s(y, z) ≠ σ 0

end Prove2MeErdosThreeColorCliqueCover
