import Mathlib

namespace Prove2MeGridTreeTreewidth

def Decomposition {V : Type} {q : ℕ} (G : SimpleGraph V) (T : SimpleGraph (Fin q))
    (B : Fin q → Finset V) : Prop :=
  T.IsTree ∧
  (∀ v : V, (T.induce {i | v ∈ B i}).Connected) ∧
  ∀ x y, G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i

def TreeWidthLE {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (q : ℕ) (T : SimpleGraph (Fin q)) (B : Fin q → Finset V),
    Decomposition G T B ∧ ∀ i, (B i).card ≤ k + 1

abbrev Point (n : ℕ) := Fin 3 → Fin n

def UnitStep {n : ℕ} (i : Fin 3) (x y : Point n) : Prop :=
  Nat.dist (x i).val (y i).val = 1 ∧ ∀ j, j ≠ i → x j = y j

def Grid {n : ℕ} (G : SimpleGraph (Point n)) : Prop :=
  (∀ i x y, UnitStep i x y → G.Adj x y) ∧
  ∀ i j x y z w, i ≠ j → UnitStep i x y → UnitStep j x z →
    UnitStep j y w → UnitStep i z w → G.Adj x w ∨ G.Adj y z

end Prove2MeGridTreeTreewidth
