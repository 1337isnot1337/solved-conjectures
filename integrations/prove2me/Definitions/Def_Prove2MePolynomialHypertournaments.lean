import Mathlib

namespace Prove2MePolynomialHypertournaments

abbrev Ranks (n : ℕ) := Finset (Fin n) → Fin n → ℕ

def layered {n F : ℕ} (L : Fin n → Fin F → ℕ) : Prop :=
  (∀ i k, k.val * n < L i k ∧ L i k ≤ (k.val + 1) * n) ∧
    ∀ k, Function.Injective (fun i => L i k)

noncomputable def wins {n F : ℕ} (L : Fin n → Fin F → ℕ)
    (S : Finset (Fin n)) (i : ↥S) : ℕ :=
  {a : ↥S → Fin F | ∀ j : ↥S, j ≠ i → L j (a j) < L i (a i)}.ncard

def score {n : ℕ} (ρ : Ranks n) (S : Finset (Fin n)) (i : Fin n) : ℤ :=
  ((S.filter (fun j => ρ S j < ρ S i)).card : ℤ) -
    (S.filter (fun j => ρ S i < ρ S j)).card

end Prove2MePolynomialHypertournaments
