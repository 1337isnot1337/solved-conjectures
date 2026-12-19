import Mathlib

namespace FtzGamma

open Polynomial

/-- `π` contains the pattern 123: three positions `i < j < k` with `π i < π j < π k`. -/
def Contains123 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j k : Fin n, i < j ∧ j < k ∧ π i < π j ∧ π j < π k

/-- Number of excedances: positions `i` with `i < π i`. -/
def exc {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => i < π i)).card

open Classical in
/-- Excedance polynomial of the 123-avoiding derangements of `[n]`. -/
noncomputable def G (n : ℕ) : ℤ[X] :=
  ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => (∀ i, π i ≠ i) ∧ ¬ Contains123 π),
    (X : ℤ[X]) ^ exc π

/-- Conjecture 5.11 of Fu–Tang–Han–Zeng: `G n` is γ-positive, and for even `n ≥ 2` the central
coefficient is positive (equivalently `(-1)^(n/2) G_n(-1) > 0`). -/
def Conjecture : Prop :=
  ∀ n : ℕ, ∃ γ : ℕ → ℕ,
    G n = ∑ j ∈ Finset.range (n / 2 + 1), (γ j : ℤ[X]) * X ^ j * (1 + X) ^ (n - 2 * j) ∧
    (Even n → 2 ≤ n → 0 < γ (n / 2))

end FtzGamma
