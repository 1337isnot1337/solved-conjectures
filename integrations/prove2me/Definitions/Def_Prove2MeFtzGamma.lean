/- Adapted from Yassine Smara (Krabs-dev), https://github.com/Krabs-dev/ftz123-gamma-lean.
   Licensed under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
   Changes: platform namespace and removal of documentation comments. -/
import Mathlib

namespace Prove2MeFtzGamma

open Polynomial

def Contains123 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j k : Fin n, i < j ∧ j < k ∧ π i < π j ∧ π j < π k

def exc {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => i < π i)).card

open Classical in

noncomputable def G (n : ℕ) : ℤ[X] :=
  ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => (∀ i, π i ≠ i) ∧ ¬ Contains123 π),
    (X : ℤ[X]) ^ exc π

def Conjecture : Prop :=
  ∀ n : ℕ, ∃ γ : ℕ → ℕ,
    G n = ∑ j ∈ Finset.range (n / 2 + 1), (γ j : ℤ[X]) * X ^ j * (1 + X) ^ (n - 2 * j) ∧
    (Even n → 2 ≤ n → 0 < γ (n / 2))

end Prove2MeFtzGamma
