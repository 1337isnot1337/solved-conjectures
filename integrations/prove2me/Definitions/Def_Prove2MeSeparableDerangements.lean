import Mathlib

namespace Prove2MeSeparableDerangements

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def Contains {n k : ℕ} (π : Perm n) (pattern : Fin k → ℕ) : Prop :=
  ∃ pos : Fin k ↪o Fin n, ∀ i j, π (pos i) < π (pos j) ↔ pattern i < pattern j


def Separable {n : ℕ} (π : Perm n) : Prop :=
  ¬ Contains π ![2,4,1,3] ∧ ¬ Contains π ![3,1,4,2]

noncomputable def proportion (n : ℕ) : ℝ := by
  classical
  let sep := (Finset.univ : Finset (Perm n)).filter Separable
  exact ((sep.filter (fun π => ∀ i, π i ≠ i)).card : ℝ) / sep.card

end Prove2MeSeparableDerangements
