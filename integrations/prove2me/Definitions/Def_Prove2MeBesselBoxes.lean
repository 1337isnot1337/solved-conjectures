import Mathlib

open scoped Classical
open Filter Topology

namespace Prove2MeBesselBoxes

noncomputable def box (j : ℕ) : Polynomial ℕ :=
  ∑ i ∈ Finset.range j, Polynomial.X ^ i

def valid (A : Multiset ℕ) : Prop := ∀ a ∈ A, 0 < a

def recurrence (P : Multiset ℕ → Polynomial ℕ) : Prop :=
  P 0 = 1 ∧ ∀ A : Multiset ℕ, valid A → A ≠ 0 →
    P A = ∑ a ∈ A.toFinset, P (A.erase a) *
      ∏ h ∈ Finset.Icc 1 (a-1), box (A.sum-h)

end Prove2MeBesselBoxes
