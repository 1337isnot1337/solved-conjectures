import Conjectures.ErdosNathansonSimultaneousOrders.Orders
import Conjectures.ErdosNathansonSimultaneousOrders.SparseFour
import Conjectures.ErdosNathansonSimultaneousOrders.PilatteSparse

/-!
# Minimal asymptotic bases at two consecutive orders (Erdős and Nathanson)

A formalization of `results/erdos-nathanson-simultaneous-orders`. The theorem there says that for
every `h ≥ 4` and `ε > 0` there is a set `A` of nonnegative integers satisfying
`Conclusions h ε A`: it contains `0`, has least order `h`, is a minimal asymptotic basis at the
orders `h` and `h + 1`, every nonempty finite deletion raises its least order to exactly `h + 2`,
the sums at orders `h` and `h + 2` can be taken with distinct summands, it is a Sidon set with
`O(X ^ (1 / (h - 1) + ε))` elements up to `X`, and `(h - 1) A` has lower density zero.

* `exists_basis_of_five_le` proves this for every `h ≥ 5`.
* `exists_basis_four_of_pilatte` and `exists_basis_of_pilatte` cover `h = 4`, assuming the
  hypothesis `PilatteEquidistribution`, which is Lemma 5.2 of Pilatte, arXiv 2303.09659v3. That
  published lemma is not proved here.
* `exists_deletion_order_of_five_le` and `exists_deletion_order_four_of_pilatte` record the
  consequence for single deletions that the written page states in Grekos' notation.
-/

namespace ErdosNathansonSimultaneousOrders

/-- The theorem for every `h ≥ 5`. -/
theorem exists_basis_of_five_le (h : ℕ) (hh : 5 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set ℕ, Conclusions h ε A := by
  obtain ⟨α, h1, h2, h3, R, hS⟩ := exists_sparse_four (w := h - 1) (by omega) hε
  have e : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
  rw [e] at h1 h2 h3
  rw [show (h : ℝ) - 1 - 1 = (h : ℝ) - 2 by ring] at h2
  exact conclusions_of_sparse (by omega) h1 h2 h3 Nat.infinite_setOfPred_prime (fun p hp => hp) hS

/-- The theorem for `h = 4`, assuming Pilatte's Lemma 5.2. -/
theorem exists_basis_four_of_pilatte (hP : PilatteEquidistribution) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set ℕ, Conclusions 4 ε A := by
  obtain ⟨α, h1, h2, h3, P, R, hPinf, hPp, hS⟩ := exists_sparse_three_of_pilatte hP hε
  have e1 : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
  have e2 : ((4 : ℕ) : ℝ) - 2 = 2 := by norm_num
  exact conclusions_of_sparse (h := 4) le_rfl (e1.symm ▸ h1) (e2.symm ▸ h2) (e1.symm ▸ h3)
    hPinf hPp hS

/-- The theorem for every `h ≥ 4`, assuming Pilatte's Lemma 5.2. -/
theorem exists_basis_of_pilatte (hP : PilatteEquidistribution) (h : ℕ) (hh : 4 ≤ h) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : Set ℕ, Conclusions h ε A := by
  rcases hh.eq_or_lt with rfl | hh
  · exact exists_basis_four_of_pilatte hP hε
  · exact exists_basis_of_five_le h hh hε

/-- Deleting one element of a set as in the theorem leaves a basis of least order `h + 2`. -/
lemma Conclusions.leastOrder_diff_singleton {h : ℕ} {ε : ℝ} {A : Set ℕ} (hA : Conclusions h ε A)
    {a : ℕ} (ha : a ∈ A) : LeastOrder (A \ {a}) (h + 2) := by
  have := hA.deletion {a} (Finset.singleton_nonempty a) (by simpa using ha)
  rwa [Finset.coe_singleton] at this

/-- For `h ≥ 5` there is a basis of least order `h` all of whose single deletions have least order
`h + 2`. -/
theorem exists_deletion_order_of_five_le (h : ℕ) (hh : 5 ≤ h) :
    ∃ A : Set ℕ, LeastOrder A h ∧ ∀ a ∈ A, LeastOrder (A \ {a}) (h + 2) := by
  obtain ⟨A, hA⟩ := exists_basis_of_five_le h hh one_pos
  exact ⟨A, hA.leastOrder, fun _ => hA.leastOrder_diff_singleton⟩

/-- The case `h = 4`, assuming Pilatte's Lemma 5.2. -/
theorem exists_deletion_order_four_of_pilatte (hP : PilatteEquidistribution) :
    ∃ A : Set ℕ, LeastOrder A 4 ∧ ∀ a ∈ A, LeastOrder (A \ {a}) 6 := by
  obtain ⟨A, hA⟩ := exists_basis_four_of_pilatte hP one_pos
  exact ⟨A, hA.leastOrder, fun _ => hA.leastOrder_diff_singleton⟩

end ErdosNathansonSimultaneousOrders
