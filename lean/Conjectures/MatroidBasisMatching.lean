import Conjectures.MatroidBasisMatching.Ordinary
import Conjectures.MatroidBasisMatching.Covers
import Conjectures.MatroidBasisMatching.TwoCores
import Conjectures.MatroidBasisMatching.Schubert
import Conjectures.MatroidBasisMatching.Examples

/-!
# The Erdős matching bound for matroid bases, threshold covers and chains

This module collects the formalization of the results in
`results/erdos-matching-matroid-bases`.  Ground sets are finite types, matroids are Mathlib
matroids on them, and families are finsets of finsets.

* `exists_disjoint_bases_or_deficient` (`Union`): the packing form of Edmonds' matroid union
  theorem, proved here.
* `rainbow_certificate`, `feasible_realized`, `monotone_objective_optimum` (`Certificate`): the
  threshold certificate, its converse and the exact optimization of monotone objectives.
* `F_antitone` (`Crossing`), `two_sizes_suffice` (`Ordinary`): the comparison of threshold counts.
* `ordinary_matroid_max`, `rainbow_matroid_max`, `ordinary_extremal`, `capacity_bound`
  (`Ordinary`): the endpoint theorem and its equality case.
* `cover_bound`, `additive_bound`, `matroid_union_bound` (`Covers`): the cover theorem.
* `chain_bound` (`Chains`), `enlarged_no_matching`, `two_core_bound`, `chain_cover_two`
  (`TwoCores`), `schubert_nonbases_bound` (`Schubert`): tests on a chain.
* `two_blocks`, `nine_no_single_cover`, `nine_no_pair_cover`, `six_no_cover`,
  `six_no_chain_cover` (`Examples`): the separating examples.
-/

namespace MatroidBasisMatching

open Finset

section Extra

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The star test `(p - 1, 1)` has no matching of size `p`, and its size is the star term. -/
theorem star_test {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hn : p * r - 1 ≤ Fintype.card V)
    (U : Finset V) (hU : #U = p - 1) :
    ¬ HasMatching (Thr r 1 U) p ∧
      #(Thr r 1 U) = (Fintype.card V).choose r - (Fintype.card V + 1 - p).choose r := by
  refine ⟨fun h => ?_, ?_⟩
  · have := h.mul_le
    omega
  · rw [card_Thr, hU, ← F_one hp hr hn, F, Nat.mul_one]

/-- The clique test `(p * r - 1, r)` has no matching of size `p`, and its size is the clique
term. -/
theorem clique_test {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) (U : Finset V) (hU : #U = p * r - 1) :
    ¬ HasMatching (Thr r r U) p ∧ #(Thr r r U) = (p * r - 1).choose r := by
  refine ⟨fun h => ?_, ?_⟩
  · have := h.mul_le
    have := Nat.mul_pos hp hr
    omega
  · rw [card_Thr, hU, ← F_self p r (Fintype.card V), F]

/-- The additive inequality needs no upper bound on the thresholds `t i`. -/
theorem additive_bound_of_two_le {ι : Type*} {n r q : ℕ} (hr : 2 ≤ r) (hq : 1 ≤ q)
    (hn : (q + 1) * r ≤ n + 1) (s : Finset ι) (t c : ι → ℕ) (ht2 : ∀ i ∈ s, 2 ≤ t i)
    (hc : ∑ i ∈ s, c i ≤ q) :
    ∃ u, 2 ≤ u ∧ u ≤ r ∧ ∑ i ∈ s, F (c i + 1) r (t i) n ≤ F (q + 1) r u n := by
  obtain ⟨u, h1, h2, h3⟩ := additive_bound hr hq hn (s.filter fun i => t i ≤ r) t c
    (fun i hi => ht2 i (mem_filter.1 hi).1) (fun i hi => (mem_filter.1 hi).2)
    ((sum_le_sum_of_subset (filter_subset _ _)).trans hc)
  refine ⟨u, h1, h2, le_of_eq_of_le (sum_filter_of_ne fun i _ h => ?_).symm h3⟩
  by_contra hlt
  exact h (by rw [F, thrCount, Icc_eq_empty (by omega), sum_empty])

end Extra

end MatroidBasisMatching
