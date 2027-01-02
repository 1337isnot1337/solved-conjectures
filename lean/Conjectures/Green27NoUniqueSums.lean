import Conjectures.Green27NoUniqueSums.Basic
import Conjectures.Green27NoUniqueSums.DetCore
import Conjectures.Green27NoUniqueSums.Bounds
import Conjectures.Green27NoUniqueSums.Rectangle
import Conjectures.Green27NoUniqueSums.DetTest
import Conjectures.Green27NoUniqueSums.Sampling
import Conjectures.Green27NoUniqueSums.Params
import Conjectures.Green27NoUniqueSums.Main

/-!
# Green's Problem 27: a lower bound for sets without uniquely represented sums

Formalization of `results/green-27-no-unique-sums` (partial).

*Proved unconditionally:*
* `Green27NoUniqueSums.rigidity` — on an inclusion-minimal admissible set the rational row system
  has only constant solutions (Section 1);
* `Green27NoUniqueSums.prime_le_four_pow`, `Green27NoUniqueSums.prime_le_four_pow_m` —
  `p ≤ 4 ^ (n - 1)` and `p ≤ 4 ^ m p`;
* `Green27NoUniqueSums.rectangle_fact` — the rectangle fact;
* `Green27NoUniqueSums.determinant_test` — the determinant test with three lists, with the
  constant `7` in place of the note's `6`;
* `Green27NoUniqueSums.variance_bound`, `Green27NoUniqueSums.variance_ratio_bound`,
  `Green27NoUniqueSums.color_moment_bound`, `Green27NoUniqueSums.colors_reached` — the sampling
  estimates (3), (4) and (5);
* `Green27NoUniqueSums.budget_identities`, `Green27NoUniqueSums.params_nine` and the
  `schedule_*` identities of Sections 1, 5.2 and 5.3.

*Proved conditionally* on the single hypothesis `Green27NoUniqueSums.CoordinateConstruction`,
which states the output of the probabilistic construction of Sections 2–6 of the written proof
(not formalized):
* `Green27NoUniqueSums.log_le_of_coordinateConstruction` — `log p ≪ √n (log log n) ^ 4`;
* `Green27NoUniqueSums.m_lower_bound_of_coordinateConstruction` —
  `m p ≫ (log p) ^ 2 / (log log log p) ^ 8` for all large primes `p`.
-/

namespace Green27NoUniqueSums

/-- Reviewer sanity check: no subset of `ZMod 2` is admissible, so `m 2 = 0` is a junk value
(the main theorems only concern large primes). -/
theorem not_admissible_zmod_two (A : Finset (ZMod 2)) : ¬ Admissible A := by
  unfold Admissible; revert A; decide

theorem m_two : m 2 = 0 := by
  unfold m
  have : {k | ∃ A : Finset (ZMod 2), 2 ≤ A.card ∧ Admissible A ∧ A.card = k} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨A, -, hA, -⟩; exact not_admissible_zmod_two A hA
  rw [this, Nat.sInf_empty]

/-- In any additive group an admissible set has at least three elements (so `m p ≥ 3`). -/
theorem three_le_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : Admissible A) : 3 ≤ A.card := by
  by_contra hlt
  have hc : A.card = 2 := by have := hA.two_le_card; omega
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
  obtain ⟨c, hc, d, hd, hs, hne⟩ := hA.2 a (by simp) b (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact hab (add_left_cancel hs)
  · exact hne rfl
  · exact hne Sym2.eq_swap
  · exact hab (add_right_cancel hs).symm

theorem m_three : m 3 = 3 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨Finset.univ, by decide, admissible_univ (by decide), by decide⟩
  · refine le_csInf ⟨3, Finset.univ, by decide, admissible_univ (by decide), by decide⟩ ?_
    rintro k ⟨A, -, hA, rfl⟩
    exact three_le_card hA

end Green27NoUniqueSums

