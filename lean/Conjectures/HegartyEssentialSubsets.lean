import Conjectures.HegartyEssentialSubsets.Defs
import Conjectures.HegartyEssentialSubsets.Witness
import Conjectures.HegartyEssentialSubsets.Upper
import Conjectures.HegartyEssentialSubsets.Count
import Conjectures.HegartyEssentialSubsets.Crowded
import Conjectures.HegartyEssentialSubsets.Lower
import Conjectures.HegartyEssentialSubsets.LowerOrder
import Conjectures.HegartyEssentialSubsets.LowerMain
import Conjectures.HegartyEssentialSubsets.Gaps
import Conjectures.HegartyEssentialSubsets.Intervals
import Conjectures.HegartyEssentialSubsets.Sandwich

/-!
# Hegarty's conjecture on essential subsets: the finite combinatorial core

Partial formalization of `results/hegarty-essential-subsets`.

Proved here, without hypotheses:

* `isBasis_diff_iff`: the Erdős–Graham criterion for finite deletions from a set `A ⊆ ℕ`
  with `h A` cofinite;
* `exists_primeWitness`, `eq_of_primeWitness`: a prime for each essential set, which
  determines the set;
* `essential_family_bound`, `essential_family_bound_power`: the finite form of the upper
  estimate of `proof.md` — all but `k + K h^((2k-1)/(2k+1))` members of any finite family of
  essential sets of size at most `k` form a pairwise disjoint subfamily with distinct
  witness primes `q > k` and `∑ D_k(q) ≤ h - 1`;
* `lower_construction`: the lower construction of `proof.md` — distinct primes
  `q_1, …, q_s > k` with `∑ D_k(q_i) ≤ h - 1` give a set of positive integers of exact
  order `h` with `s` distinct essential sets of size exactly `k`;
* `E_bounds` (for `k ≥ 2`, `h ≥ 1`): the two combine into
  `S(h,k) ≤ E(h,k) ≤ S(h,k) + k + K h^((2k-1)/(2k+1))`, where `S(h,k)` (`primeBudget`)
  is the largest number of distinct primes `q > k` with `∑ D_k(q) ≤ h - 1`;
* algebraic steps of `gaps.md` (`Gaps.lean`) and `intervals.md` (`Intervals.lean`).

Not formalized: the asymptotics of `S(h,k)`, that is, the diameter estimate of
`diameter.md` (simplex coverings and the effective Hecke bound) and the prime-sum
asymptotics and inversion (`proof.md`, `expansion.md`), hence the asymptotic formulas for
`E(h,k)` themselves; `monoids.md`; `universal.md`; and the analytic and geometric parts of
`intervals.md`, `gaps.md` and `sector.md`.
-/

namespace HegartyEssentialSubsets

/-- `D_k(q) ≤ q - 1` for `1 ≤ k < q`: the interval `{1, …, k}` covers within `q - 1`.
Shows `minDiam` is never the junk value of an empty `sInf` in the range used. -/
theorem minDiam_le_pred {k q : ℕ} (hk : 1 ≤ k) (hkq : k < q) : minDiam k q ≤ q - 1 :=
  Nat.sInf_le ⟨intervalSet q k, intervalSet_card hkq, intervalSet_zero_notMem hkq,
    interval_covers (by omega) hk (Nat.le_mul_of_pos_right _ (by omega))⟩

/-- `S(h,k) ≤ h - 1`. -/
theorem primeBudget_le {h k : ℕ} (hk : 1 ≤ k) : primeBudget h k ≤ h - 1 := by
  obtain ⟨q, -, hq, hsum⟩ := primeBudget_spec h k hk
  have : ∑ _i : Fin (primeBudget h k), 1 ≤ ∑ i, minDiam k (q i) :=
    Finset.sum_le_sum (fun i _ => one_le_minDiam hk (hq i).2)
  simp at this
  omega

/-- Non-vacuity: a single prime `k < q ≤ h` already gives `S(h,k) ≥ 1`. -/
theorem one_le_primeBudget {h k q : ℕ} (hk : 1 ≤ k) (hq : q.Prime) (hkq : k < q)
    (hqh : q ≤ h) : 1 ≤ primeBudget h k := by
  refine le_csSup (primeBudget_set_bdd h k hk)
    ⟨fun _ => q, fun i j _ => Subsingleton.elim i j, fun _ => ⟨hq, hkq⟩, ?_⟩
  have := minDiam_le_pred hk hkq
  simp
  omega

/-- Non-vacuity of `E`: for `k ≥ 2` and a prime `k < q ≤ h`, some basis of order `h`
has an essential set of size `k`, so `E(h,k) ≥ 1`. -/
theorem one_le_E {h k q : ℕ} (hk : 2 ≤ k) (hq : q.Prime) (hkq : k < q) (hqh : q ≤ h) :
    1 ≤ E h k := by
  obtain ⟨K, -, hb⟩ := E_bounds hk
  exact (one_le_primeBudget (by omega) hq hkq hqh).trans (hb h (by omega)).2.1

end HegartyEssentialSubsets
