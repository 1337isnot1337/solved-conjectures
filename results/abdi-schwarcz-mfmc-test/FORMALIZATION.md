# Lean formalization: a half-rank bound for testing the max-flow min-cut property

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3109) with Claude Sonnet 5.6. OpenAI Codex and Cinna Davis wrote the [mathematical proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abdi-schwarcz-mfmc-test/PROOF.md).

[Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/AbdiSchwarczMfmcTest.lean)

The theorem of the written proof, the test it gives, the lemma on integer sums and the two-cycle sharpness example are proved in Lean, in the namespace `AbdiSchwarczMfmcTest`. No published result is assumed: linear programming duality is proved in the file from a separation theorem in Mathlib.

## What the definitions model

The ground set is a finite type `V` with $`n`$ elements, and `H : Finset (Finset V)` is the family of members. The theorems hold for every such family, so in particular for every clutter; neither the antichain condition nor nonemptiness of the members is a hypothesis. A family with an empty member has no cover, hence no failure.

* `IsCover H B`: the set `B` meets every member. `IsCoverNumber H w t`: $`t`$ is the minimum weight of a cover for the weights $`w : V \to \mathbb{N}`$.
* `IsPacking H w P`: `P` is a multiset of members whose incidence vectors sum to at most $`w`$. `IsPackingNumber H w p`: the largest size of a packing is $`p`$.
* `IsMFMC H`: whenever the cover value is $`t`$, some packing has $`t`$ members.
* `coverPoly H`: the real vectors $`x \ge 0`$ with $`x(E) \ge 1`$ for every member $`E`$. `IsIdeal H`: every extreme point of `coverPoly H` is an integer vector.
* `IsFailure H w t`: the cover value is $`t`$ and no packing has $`t`$ members. `IsLeastFailure H w t`: moreover $`t`$ is least among all failures and, for that $`t`$, the total weight is least.
* `supp w`: the elements of positive weight. `exactMembers H w`: the members inside `supp w` which meet every minimum cover of the restriction to `supp w` exactly once. `exactRank H w`: the real rank of their incidence vectors.

## The theorem

**Lean excerpt**

```lean
theorem half_rank {H : Finset (Finset V)} (hI : IsIdeal H) {w : V → ℕ} {t : ℕ}
    (hw : IsLeastFailure H w t) :
    IsPackingNumber H w (t - 1) ∧
      (∀ v, ∃ B, IsCover H B ∧ wt w B = t ∧ v ∈ B) ∧
      (∀ E ∈ exactMembers H w, 3 ≤ E.card) ∧
      2 * t ≤ exactRank H w ∧ exactRank H w + 2 ≤ (supp w).card ∧
      ∑ v, w v ≤ t * ((supp w).card + 1 - 2 * t) ∧
      8 * (t * ((supp w).card + 1 - 2 * t)) ≤ ((supp w).card + 1) ^ 2
```

With $`k`$ the number of positive coordinates and $`r`$ the exact rank, this says $`p(w) = t - 1`$, every element lies in a minimum cover, every exact member has at least three elements, $`2t \le r \le k - 2`$ and

```math
\sum_i w_i \le t(k + 1 - 2t) \le \frac{(k+1)^2}{8}.
```

`exists_least_failure` shows that every family without the max-flow min-cut property has a least failure.

## The test

`exists_small_failure`: if `H` is ideal and fails the max-flow min-cut property, some failure has $`t \le \lfloor (n-2)/2 \rfloor`$ and $`8 \sum_i w_i \le (n+1)^2`$.

`isMFMC_iff_small_tests`: an ideal family has the max-flow min-cut property if and only if a packing of size $`t`$ exists for all weights with cover value $`t \le \lfloor (n-2)/2 \rfloor`$ and $`8 \sum_i w_i \le (n+1)^2`$. The subtraction is in the natural numbers.

## Idealness under restriction

`isIdeal_restrict`: if `H` is ideal, so is the family of members contained in a set `S`. The restriction is taken on the same ground set `V`; the coordinates outside `S` vanish at every extreme point, so this is the same as idealness on `S`. The proof of `half_rank` works with the original family and does not need this statement.

## The lemma on integer sums

Here `A` is a finite set of integer vectors, `InCone A u` says that $`u`$ lies in its nonnegative real cone, `IsSum A u` that it is a sum of generators with repetition, `IsHole A u` that the first holds and the second fails, `rank A` is the real rank, and `IsDegree A h` says that the linear functional $`h`$ is one on each generator and integral on integer vectors.

* `two_mul_degree_le_rank`: a hole of least degree has degree at most half of `rank A`.
* `exists_least_hole`: if there is a hole, there is one of least degree, and that bound holds.
* `isSum_of_two_nsmul`: the halving step, for any integer $`t`$ such that `rank A` is less than $`2t`$ and every integer cone vector of degree below $`t`$ is a sum.

## Sharpness of the lemma

`cycles_sharp`: take two disjoint cycles of odd length $`s \ge 3`$, and for each edge the vector with a leading one followed by its vertex incidences. These are zero-one vectors of rank $`2s`$, the leading coordinate is a degree, half the sum of all of them is a hole of degree $`s`$, and every hole has degree at least $`s`$. As in the written proof, this concerns the lemma alone.

## A concrete example and further statements

The triangles of the complete graph on four vertices give an ideal clutter `Q6` that fails the property (`Q6_clutter`, `Q6_ideal`, `Q6_failure`, `Q6_not_MFMC`). All one weights with $`t=2`$ are a least failure (`Q6_least`), so the main theorem is not vacuous, and `Q6_tight` shows that the rank inequalities are equalities there.

`isMFMC_iff_eq` gives the equivalence with equality of packing and cover numbers when members are nonempty. `extreme_restrict_vanishes`, `drop_one` and `rank_add_card_le` state steps of the written proof.

## Not covered

The bounds of Abdi and Schwarcz's Theorem 14, quoted for comparison, are not formalized. The open conjectures mentioned in the written proof are not addressed.
