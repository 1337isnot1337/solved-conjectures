# Lean formalization of the splitting theorems for rich sets

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3755) with Claude Opus 5.6.

Every numbered statement of the [proof for combinatorially rich sets](PROOF.md) and of the [proof for PP-rich sets](POLYNOMIALS.md) is proved in Lean, with no assumed theorem. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

The main statements are in [SplittingRichSets.lean](../../lean/Conjectures/SplittingRichSets.lean). All names below are in the namespace `SplittingRichSets`.

## Definitions

The semigroup is a type `S` with Mathlib's `AddCommSemigroup` structure. There is no zero and no cancellation. Cardinalities are Mathlib cardinals, and singular cardinals are allowed throughout.

* `shiftSum a f H` is the element $`a+\sum_{t\in H}f(t)`$. It is defined by adding the terms to `a`, so no zero is needed.
* `RowBound A k R` says that every array with `R` rows and `k` columns has a witness in `A`, and `IsCR A` says that each $`k\ge1`$ has such an $`R\ge1`$. Repeated columns are allowed. `rowBound_iff_injective` proves that arrays with distinct columns suffice in an infinite semigroup.
* `Thick T` and `thickNumber S` are the thick sets and the least cardinality $`\mu`$ of a thick set.
* `DisjointFamily P A 𝒟` says that `𝒟` is a set of pairwise disjoint subsets of `A` with the property `P`.
* `AlmostDisjointFamily Y 𝒴` says that the members of `𝒴` are subsets of `Y` of the same cardinality as `Y`, and that distinct members meet in a set of smaller cardinality. `AlmostDisjointFamily.transfer` shows that the possible sizes depend only on the cardinality of `Y`.
* `destructionNumber A` is the least size of a set $`B\subseteq A`$ for which $`A\setminus B`$ is not CR.
* `IsDifferenceRing ι` describes the setting for polynomials. The map `ι` embeds `S` in the additive group of a commutative ring `D`, every element of `D` is a difference of two elements of the image, and the image omits zero. `isDifferenceRing_pnat` checks this for the positive integers in $`\mathbb Z`$.
* `PPRich ι A` says that each finite nonempty set of polynomials over `D` with zero constant term has $`a,x\in S`$ with all $`a+f(x)`$ in `A`. By `pprich_iff_exists_mem` one may also require $`a`$ in `A`, which is Lemma 5.5 of Zhang. The whole semigroup is PP-rich (`IsDifferenceRing.pprich_univ`).

## Combinatorially rich sets

Let `S` be infinite.

* `cr_disjoint_families` is part 1. Every CR set contains `#S` disjoint CR sets exactly when $`\mu`$ is the cardinality of `S`. For infinite $`\mu`$ every CR set contains $`\mu`$ disjoint CR sets, and some CR set has no larger disjoint family of CR subsets. For finite $`\mu`$ some singleton is CR.
* `cr_almost_disjoint_families` is part 2, for every infinite CR set.
* `thickNumber_eq_mk` is part 3, including the criterion by solution sets, the cancellative case and the size of CR sets when $`\mu`$ is the cardinality of `S`. `thickNumber_lt_iff` is the equivalence of Section 2 for any infinite cardinal.
* `cr_max_eq_min` is equation (3) of part 4. Both the maximum and the minimum are attained and both are `destructionNumber A`.
* `cr_optimal_values` realizes every value between $`\mu`$ and the size of the set by thick sets in a single semigroup with prescribed infinite $`\mu`$ and cardinality.
* `cr_common_row_bounds` gives a maximum family with common row bounds for infinite $`\mu`$, unless the maximum exceeds $`\mu`$ and has countable cofinality. `cr_no_common_row_bound` gives the examples in that exceptional case for all allowed cardinals.
* `cr_partition` turns a nonempty disjoint family into a partition of the same size.
* `cr_finite_case` describes the CR sets for finite $`\mu`$. They are the sets that meet a certain finite ideal, which is a group.

**Lean excerpt**

```lean
theorem cr_max_eq_min [Infinite S] {A : Set S} (hA : IsCR A) :
    IsGreatest {c | ∃ 𝒟, DisjointFamily IsCR A 𝒟 ∧ #𝒟 = c} (destructionNumber A) ∧
    IsLeast {c | ∃ B ⊆ A, ¬ IsCR (A \ B) ∧ #B = c} (destructionNumber A)
```

For Question 3.3, `question_3_3_cancellative` proves both assertions for cancellative semigroups and `question_3_3_of_eq` proves them whenever $`\mu`$ is the cardinality of `S`. The theorem `question_3_3_counterexample` refutes both for general commutative semigroups. For every cardinal above the continuum it gives a semigroup of that size in which every CR set is infinite, together with a countable thick set that has fewer subsets than the size of the semigroup. `question_3_3_fails` states the failure of both assertions directly, for one set in one semigroup.

## PP-rich sets

* `question_5_8` proves that each finite coloring of a PP-rich set has a PP-rich cell. The Lean statement needs only a commutative ring `D` and an additive map from `S` to `D`.
* `question_5_9` assumes that `D` is an integral domain, that `S` is infinite and that `IsDifferenceRing ι` holds. It proves that a PP-rich set has the size of `S`, has a partition into that many PP-rich sets, and supports an almost disjoint family of PP-rich sets of each size possible on `S`.

**Lean excerpt**

```lean
theorem question_5_9 [IsDomain D] [Infinite S] (hι : IsDifferenceRing ι) {A : Set S}
    (hA : PPRich ι A) :
    #A = #S ∧ (∃ 𝒟, DisjointFamily (PPRich ι) A 𝒟 ∧ ⋃₀ 𝒟 = A ∧ #𝒟 = #S) ∧
    ∀ 𝒴 : Set (Set S), AlmostDisjointFamily Set.univ 𝒴 →
      ∃ 𝒜, AlmostDisjointFamily A 𝒜 ∧ (∀ B ∈ 𝒜, PPRich ι B) ∧ #𝒜 = #𝒴
```

## Differences from the written proofs

* The written proof cites a theorem of Bergelson, Johnson and Moreira for the finite set of formal polynomials. The Lean proof uses the [polynomial van der Waerden theorem](https://github.com/1337isnot1337/solved-conjectures/blob/d484bf3304c38ab417d7d73572f4e023a8709da6/lean/Conjectures/PolynomialJSets/VanDerWaerden.lean#L352-L355) that [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) formalized with Claude Opus 5.6 in [PR 3665](https://github.com/1337isnot1337/solved-conjectures/pull/3665). It is applied in the polynomial ring over `D` to the constant sequence $`X`$, so no finitely generated subgroup is needed. The result is `exists_formal_patterns`.
* For an optimum above $`\mu`$, Section 6 treats countable cofinality in successive stages. The Lean proof uses one transfinite recursion for all cofinalities. At each step it takes a row bound that is valid after deleting any set no larger than the part already used.
* In Section 7 the disjoint sets of labels of increasing size are replaced by a function from the labels to the natural numbers for which each initial range of values has fewer than $`\tau`$ labels.

## Source files

* [Families.lean](../../lean/Conjectures/SplittingRichSets/Families.lean) has the set theory of disjoint and almost disjoint families.
* [Rich.lean](../../lean/Conjectures/SplittingRichSets/Rich.lean) covers Sections 1 to 3 and the witnesses of Section 4.
* [Optimum.lean](../../lean/Conjectures/SplittingRichSets/Optimum.lean) covers Sections 4 and 6 for infinite $`\mu`$.
* [Finite.lean](../../lean/Conjectures/SplittingRichSets/Finite.lean) covers finite $`\mu`$.
* [Sharp.lean](../../lean/Conjectures/SplittingRichSets/Sharp.lean) covers Section 7.
* [Polynomial.lean](../../lean/Conjectures/SplittingRichSets/Polynomial.lean) covers PP-rich sets.
