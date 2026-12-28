# Lean formalization of the four central sets conclusions

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3671) with Claude Opus 5.6.

The main theorem of [PROOF.md](PROOF.md), including the third separation from [BRANCHES.md](BRANCHES.md), is proved in Lean 4 with Mathlib. No published theorem is assumed. The Hales–Jewett theorem comes from Mathlib.

## Definitions

The four conditions are `Cond1`, `Cond2`, `Cond3` and `Cond4` in the namespace `CentralSetsHierarchy`. Each is a property of a set $`A`$ of integers with three further parameters.

* `S` is the set of integers allowed as entries of the input sequences.
* `B` is the set of integers allowed as shifts.
* `𝓣` is the set of polynomials in $`\mathbb Z[X]`$ from which the finite family $`T`$ is taken.

The versions on the positive integers have `S = B = Set.Ici 1`, and those on the integers have `S = B = Set.univ`. The linear versions have `𝓣 = {X}`. Rows and terms are numbered from zero, so in `Cond3` the columns $`0,\ldots,n`$ may be used at step $`n`$. The finite families in the conditions may be empty, which adds nothing.

In `Cond4` the shift and the index set are functions of a finite set of sequences. If $`G\subsetneq G'`$, every element of the index set of $`G`$ is less than every element of that of $`G'`$. The condition is required for every strictly increasing chain of finite nonempty sets of sequences with entries in `S`, every choice of one sequence from each set and every $`P\in T`$.

## Theorems

* `exists_cond1_not_cond2`, `exists_cond2_not_cond3` and `exists_cond3_not_cond4` are the three separations in their precise form. For $`i=1,2,3`$ there is a set of positive integers that satisfies condition $`i`$ for all integer sequences and all integer polynomials with zero constant term, with all shifts at least two. It fails condition $`i+1`$ for positive sequences and the identity polynomial, even with arbitrary integer shifts.
* `strictHierarchy` states that each condition implies the previous one and that no converse holds. It applies whenever `S` contains the positive integers, `B` contains the integers from two on, `𝓣` contains $`X`$, and all members of `𝓣` have zero constant term.
* `strictHierarchy_nat_linear`, `strictHierarchy_nat_polynomial`, `strictHierarchy_int_linear` and `strictHierarchy_int_polynomial` are the four special cases. The polynomial version on the positive integers uses polynomials with nonnegative coefficients.
* `cond1_signed_strict` treats the classical linear formulation on the positive integers, in which condition 1 allows signed input sequences. Condition 2 for positive sequences still implies it, and the converse fails.
* `splitCond_strict` states the hierarchy for the formulation of De, Hindman and Strauss on the semigroup of positive integers, written additively, with several ordered blocks and split shifts. `splitCond1_iff` to `splitCond4_iff` show that each of these conditions is equivalent to the matching condition above with shifts at least two.
* `exists_shift_singles` is the remark in Section 5 of [BRANCHES.md](BRANCHES.md) that the set of single values is a J-set.
* `cond4_pos` and `not_cond1_empty` are checks of the definitions: the set of positive integers satisfies the strongest condition, and the empty set fails the weakest.
* `exists_block_eval_ne_zero` is the lemma of Section 2 on the choice of input blocks.

**Lean excerpt**

```lean
theorem exists_cond3_not_cond4 : ∃ A ⊆ Set.Ici (1 : ℤ),
    Cond3 Set.univ (Set.Ici 2) {P | P.eval 0 = 0} A ∧ ¬ Cond4 (Set.Ici 1) Set.univ {X} A
```

## Differences from the written proof

One construction gives all three sets. A system of labels says which polynomials and columns are allowed at each row. Every node of every tree gets a scale much larger than everything seen at nodes with a smaller number, and the next rows are divisible by sixteen times the scale of their parent.

* In the first two examples this divisibility replaces the finite list of polynomial inequalities. New outputs are congruent to old ones, so three new outputs form a progression only if the old ones do. The lemma on input blocks is therefore not used in the main theorems. It is proved separately, also by divisibility.
* In the first separation only the first step is varied to bound the tree number. The three points of the line given by the Hales–Jewett theorem then belong to one node. The second separation also uses the Hales–Jewett theorem directly in place of van der Waerden's theorem.
* In the third example the binary sequence is chosen after an infinite path is fixed, with one binary digit for each large difference to avoid. The written proof assigns binary strings to the nodes during the construction.

## Not covered

The general semigroup formulations are treated only for the positive integers, in additive notation (`splitCond_strict`). They are not stated for arbitrary semigroups. That central sets satisfy the four conditions is a known theorem and is not formalized.

## Source

* [Main theorems](../../lean/Conjectures/CentralSetsHierarchy.lean)
* [Definitions and implications](../../lean/Conjectures/CentralSetsHierarchy/Defs.lean)
* [The tree construction](../../lean/Conjectures/CentralSetsHierarchy/Tree.lean)
* [The two examples for finite lists](../../lean/Conjectures/CentralSetsHierarchy/Finite.lean)
* [The example for a countable list](../../lean/Conjectures/CentralSetsHierarchy/Countable.lean)
* [The choice of input blocks](../../lean/Conjectures/CentralSetsHierarchy/Blocks.lean)

From the `lean` directory, `lake build Conjectures.CentralSetsHierarchy` checks all of these files. The theorems listed above depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
