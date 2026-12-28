# Lean formalization of the shattered matchings results

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3683) with Claude Opus 5.6.

The Lean development proves every numbered theorem, corollary and proposition of the [main proof](PROOF.md), the [note on sets of half the size](SLICE.md) and the [note on two counting questions](SEPARABLE.md). No published theorem is assumed. The statements are in [ShatteredMatchings.lean](../../lean/Conjectures/ShatteredMatchings.lean).

## Definitions

The ground set is `Fin n`, and a family is a finite set of finite subsets of it.

- `IsSystem r M`: `M` is a set of pairwise disjoint sets with exactly `r` elements, the blocks. `verts M` is the union of the blocks.
- `IsTransversal M S`: `S` is contained in the union of the blocks and has exactly one element in each block.
- `Shatters F M`: every transversal of `M` equals the intersection of some member of `F` with the union of the blocks.
- `IsMaxIntersecting F`: `F` is maximal under inclusion among the intersecting families. This uses `Set.Intersecting` of Mathlib, which also excludes the empty set as a member.
- `IsMaxIntersectingSlice h F`: the same among the intersecting families of sets with exactly `h` elements.
- `kstar r n`: the supremum of all $`k`$ such that every maximal intersecting family on $`n`$ points shatters some $`r`$-system of size $`k`$. The theorem `isGreatest_kstar` proves that this supremum is an attained maximum for $`r\ge1`$ and $`n\ge1`$.
- `kSlice r n`: the same for families of sets with $`n/2`$ elements. It is meant for even $`n`$, and `isGreatest_kSlice` proves that it is an attained maximum for even $`n\ge2`$ and $`r\ge1`$.
- `cSlice r`: the integral $`c_r`$ of Theorem 7.
- `sepNum n t` and `repNum n t`: the least number of subsets that forces a $`t`$-separable family, and the least number that forces $`t`$ disjointly representable members.

## Theorems

| Written result | Lean theorem |
| --- | --- |
| Theorem 1 | `kstar_bounds` |
| Theorem 1 for $`r=2`$, in big O form | `kstar_two_isBigO` |
| Leading term stated on the [result page](README.md) | `tendsto_kstar_div` |
| Corollary 6 | `kSlice_bounds`, `kSlice_eventually_le` |
| Theorem 7 | `kSlice_eventually_le_improved` |
| Theorem 7 for $`r=2`$ | `kSlice_two_bounds`, `div_four_le_kSlice_two` |
| Theorem 11 | `sepNum_formula` |
| Proposition 12 | `repNum_formula` |

**Lean excerpt**

```lean
theorem kstar_bounds {r : ℕ} (hr : 2 ≤ r) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    n / (2 * r - 1) ≤ kstar r n ∧
    (kstar r n : ℝ) ≤ n / (2 * r - 1) +
      C * n * (Real.log n / n) ^ (((r : ℝ) - 1) / (2 * (2 * r - 1)))
```

In the first inequality the division is the integer division of natural numbers. In the second it is the division of real numbers. The constant depends only on $`r`$.

- `kSlice_bounds` has the same form for even $`n\ge2`$, with the lower bound $`\lfloor n/(2r)\rfloor`$. It gives Corollary 6 with the error term of Theorem 1, which is more than the written corollary states. `kSlice_eventually_le` is the version with $`o(1)`$.
- `kSlice_eventually_le_improved` proves the closed form of $`c_r`$. It also proves that for every $`\eta\gt0`$ and all large even $`n`$ the guaranteed size is at most $`n`$ times $`\eta+1/(r(1+c_r))`$.
- `kSlice_two_bounds` states the lower bound of Frankl and Pach as $`\lfloor n/4\rfloor`$ for every even $`n`$. `div_four_le_kSlice_two` proves it without the integer part for every even $`n\ge4`$. For $`n=2`$ that form fails, because `kSlice_two_two` shows that the guaranteed size is then 0.
- `sepNum_formula` and `repNum_formula` are the exact formulas for $`2\le t\le n`$. The underlying theorems `sepNum_eq` and `repNum_eq` do not need $`t\le n`$.

## Proof

The proof follows the written argument with these differences.

- The values of the random columns are taken from a finite set instead of the interval from 0 to 1, and ties are broken by the order of the ground set. All probabilities are averages over finite sets. In the main proof this adds $`1/n`$ to the probability that an element is the smallest of its block.
- In Lemmas 3 and 10 the columns are revealed along a list of pairs that is built greedily, instead of along a forest. In this order each pair is decided by a new column that has not been revealed before, so only the conditional estimate for a given column $`w_j`$ is needed.
- The numerical constants in the choice of the parameters are different.
- In Section 3 of the note on sets of half the size, condition (c) is not needed, and the bounds (3.1) are part of the definition of the bad columns and pairs.
- In the main proof the bound (5.1) is part of the definition of the bad columns. Condition (b) of the note on sets of half the size counts the blocks with at least two elements of the same value.
- For the lower bound in Proposition 12 one word is fixed, with its letter 1 at the end. An injection from the sets with fewer than $`t`$ elements replaces the exact count.

The development also proves the following results that the written proof cites.

- The Chernoff bounds `chernoff_upper` and `chernoff_lower`, with constants that suffice here.
- The tournament theorem of Erdős, `exists_tournament`, stated for an asymmetric relation, which is all the proof uses.
- Dilworth's theorem for finite sets in a preorder, `dilworth`.
- The lower bound for separable families, `exists_not_separable`, which is Corollary 11 of Frankl and Pach.

The Sauer–Shelah lemma is taken from Mathlib.

## What is not covered

The upper bound of Frankl and Pach for families of $`n/2`$-element sets, which the notes quote only for comparison, is not formalized. The general theorem of Füredi and Quinn on traces is not formalized either. The gap between the bounds for $`n/2`$-element sets stays open, as in the written note.

## Modules

- [Basic](../../lean/Conjectures/ShatteredMatchings/Basic.lean): definitions, lower bounds, and Lemmas 2 and 8.
- [Prob](../../lean/Conjectures/ShatteredMatchings/Prob.lean): finite probability and the Chernoff bounds.
- [Selection](../../lean/Conjectures/ShatteredMatchings/Selection.lean): the tournament and the choice of the columns.
- [Columns](../../lean/Conjectures/ShatteredMatchings/Columns.lean): systems as labellings, and the smallest elements of the blocks.
- [Upper](../../lean/Conjectures/ShatteredMatchings/Upper.lean) and [Asymptotic](../../lean/Conjectures/ShatteredMatchings/Asymptotic.lean): the upper bound of Theorem 1.
- [SliceColumns](../../lean/Conjectures/ShatteredMatchings/SliceColumns.lean), [SliceCross](../../lean/Conjectures/ShatteredMatchings/SliceCross.lean) and [SliceAsymptotic](../../lean/Conjectures/ShatteredMatchings/SliceAsymptotic.lean): Theorem 7.
- [Separable](../../lean/Conjectures/ShatteredMatchings/Separable.lean): Theorem 11 and Proposition 12.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
