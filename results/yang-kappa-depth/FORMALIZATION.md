# Lean formalization of the counterexample to Yang’s depth conjecture

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3708) with Claude Opus 5.6.

The main module is [YangKappaDepth.lean](../../lean/Conjectures/YangKappaDepth.lean). It proves the results of [the proof](PROOF.md) and of [the supplement on the printed recurrence](LITERAL.md) in full, without assuming any published theorem. The target is [Conjecture 5.1 of Yang (2015)](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=20).

## Definitions

The definitions are in [Basic.lean](../../lean/Conjectures/YangKappaDepth/Basic.lean) and follow Yang’s Definitions 2.1–2.6 and equations (2.5)–(2.7). Sequences are functions from the natural numbers to the integers, read at the indices $`1,2,3,\ldots`$. The value at zero has no meaning.

* `kappa1`, `kappa21` and `kappa22` hold the constants of the three families.
* `IsKappa F a` says that `a` is a positive, strictly increasing sequence with the prescribed first terms, the lower bound on the next term ($`a_2\ge3`$, $`a_3\ge5`$ or $`a_4\ge8`$) and the required gaps, that satisfies the constraint for every $`k\ge s+1`$, where $`s`$ is the number of prescribed terms. This includes $`k\ge n`$.
* `greedy F` is the greedy sequence of the family. It uses its own earlier terms. For $`\kappa_{22}`$ this is the recursion in Yang’s argument below (2.7).
* `depth r a` is the first index at which `a` differs from the reference sequence `r`, or infinity.
* `T F r a` is Yang’s operation. At infinite depth, where Yang leaves it undefined, it returns `a`. This adds no iterate with a larger reciprocal sum.
* `rho a` is the sum of $`1/a_n`$ over $`n\ge1`$ as an extended nonnegative real, so `NonEnlargeable` needs no convergence assumption. `rhoReal a` is the corresponding real sum, and the theorems below state convergence wherever they use it.
* `YangConjecture` is the conjunction, over the three families, of the statement that every non-enlargeable sequence has infinite depth.

## Main theorems

`kappa22_counterexample` concerns the explicit sequence `A` of equation (5) in the proof, which is defined in [Counterexample.lean](../../lean/Conjectures/YangKappaDepth/Counterexample.lean). It states that

* `A` belongs to $`\kappa_{22}`$ and has depth 82;
* the reciprocal sums of `A` and of the greedy sequence $`W`$ converge, and $`\rho(A)\gt\rho(W)+10^{-6}`$;
* every positive iterate belongs to $`\kappa_{22}`$, is termwise at least $`W`$, and has a convergent reciprocal sum of at most $`\rho(W)`$;
* all sufficiently late iterates equal $`W`$;
* `A` is non-enlargeable.

`not_depthConjecture_kappa22` and `not_yangConjecture` are the resulting disproofs:

**Lean excerpt**

```lean
theorem not_depthConjecture_kappa22 : ¬ DepthConjecture kappa22
theorem not_yangConjecture : ¬ YangConjecture
```

`greedy_not_maximal` states that the greedy sequence belongs to $`\kappa_{22}`$ and that some member of the class has a larger reciprocal sum. `A_six` records that $`a_6=a_4+a_5`$, so `A` is not sum-free.

`literal_reading` treats the printed form of (2.7), in which the reference sequence $`V`$ is computed from the greedy $`\kappa_{21}`$ sequence. Relative to $`V`$ the sequence `A` has depth 26, and one application of the operation gives a sequence outside $`\kappa_{22}`$. Every positive formal iterate has positive terms and a convergent reciprocal sum of at most $`\rho(A)-10^{-4}`$. The same bound holds for $`V`$. The written supplement states only that the difference is positive. `not_depthConjecture_literal` concludes that the $`\kappa_{22}`$ part of the conjecture also fails in this reading.

## Supporting statements

* `W_le_sq` and `W_ge_sqrt` give $`w_n\le n^2`$ for $`n\ge4`$ and $`w_n\ge\frac38n^{3/2}`$ for $`n\ge144`$.
* `W_mid` identifies $`w_n=83n-28683`$ for $`714\le n\le883`$.
* `A_eq_b` and `A_sub_b` give the location and size of the repairs, and `A_mid` gives the 168 lowered entries.
* `T_A` describes the first iterate. `T_above` shows that each later step that changes the sequence only resets the first excess entry.
* `V_ge_16`, `V_ge_22` and `V_ge_sqrt` are the bounds (6) and (7) of the supplement, and `partial_pos` is (8) with the uniform lower bound $`10^{-4}`$.

## Differences from the written proof

The estimates of the lowered entries use the tangent line of $`x^{-2}`$ at $`37592.5`$, where the text cites convexity. The two logarithmic lower bounds in the supplement are replaced by exact rational sums of 56 and 41 terms, and its tail integrals by telescoping inequalities. These rational sums and the two integer sums over the lowered entries are evaluated by the Lean kernel.

## Scope

The $`\kappa_1`$ and $`\kappa_{21}`$ parts of the conjecture remain separate questions. The formalization does not cover the literature claims or the exact extrema. The theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
