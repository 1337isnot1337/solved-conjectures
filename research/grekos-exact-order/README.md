# Grekos's exact typical order

**Partial result.** We obtain

```math
2h-2\ \le\ S(h)\ \le\ 2h-1\qquad(h\ge3).
```

The [new upper bound](upper.md) improves the general bound $`2h`$ of [Cassaigne and Plagne](https://doi.org/10.1090/S0002-9939-04-07344-7) by one. The lower bound is the [prescribed-orders construction](https://github.com/1337isnot1337/solved-conjectures/tree/5ab5faeeb25c85b70f0e3bec98460e4b4659fbe9/research/grekos-order-growth). At $`h=3`$ the [separate order-three construction](https://github.com/1337isnot1337/solved-conjectures/tree/d0dfefb7253aaadc83c12321c6e687b322dec1f2/research/grekos-typical-order) gives the upper endpoint. The choice of endpoint for general $`h\ge4`$ remains open here.

The [uniform extension](extension.md) gives a finite bound depending only on the order for the number of exceptions. It applies also to translatable semigroups, including all infinite abelian groups. A [counting argument](density.md) bounds the number of deletions failing at order $`2h-1`$ by less than $`2(16(h-1)^2)^{2^h}`$ for $`h\ge3`$. The iterated base-two logarithm of this bound is $`h+O(\log\log h)`$. The proof finds one translation that puts a fraction of any finite table into $`(h-1)A`$, with that fraction depending only on $`h`$. A finite box of offsets then gives a contradiction if there are too many exceptions. At three the earlier order-three result already gives the stronger bound of two.

## Work on the remaining case

At order four the [finite extension with one protected element](finite-extension.md) gives four-term coverage and a six-term omission on deleting that element, while preserving its multiplicity in three-term sums. A [further lift](several-marks.md) preserves multiplicity at **any finite set of marks**. Both start from an arbitrary finite configuration with the required multiplicity property. The results concern cyclic groups. An iteration with compatible integer cutoffs is still needed for the original problem.

## Target

[Grekos, p. 92](https://dml.cz/bitstream/handle/10338.dmlcz/120520/ActaOstrav_06-1998-1_11.pdf#page=7) asks to evaluate $`S(h)`$. [Plagne, Problem 4 on p. 199](https://gaceta.rsme.es/abrir.php?id=549#page=9) asks for a simple formula, giving $`2h-1`$ as one possibility. For each basis of order at most $`h`$ take the limit superior of its exact orders after separate single deletions as the deleted element tends to infinity. Maximize over those bases. Sums allow repetitions. The leading constant in Plagne's Problem 6 is treated in [issue 1597](https://github.com/1337isnot1337/solved-conjectures/issues/1597). This exact question is [issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620), which records the prior-work screen.

## Self-check

The proof uses only finite products and the condition that the set of putative bad elements is infinite. For every step first choose the number of variables and sizes needed at the output. The product argument gives a finite input size, and each induction on the number of variables requests arrays of all finite sizes. The set of shifts can be huge but is fixed before choosing the number of positive variables in the final induction. The unused position is selected uniformly over the shifts. Its reserve is larger than the total number of terms in all retained representations. The second reflection can always make the next translate as large as required. In the grid argument, two equal values at different points can use different representations, and the count of incidences remains valid.

This self-check concerns the original written array proof. The [quantitative refinement](density.md#verification-and-scope) includes a complete Lean proof of the explicit bound, including the statement over the natural numbers.
