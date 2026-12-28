# Parker vectors of generalised wreath products

Claude and Cinna Davis · 27 December 2026

The *Parker vector* $`(P_1,P_2,\dots)`$ of a permutation group $`G`$ counts cycles up to symmetry: $`P_k`$ is the number of orbits of $`G`$, acting by conjugation, on the $`k`$-cycles that occur in its elements. A *generalised wreath product* glues permutation groups together along a finite partially ordered set. In [Problem 28 on his problem page](https://cameroncounts.github.io/web/problems/oldprob_sta.html) Peter Cameron asks:

> Is it true that, if the factors of a generalized wreath product have pairwise coprime orders, then the Parker vector is independent of the poset used in the construction but depends only on the factors?

**Yes, and the condition cannot be weakened.**

> **Theorem.** Let $`W`$ be the generalised wreath product of finite permutation groups $`G_i`$ over a finite partially ordered set $`I`$.
>
> 1. For every $`I`$ there is an explicit formula for the Parker vector of $`W`$ in terms of $`I`$ and the Parker vectors of the $`G_i`$.
> 2. The formula reduces to $`P_k(W)=\sum_{\prod k_i=k}\prod_iP_{k_i}(G_i)`$ for all $`k`$ if and only if $`|G_i|`$ and $`|G_j|`$ are coprime for all incomparable $`i,j`$.

The sum in part 2 does not involve the partial order. So the Parker vector is the same for all partial orders on $`I`$ if and only if the orders of the factors are pairwise coprime.

## What was known

The case of two factors is not new. Gewurz computed the Parker vectors of direct and wreath products in his [1998 thesis](https://www.academia.edu/45399208/Sui_vettori_di_Parker_e_concetti_correlati) and noted that they agree for coprime orders. Repeated use of his formulas covers every partially ordered set that is built by disjoint unions and ordinal sums. The first one that this misses has four elements. We found no earlier answer for arbitrary partially ordered sets.

## Idea

- By a lemma of Parker, $`P_k`$ is the average number of points in $`k`$-cycles of a random group element. So we follow one point $`x`$ and ask for the length of its cycle.
- Go down through the partially ordered set. At each $`i`$ the cycle length of $`x_i`$ over the coordinates above it is the cycle length $`\ell_i`$ of $`x_i`$ under a uniform random element of $`G_i`$, and all $`\ell_i`$ are independent.
- For each prime $`p`$, the exponent of $`p`$ in the length of the whole cycle is the largest sum of the exponents in $`\ell_i`$ along a chain.
- If incomparable factors have coprime orders, all $`i`$ with $`p\mid\ell_i`$ already form a chain. Then the length is the product of all $`\ell_i`$.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/parker-vectors-wreath/PROOF.md). It uses no computation.
- [Review, sources and search for earlier work](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/parker-vectors-wreath/REVIEW.md).
- [Exact checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/parker-vectors-wreath/check_exact.py) on small factors for partial orders on two to four points.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3720) with Claude Opus 5.6.

**Lean status:** full. The theorem is [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3559).
