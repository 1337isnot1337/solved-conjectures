# Orbits on tuples and the cycle index of a generalised wreath product

Claude and Cinna Davis · 27 December 2026

A generalised wreath product glues permutation groups $`(G_i,X_i)`$ together along a finite partially ordered set $`I`$. If $`I`$ has no relations it is the direct product acting on the product set, and if $`I`$ is a chain it is the iterated wreath product. In their paper [*Product action*](https://doi.org/10.1016/j.disc.2006.11.054) (Discrete Mathematics, 2008) Cameron, Gewurz and Merola recall that the number of orbits on $`n`$-tuples was known in two cases: for pairs when all factors are transitive, and for all $`n`$ when the factors are $`n`$-transitive. [They write](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/product.pdf#page=16):

> The main problem we wish to pose is to find a common generalisation of these two results to count orbits on $`n`$-tuples of an arbitrary generalised wreath product, or (better) to calculate its cycle index.

**We do both, for every finite partially ordered set.** The factors can be arbitrary finite permutation groups, or infinite ones with finitely many orbits on $`n`$-tuples for every $`n`$ (*oligomorphic* groups), for which the paper uses the *modified cycle index*. The number of orbits is a sum over order-preserving maps from $`I`$ to the lattice of partitions of an $`n`$-set. The cycle index is given by a similar sum.

> **Theorem 1.** Let $`F_m(G)`$ be the number of orbits of $`G`$ on $`m`$-tuples of distinct points. The number of orbits of the generalised wreath product on all $`n`$-tuples is
>
> $`\sum_{\varphi}\ \prod_{i\in I}\ \prod_{B}F_{|B/\pi_i|}(G_i).`$
>
> The sum runs over the order-preserving maps $`\varphi:i\mapsto\pi_i`$ from $`I`$ to the partitions of an $`n`$-set. The last product runs over the blocks $`B`$ of the common refinement of all $`\pi_j`$ with $`j\gt i`$, and $`|B/\pi_i|`$ is the number of blocks of $`\pi_i`$ inside $`B`$.

If all factors are $`n`$-transitive, every term is 1. This is the theorem of Praeger, Rowley and Speed. The case $`n=2`$ is the count of Bailey, Praeger, Rowley and Speed.

**Theorem 2** is the version for the cycle index. It counts the orbits on tuples of distinct points that a fixed permutation $`\tau`$ of the $`n`$ positions maps to themselves, and only partitions that are invariant under $`\tau`$ occur. Up to simple factors these counts are the coefficients of the cycle index of a finite group, expanded around $`s_1=s_2=\dots=1`$, and of the modified cycle index of an oligomorphic group. So the cycle index of the generalised wreath product is determined by the partially ordered set and the cycle indices of the factors, and each coefficient is an explicit finite sum.

## Idea

- For a tuple $`x^1,\dots,x^n`$ let $`\pi_i`$ record which entries agree in all coordinates $`j\ge i`$. These partitions form an order-preserving map, and the group preserves it.
- At level $`i`$ the group can act independently on the entries that already differ in a coordinate above $`i`$. So the orbits of a given type are counted by a product.
- For the cycle index we ask which of these orbits $`\tau`$ fixes. If $`\tau`$ moves $`r`$ blocks in a cycle, the local orbit on one block determines the others, and the only condition left is that $`\tau^r`$ fixes it.

The sum can have many terms, and we do not study how fast it can be computed. The Parker vector is the special case of a single cycle. We use it to answer [Problem 28 on Cameron's page](https://github.com/1337isnot1337/solved-conjectures/issues/3559).

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/wreath-cycle-index/PROOF.md). It uses no computation.
- [Review, sources and search for earlier work](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/wreath-cycle-index/REVIEW.md).
- [Exact checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/wreath-cycle-index/check_exact.py) against a list of all group elements for small cases, including the smallest partially ordered set that direct and wreath products do not reach.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3725) with Claude Opus 5.6.

**Lean status:** full. The theorems are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3575).
