# Matroids, graph bounds and odd q-products

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed these six Lean formalizations with Claude Opus 5.6. The linked notes give the statements and the proofs they follow.

## Matching in matroids

The Erdős matching conjecture asks how large a family of sets of the same size can be if it contains no matching of a given size. In [#4037](https://github.com/1337isnot1337/solved-conjectures/pull/4037), Hossain proved the [sharp bound for families of matroid bases](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-matching-matroid-bases/FORMALIZATION.md). The proof also handles families covered by overlapping conditions on how many elements a set must take from each of several specified subsets.

## An interval of non-jumps

For every uniformity $`r \ge 5`$, the [interval in Mubayi’s question](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mubayi-initial-interval/FORMALIZATION.md) starts at $`r!/r^r`$. The proof in [#4038](https://github.com/1337isnot1337/solved-conjectures/pull/4038) gives an interval of non-jumps whose relative length has a uniform positive lower bound. The cases from five through nine extend the earlier range.

## Triangles in every seven vertices

Suppose every seven vertices of a graph on $`n`$ vertices contain a triangle. The [clique bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-813-local-triangle/FORMALIZATION.md) in [#4039](https://github.com/1337isnot1337/solved-conjectures/pull/4039) then gives a clique of size at least $`c n^{8/19}`$ for an absolute constant $`c > 0`$. The optimal exponent in Erdős problem 813 remains open.

## Ramsey growth

The [comparison theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-77-ramsey-limit/FORMALIZATION.md) in [#4040](https://github.com/1337isnot1337/solved-conjectures/pull/4040) describes when allowing unequal bounds on the clique and independence numbers increases graph order by at most a subexponential factor. A second theorem studies stability under deletion. The limits in Erdős problems 77 and 627 remain open.

## Coefficients of odd q-products

For $`n \ge 1`$ and $`k \ge n+1`$, the [positivity proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bbk-q-product-monotonicity/FORMALIZATION.md) in [#4041](https://github.com/1337isnot1337/solved-conjectures/pull/4041) shows that every coefficient of $`G_{k,n}-G_{k+1,n-1}`$ is nonnegative. It also proves nonnegativity for each individual product $`G_{k,n}`$ when $`k \ge 1`$ and $`n \ge 0`$. These are Conjectures 5.2 and 5.1 of Banerjee, Bringmann and Keith.

## Strong colorability

A proper coloring must also give distinct colors to vertices in the same part of a prescribed partition. At maximum degree $`d`$ and part size at most $`k`$, the [sharp asymptotic bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/strong-colorability/FORMALIZATION.md) in [#4042](https://github.com/1337isnot1337/solved-conjectures/pull/4042) is $`(1+o(1))\max\{k,2d\}`$ as $`k`$ grows, uniformly for $`k \ge d \ge 1`$. At $`k=2d`$ the conjecture asks for exactly $`2d`$ colors. That question remains open.

Return to the [formalization index](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/formalization.md).
