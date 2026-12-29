# Nonsquare grids fail the weak Lefschetz property

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026

**Answer.** [Conjecture 8.1](https://arxiv.org/pdf/2406.09571#page=13) of Favacchio and Migliore is true. For an $`a\times b`$ grid of points with $`b>a\ge2`$ and every $`d\ge a`$, the algebra given by the $`d`$-th powers of the dual linear forms fails the weak Lefschetz property.

## Background

A smooth quadric surface in $`\mathbb P^3`$ carries two families of lines. Take $`a`$ lines of one family and $`b`$ lines of the other. Their $`ab`$ intersection points form an $`a\times b`$ *grid*. Each point has a dual linear form in four variables. Let $`A_{X,d}`$ be the polynomial ring modulo the $`d`$-th powers of these $`ab`$ forms, in characteristic zero.

A graded algebra has the *weak Lefschetz property* if multiplication by a general linear form has the largest possible rank in every degree. For powers of linear forms this is connected with surfaces that have prescribed multiple points. [Favacchio and Migliore](https://arxiv.org/abs/2406.09571) settled the square grids and stated the conjecture for the others.

## Results

| Grid | Exponent | Weak Lefschetz property |
| --- | --- | --- |
| $`a\le b`$ | $`d\le a-1`$ | holds, by Favacchio and Migliore |
| $`a=b`$ | $`d\ge a`$ | holds exactly when $`a-1`$ divides $`d`$, by Favacchio and Migliore |
| $`a\lt b`$ | $`d\ge a`$ | **fails**, Conjecture 8.1 |

So the question is now decided for all grids. For nonsquare grids in the last row of the table, the proof also gives a lower bound for the size of the failure. Write $`d=(a-1)q+r`$ with $`1\le r\le a-1`$. Up to degree $`d+q-1`$ the multiplication maps have kernels of total dimension at least $`q\binom{a-r+1}2`$, although none of them is surjective.

## Idea of the proof

Favacchio and Migliore computed the cokernels of the multiplication maps. They are not zero up to degree $`t=d+q-1`$. So the weak Lefschetz property would make all maps up to this degree injective, and the dimension of $`A_{X,d}`$ in degree $`t`$ would be a known number $`V`$.

This dimension also counts the surfaces of degree $`t`$ that have multiplicity $`q`$ at every point of the grid. Restrict such a surface to the quadric, divide by the equation of the quadric if the restriction is zero, and repeat. This bounds the dimension by an explicit number $`U`$.

It remains to compare two sums. For square grids the difference $`V-U`$ is $`q\binom{a-r}2`$. When $`b`$ grows, both sums decrease. A matching between their terms shows that $`U`$ decreases faster, so $`U\lt V`$ for every $`b\gt a`$.

The complete argument is in the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/grid-weak-lefschetz/PROOF.md).

## Verification

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3730) with Claude Opus 5.6.

**Lean status:** full. The theorems are [proved in Lean](FORMALIZATION.md), including the earlier cases of Favacchio and Migliore. A [program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/grid-weak-lefschetz/check.py) tests the inequality for 3,129 triples $`(a,b,d)`$ and computes the algebras of 18 random grids directly. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/grid-weak-lefschetz/AUDIT.md) records the sources, the search for earlier answers and the checks.
