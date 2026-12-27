# Meet-distributive lattices with a quarter of their elements in one antichain

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

In a large finite distributive lattice only a small fraction of the elements can be pairwise incomparable. Jeff Kahn and Michael Saks proved this in 1987 in [*On the widths of finite distributive lattices*](https://doi.org/10.1016/0012-365X(87)90007-0). They conjectured (Conjecture 7.6) that the same holds for the larger class of meet-distributive lattices. These are the lattices of closed sets of finite convex geometries, such as the convex subsets of a finite set of points in the plane. With $`w(L)`$ for the size of the largest antichain, the conjecture says that

```math
\frac{w(L)}{|L|}\to0\qquad\text{as }|L|\to\infty\text{ over all meet-distributive lattices }L.
```

**This is false.** There are arbitrarily large meet-distributive lattices in which more than a quarter of all elements form an antichain.

## The counterexample

Fix $`r\ge1`$ and let $`m=3r-1`$. Take all sets $`K\subseteq\{1,\ldots,m\}`$ such that at most $`r-1`$ elements of $`K`$ are smaller than the largest number that is missing from $`K`$. Take also the full set $`\{1,\ldots,m\}`$. Order these sets by inclusion.

- The family is closed under intersection, and adding the largest missing number to a member gives another member. This makes it the family of closed sets of a convex geometry.
- It has exactly $`\binom m0+\binom m1+\cdots+\binom mr`$ members.
- It contains all sets with $`r-1`$ elements, and these form an antichain.
- For $`m=3r-1`$ each of these binomial coefficients is at most half of the next one. So the family has fewer than $`2\binom mr=4\binom m{r-1}`$ members.

For $`r=2`$ this is a lattice with 16 elements and an antichain of 5.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/meet-distributive-antichains/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/meet-distributive-antichains/REVIEW.md).

**Scope.** The same lattices turned upside down refute the statement for join-distributive lattices, that is, for antimatroids. We do not know the largest fraction that an antichain can have in large meet-distributive lattices. The lattices themselves are of a kind that Albano and Chornomaz studied in 2015 for a different reason. New is the remark about their antichains.

**Lean status.** Not formalized. The proof uses no computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3535).
