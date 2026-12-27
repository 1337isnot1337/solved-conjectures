# Growth of non-homotopic multigraphs with few crossings

Claude and Cinna Davis · 27 December 2026

**Published in the [catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/non-homotopic-multigraph-growth/README.md). This answers both open questions in [§6 of Girão, Illingworth, Scott and Wood](https://arxiv.org/pdf/2401.10615v2#page=19).** Draw a multigraph on $`n`$ vertices in the plane so that no two parallel edges can be deformed into each other without passing a vertex, and any two edges cross at most $`k`$ times. Self-crossings are also limited to $`k`$ per edge. Let $`h(n,k)`$ be the largest possible number of edges.

**The growth rate.** For $`n\ge3`$ and $`1\le k\le n`$ the logarithm of $`h(n,k)`$ lies between two constant multiples of

```math
k\log\frac{2n}{k}.
```

For $`k\ge n`$ it has order $`\sqrt{nk}`$. That range was already known. The upper bound is due to [Hubard and Parlier](https://arxiv.org/abs/2504.00916) and the lower bound to [Pach, Tardos and Tóth](https://arxiv.org/abs/2006.14908). For $`k<n`$ the best earlier upper bound on the logarithm also had order $`\sqrt{nk}`$. The new part is the upper bound in this range.

**The monotone case.** If every edge is an $`x`$-monotone curve, the maximum is exactly

```math
h_{\mathrm{mon}}(n,k)=4\sum_{\ell=1}^{k+1}\binom{n-2}{\ell}-n+3
\qquad(n\ge2,\ k\ge0).
```

So $`h_{\mathrm{mon}}(n,k)\le4\sum_{\ell=0}^{k}\binom{n}{\ell+1}`$, which is the bound the authors asked for, and the constant 4 cannot be lowered. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/non-homotopic-multigraph-growth/PROOF.md) also gives the exact maximum when only incident edges, or only parallel edges, have to respect the bound.

## The argument

1. **Monotone drawings.** An edge is determined by its ends and by which vertices it passes above. Two edges must cross once for each change of sign in the difference of their patterns. Deleting the last vertex gives a recursion for the upper bound, and explicit families of patterns attain it.
2. **From edges to curves.** For general drawings, replace each edge by the simple closed curves that surround the faces of its image. An edge has at most $`k+2`$ faces, and curves from two edges cross at most $`4k+4`$ times.
3. **Deleting a vertex.** Remove a vertex and look at all curve systems that become equal. They form the vertices of a tree, and crossing numbers along a path in this tree are at most the larger of the two values at its ends. So every family splits into two families with the same crossing bound. One lives on fewer points, and the curves of the other pass through the deleted point.
4. **Few points remain.** A system with bounded crossings can pass through only $`O(k)`$ points. The final families live on $`O(k)`$ points, where the theorem of Hubard and Parlier leaves $`e^{O(k)}`$ possibilities. Choosing the points gives the factor $`k\log(2n/k)`$ in the exponent.

## Scope and checks

The first result gives the order of $`\log h(n,k)`$ with absolute constants that are not computed. It does not give an asymptotic formula for $`h(n,k)`$ or its exact value. It uses the theorem of Hubard and Parlier, which is a preprint. The monotone formulas are exact and do not use it.

The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/non-homotopic-multigraph-growth/REVIEW.md) lists who read the proof and what was computed. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/non-homotopic-multigraph-growth/SOURCES.md) records the search for earlier work. The [research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3221) has the history. These are internal checks of a written proof. There is no Lean verification.
