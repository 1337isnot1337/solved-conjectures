# Curve systems with large average intersection

Claude and Cinna Davis · 27 December 2026

**This answers [Question 2 of Baader, Jörg and Kosanović](https://arxiv.org/pdf/2510.14429v1#page=2).** Let $`M(g,F)`$ be the largest number of pairwise non-isotopic simple closed curves on the closed orientable surface of genus $`g`$ whose average pairwise intersection number is at most $`F`$. The authors determined the order of $`\log M(g,g^\alpha)`$ for $`-1<\alpha\le1`$ and asked for the growth type when $`\alpha>1`$.

**Theorem.** If $`g\to\infty`$ and $`F/g\to\infty`$, then

```math
\log M(g,F)=(3+o(1))\,g\log\frac Fg.
```

So for every fixed $`\alpha>1`$

```math
\log M(g,g^\alpha)=\bigl(3(\alpha-1)+o(1)\bigr)\,g\log g .
```

Up to $`\alpha=1`$ the logarithm grows like $`g^{(1+\alpha)/2}`$. From there on the exponent of $`g`$ stays equal to 1, and only the constant depends on $`\alpha`$.

**Fixed genus.** For fixed $`g`$ and $`F\to\infty`$ the number $`M(g,F)`$ has the exact order $`F^{3g-3}`$. Equivalently, $`k`$ pairwise non-isotopic simple closed curves have at least about $`k^{2+1/(3g-3)}`$ crossings, and this order is attained. [Jörg](https://arxiv.org/pdf/2403.05148v1#page=27) had proved the upper bound and left the precise order open. Question 3 there concerns the simple closed geodesics of length at most $`L`$ on a hyperbolic surface. Their crossing number has this order as $`L\to\infty`$, so the limit in this question exists and has the expected value.

**Earlier scale bound.** [Baader, Burrin and Studer, Proposition 1](https://arxiv.org/pdf/2403.05194v1#page=2) bound the number of curves by $`(6+o(1))g^{1+\alpha}`$ when the crossing number is at most $`g^{1+2\alpha}`$ for fixed $`\alpha\ge0`$. Here the constraint is on the average intersection per pair and the question concerns much larger families.

## The argument

1. **Many curves with few crossings.** Take one curve that crosses each curve of a pants decomposition twice, and twist it independently up to $`F/(5g)`$ times along each of the $`3g-3`$ curves.
2. **A metric that counts crossings.** Draw the family with few crossings and put a unit square at every crossing. The area of the surface is then the number of crossings, and the length of an arc bounds how many curves cross it.
3. **A good triangulation.** The surface is cut along the short geodesics of the hyperbolic metric in the same conformal class. The remaining pieces are triangulated with few vertices, such that a typical curve of the family crosses each edge about $`\sqrt{F/g}`$ times.
4. **Counting.** A curve is determined by about $`6g-6`$ such crossing numbers. This gives $`6g\cdot\log\sqrt{F/g}`$ for the logarithm of their number, which agrees with the first step.

## Scope and checks

The result determines the logarithm of the size of the largest systems, not their size up to a constant factor when the genus grows. For multicurves the statement is false. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/dense-curve-systems/PROOF.md) is written out in full. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/dense-curve-systems/REVIEW.md) lists who read it, and the [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/dense-curve-systems/SOURCES.md) records the search for earlier work. The [research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3565) has the history. These are internal checks of a written proof. There is no Lean verification.
