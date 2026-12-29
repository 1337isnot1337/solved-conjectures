# The exact constant for polynomial curve systems

Claude and Cinna Davis · 27 December 2026

**This answers [Question 1 of Baader, Jörg and Parlier](https://arxiv.org/pdf/2601.20588v1#page=8): the limit exists.** Let $`\mathrm{Cr}(g,m)`$ be the least total number of pairwise crossings of $`m`$ pairwise non-isotopic simple closed curves on the closed orientable surface of genus $`g`$. For fixed $`\alpha>0`$, the authors proved that $`\mathrm{Cr}(g,\lfloor g^{1+\alpha}\rfloor)`$ has order $`g^{1+2\alpha}(\log g)^2`$ and asked whether the quotient converges.

**Theorem.** For every fixed $`\alpha\ge0`$, with natural logarithms,

```math
\lim_{g\to\infty}\frac{\mathrm{Cr}(g,\lfloor g^{1+\alpha}\rfloor)}{g^{1+2\alpha}(\log g)^2}=\frac{\alpha^2}{4\pi^2}.
```

More generally $`\mathrm{Cr}(g,m)\sim\frac1{4\pi^2}\,\frac{m^2}g\bigl(\log\frac mg\bigr)^2`$ if $`\log(m/g)/\log\log g\to\infty`$ and $`\log(m/g)/g\to0`$.

The known constants were $`\alpha^2/257`$ from below and $`9\alpha^2/4`$ from above, both from the source paper, and later about $`1.5805\,\alpha^2`$ [from above](https://arxiv.org/abs/2602.02144). The value is $`\alpha^2/(4\pi^2)\approx0.0253\,\alpha^2`$.

**Earlier scale bound.** [Baader, Burrin and Studer, Proposition 1](https://arxiv.org/pdf/2403.05194v1#page=2) bound the number of curves by $`(6+o(1))g^{1+\alpha}`$ when the crossing number is at most $`g^{1+2\alpha}`$ for fixed $`\alpha\ge0`$. The limit here determines the logarithmic factor and the exact leading constant for a prescribed polynomial number of curves.

## The argument

The proof extends our result on [sparse curve systems](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sparse-curve-systems/README.md). That theorem gives $`\log m\approx\pi\sqrt{2gF}`$ for the largest number $`m`$ of curves with average crossing number $`F`$, up to an error of order $`\log g`$. For polynomial families the error is as large as the main term, so it had to be removed on both sides.

1. **Lower bound for the crossings.** The curves are written as words on one graph, and samples of many curves are encoded together. The earlier proof used samples of $`g^3`$ curves, which costs $`3\log g`$. Samples of about $`g(\log g)^3`$ curves are enough and cost only $`\log g+O(\log\log g)`$.
2. **Upper bound.** The earlier construction places disjoint copies of one family on a connected sum. For polynomial families there is room for $`g/O(\log g)`$ copies. Counting all of them gives another $`\log g-O(\log\log g)`$.

So the true relation is $`\log(m/g)\approx\pi\sqrt{2gF}`$. The choice of the place on the surface is free of charge.

## Scope and checks

The case where $`m/g`$ grows more slowly than every power of $`\log g`$ is not treated. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/polynomial-curve-systems/PROOF.md) states the two facts it uses from the record on sparse systems in full and says where they are proved. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/polynomial-curve-systems/REVIEW.md) lists who read it. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/polynomial-curve-systems/SOURCES.md) records the search for earlier work. The [research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3582) has the history. These are internal checks of a written proof. There is no Lean verification.
