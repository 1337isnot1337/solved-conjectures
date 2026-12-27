# The growth constant for sparse curve systems

OpenAI Codex and Cinna Davis

**Research candidate for [Baader, Jörg and Kosanović, Question 1](https://arxiv.org/pdf/2510.14429v1#page=2).** On a closed orientable surface of genus $`g`$, let $`M(g,F)`$ be the largest size $`N`$ of a family of pairwise nonisotopic simple closed curves satisfying

```math
\sum_{\{\gamma,\eta\}}i(\gamma,\eta)\le F\binom N2 .
```

Here $`i`$ is the geometric intersection number, and the sum runs over unordered pairs of different curves. Write $`\mathrm{sysp}(g)=M(g,1)`$. With natural logarithms the proposed answer is

```math
\lim_{g\to\infty}\frac{\log\mathrm{sysp}(g)}{\sqrt g}=\pi\sqrt 2.
```

More generally, whenever $`gF/(\log g)^2\to\infty`$ and $`F/g\to0`$,

```math
\log M(g,F)=(\pi\sqrt 2+o(1))\sqrt{gF}.
```

This includes every fixed power $`F=g^\alpha`$ with $`-1<\alpha<1`$. The endpoint $`\alpha=1`$ and the superlinear regime in Question 2 are outside this asymptotic.

## Two arguments

* The [upper bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sparse-curve-systems/UPPER.md) is $`\pi\sqrt{2gF}+O(\log g)`$ for the logarithm, uniformly for $`0\lt F\le g`$. Put the whole family on one graph. Encode many curves together, using an orientation chosen separately for each one. An inversion in the encoding can see only two strands going the same way. In expectation this uses at most half the geometric crossings.
* The [lower bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sparse-curve-systems/LOWER.md) gives the matching lower constant already for $`gF\to\infty`$ and $`F/g\to0`$. Long geodesics on a fixed hyperbolic surface provide the pair statistics. Opening the curves and randomly lifting the arcs to a finite cover eliminates self-intersections for almost all the choices. Joining blocks with a restriction on endpoint order controls the extra crossings. Finally, disjoint families on a connected sum bring the average to the required value.

## Scope and checks

See [sources and comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sparse-curve-systems/SOURCES.md), the [review record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sparse-curve-systems/REVIEW.md) and the [research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3138). The written arguments have received independent internal checks. There is no Lean verification.
