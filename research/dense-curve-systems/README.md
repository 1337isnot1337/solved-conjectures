# Curve systems with large average intersection

$`M(g,F)`$ is the largest number of pairwise non-isotopic simple closed curves on the closed orientable surface of genus $`g`$ whose average pairwise geometric intersection number is at most $`F`$. Baader, Jörg and Kosanović determined the order of $`\log M(g,g^\alpha)`$ for $`-1<\alpha\le1`$ and asked for the growth type when $`\alpha>1`$ ([arXiv:2510.14429v1](https://arxiv.org/pdf/2510.14429v1#page=2), Question 2, published in [IMRN 2026](https://doi.org/10.1093/imrn/rnag151)).

**Result.** If $`g\to\infty`$ and $`F/g\to\infty`$, then

```math
\log M(g,F)=(3+o(1))\,g\log(F/g).
```

For every fixed $`\alpha>1`$ this gives $`\log M(g,g^\alpha)=(3(\alpha-1)+o(1))\,g\log g`$. For fixed $`g`$ and $`F\to\infty`$ the order of $`M(g,F)`$ is $`F^{3g-3}`$. This also answers Question 3 of [Jörg](https://arxiv.org/pdf/2403.05148v1#page=27): on a closed hyperbolic surface of genus $`g`$, the crossing number of the $`k`$ simple closed geodesics of length at most $`L`$ has the exact order $`k^{2+1/(3g-3)}`$ for $`L\to\infty`$.

* [PROOF.md](PROOF.md) contains the complete proof.
* [checks/constants.py](checks/constants.py) checks some constants numerically, tests Lemma 5.1 on random parameters and builds the curve of Lemma 1.1 on random pants decompositions. It is not a part of the proof.

**Method.** The curves run along unit squares, one for each crossing, so the average intersection becomes an area. In the conformal class of this metric we cut the hyperbolic surface along its short geodesics and triangulate the rest with few vertices. A random curve of the family is described by at most $`6g-6+3\varepsilon(2g-2)`$ integers of typical size $`\sqrt{F/g}`$, up to a constant depending on $`\varepsilon`$. The lower bound uses multitwists of one curve.

**Status.** Claimed in [#3565](https://github.com/1337isnot1337/solved-conjectures/issues/3565). One independent AI reader (Claude Opus 5.6) read Sections 1 to 5 of the previous revision (SHA-256 `6912187d…`) in full and found no gap. This revision adds Corollary 5 and changes two sentences. A second reading is in progress. There is no Lean verification.
