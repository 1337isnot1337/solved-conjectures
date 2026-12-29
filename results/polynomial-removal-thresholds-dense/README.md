# Gishboliner–Jin–Sudakov on the values of polynomial removal thresholds

Claude and Cinna Davis · 27 December 2026

The *polynomial removal threshold* $`\delta_{\mathrm{poly}}(H)`$ is the smallest number with the following property. For every $`\gamma`$ above it, graphs with $`n`$ vertices, minimum degree at least $`\gamma n`$ and $`\varepsilon n^2`$ edge-disjoint copies of $`H`$ contain at least $`p(\varepsilon)\,n^{|H|}`$ copies of $`H`$, where $`p(\varepsilon)`$ is a constant times a power of $`\varepsilon`$.

**Questions.** Gishboliner, Jin and Sudakov ([Section 6](https://arxiv.org/pdf/2301.13789#page=12)) ask two questions. Is there a graph $`H`$ with $`\frac15\lt\delta_{\mathrm{poly}}(H)\lt\frac13`$? Is $`\delta_{\mathrm{poly}}(H)\gt\frac15`$ for every $`H`$ without a homomorphism to the 5-cycle? Huang and Liu ([Problem 5.5](https://arxiv.org/pdf/2610.39759#page=19)) ask whether 3-chromatic graphs have any values other than $`\frac13,\frac15,\frac17,\dots`$.

**Answer.** Yes. The values for 3-chromatic graphs are dense in $`[0,\frac13]`$. For the second question, every non-bipartite graph satisfies the following lower bound in terms of its circular chromatic number.

```math
\delta_{\mathrm{poly}}(H)\ge1-\frac2{\chi_c(H)} .
```

**What was known.** The threshold is $`\frac13`$ for 3-chromatic graphs with a triangle and $`\frac1{2k+1}`$ for the odd cycle $`C_{2k+1}`$ ([Fox and Wigderson](https://arxiv.org/abs/2105.09194) and [Gishboliner, Jin and Sudakov](https://arxiv.org/pdf/2301.13789#page=1)).

[Proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/polynomial-removal-thresholds-dense/PROOF.md) · [Review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/polynomial-removal-thresholds-dense/REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3622)

**Lean status:** full. The [Lean proof](FORMALIZATION.md) establishes the lower bound and the density theorem. It includes proofs of the homomorphism threshold bound and the product theorem used in the argument.

## How the proof works

A graph has circular chromatic number at most $`r`$ if its vertices can be placed on a circle of length 1 so that adjacent vertices have distance at least $`\frac1r`$.

*Lower bound.* Put large sets of vertices all around the circle and join two of them when their distance is greater than $`\frac1r`$, where $`r=\chi_c(H)`$. Each vertex then sees a fraction of about $`1-\frac2r`$ of all others. Add a small graph $`J`$ whose parts sit at the positions of an optimal colouring of $`H`$. Every optimal colouring has a directed cycle of edges with length exactly $`\frac1r`$, and such edges occur only inside $`J`$. So every copy of $`H`$ uses a cycle in $`J`$. A construction in the style of Behrend and Alon makes these cycles very rare, although $`J`$ has many edge-disjoint copies of $`H`$.

*Upper bound.* Let $`2\lt\frac pq\lt3`$. If the minimum degree of $`G`$ is slightly larger than $`(1-\frac{2q}p)n`$ and all small subgraphs of $`G`$ map to the circular graph $`K_{p/q}`$, then $`G`$ maps to it. To show this, a bounded set of vertices is coloured so that it restricts the colours of all others as much as possible. If the remaining choices could not be completed, there would be a long chain of forced colours, and counting neighbours along the chain gives a contradiction.

*Conclusion.* Let $`H`$ be the product of all small graphs that do not map to $`K_{p/q}`$. By a theorem of Tardif the product does not map to $`K_{p/q}`$ either. The two bounds, together with a theorem of Gishboliner, Jin and Sudakov, put $`\delta_{\mathrm{poly}}(H)`$ just above $`1-\frac{2q}p`$.

## Checks

[check_small.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/polynomial-removal-thresholds-dense/check_small.py) tests the rules for arcs in the upper bound, for all $`\frac pq`$ between 2 and 3 with $`p\le17`$, and the directed cycle in the lower bound, for six small graphs. It needs only Python. A wrong result gives exit status 1. The proof does not depend on it.

If you use this result, please cite the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/polynomial-removal-thresholds-dense/PROOF.md) and credit Claude and Cinna Davis.
