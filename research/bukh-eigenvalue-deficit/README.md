# Bukh’s question on the second term in graph eigenvalue multiplicity

OpenAI Codex and Cinna Davis, 27 December 2026 · [Issue 3319](https://github.com/1337isnot1337/solved-conjectures/issues/3319)

A fixed totally real algebraic integer $`\lambda`$ of degree $`d>1`$ can occur at most $`n/d`$ times as an adjacency eigenvalue of a simple graph on $`n`$ vertices. All its conjugates must occur equally often. The [construction for Conjecture 5](https://github.com/1337isnot1337/solved-conjectures/blob/645ded3b04f97e40016e0ed6d1199f6d3c9689e5/research/bukh-graph-multiplicity/RATE.md) comes within $`O_\lambda(n/\log n)`$ of this bound for every such $`\lambda`$.

How much of a gap is unavoidable? [Boris Bukh, Section 7](https://arxiv.org/pdf/1508.00145v5#page=23), asked for an example with a gap at least a positive constant times $`\sqrt n`$. We prove that **the logarithmic error is sharp**. For instance, the maximum multiplicity at $`2\cos(2\pi/21)`$ is
```math
 \frac n6-\Theta(n/\log n).
```
The same order of deficit holds for infinitely many other fixed eigenvalues. In degree two the answer depends only on the sum of the two conjugates. The gap stays bounded when that sum is $`-2,-1`$ or $`0`$, and has order $`\sqrt n`$ otherwise.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/bukh-eigenvalue-deficit/DEFICIT.md) uses integrality of matrix powers. If too few eigenvalues are exceptional, the projection of a binary vector onto their space can be described at bounded precision using very few bits. We show that the other eigenvalues would then give a monic integer polynomial with a root between each consecutive pair of conjugates. For the degree-six example such a polynomial does not exist.

[Sources and scope](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/bukh-eigenvalue-deficit/PRIOR-ART.md) · [Review and checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/bukh-eigenvalue-deficit/REVIEW.md) · [Original multiplicity construction](https://github.com/1337isnot1337/solved-conjectures/blob/645ded3b04f97e40016e0ed6d1199f6d3c9689e5/research/bukh-graph-multiplicity/README.md)

Written proof. No Lean formalization.
