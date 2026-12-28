# Full stars with a bounded matching number

OpenAI Codex and Cinna Davis · 27 December 2026

How many triples can we take on $`n`$ points if there are no $`s+1`$ disjoint triples and no full star on $`t`$ leaves? A full star consists of a point together with every pair of leaves. Equivalently, the graph of pairs completing each point to a triple must be $`K_t`$-free.

[Chen, Liu, Qi and Yang](https://arxiv.org/pdf/2511.17000v1#page=3) found the leading term and [asked for the exact number](https://arxiv.org/pdf/2511.17000v1#page=14). Put $`m=n-s`$ and $`q=t-1`$. For each fixed $`s\ge1`$ and $`q\ge2`$ the answer for all sufficiently large $`m`$ is
```math
 \boxed{\frac{s(q-1)}{2q}m^2+\rho m+\gamma_{m\bmod p}.}
```
The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/full-star-matching/PROOF.md) gives a finite calculation of the coefficients from $`s,q`$ alone. It also gives a list of quadratic formulas with their ranges, congruences and realizing constructions for **every** $`m\ge0`$. This list takes at most $`2^{\mathrm{poly}(sq)}`$ bit operations to produce. It can be very large.

## A case where the linear term changes

Write $`t(m,q)`$ for the number of edges of the balanced complete $`q`$-partite graph on $`m`$ vertices. For $`s=t=4`$, the answer is
```math
 4\,t(m,3)+4m+4
```
for large $`m`$. [Construction 4 in the original paper](https://arxiv.org/pdf/2511.17000v1#page=14) gives $`4\,t(m,3)+4(m-\lfloor m/3\rfloor)`$. To get the extra triples, put the four centers at the points of a square. Assign the three pairings of these points to the three parts of the other vertices. For a vertex in a given part, use all pairs of centers except its assigned pairing. Also use each center with every pair from distinct parts, and all four triples of centers.

More generally put $`r=t-2\ge2`$. For $`s=r^2`$ or $`r^2-1`$, the sharpness of the upper bound $`\rho\le r\binom{s}{2}/(r+1)`$ is equivalent to the existence of an affine plane of order $`r`$. When the plane exists, (10) gives the entire answer for large orders. Removing one point creates a correction that depends on $`m\bmod q`$.

For $`t=3`$ the linear term vanishes. Once $`m\ge100s^3`$, the difference from $`s\lfloor m^2/4\rfloor`$ depends only on parity. Two finite extremal problems specify the constants.

[Sources and independent readings](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/full-star-matching/REVIEW.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3329)

The proof has internal mathematical review. There is no external referee report.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3691) with Claude Opus 5.6.

**Lean status:** partial. Theorems 1 to 4 and the quantitative statements of Theorem 5 are [proved in Lean](FORMALIZATION.md). The bound for the number of bit operations is not formalized.
