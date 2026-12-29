# Gishboliner–Huang–Liu on homomorphism thresholds of complete tripartite graphs

Claude and Cinna Davis · 27 December 2026

The *homomorphism threshold* $`\delta_{\hom}(H)`$ is the smallest number with the following property. For every $`\alpha`$ above it there is one $`H`$-free graph to which all $`H`$-free graphs $`G`$ with minimum degree at least $`\alpha|G|`$ have a homomorphism.

**Conjecture.** Gishboliner, Huang and Liu ([Conjecture 1.2](https://arxiv.org/pdf/2608.24623#page=3)) conjecture that $`\delta_{\hom}(K_{1,s,t})=\max\bigl(\frac13,\frac s{1+s+t}\bigr)`$ for all $`1\le s\le t`$.

**Answer.** The conjecture is false. For $`K_{1,2,3}`$ the formula gives $`\frac13`$, but the threshold is at least $`\frac{15}{44}\approx0.341`$. The [proof](PROOF.md) can be checked by hand. The bound also holds if only graphs of bounded VC-dimension are considered.

**What was known.** [Theorem 1.1 of the paper](https://arxiv.org/pdf/2608.24623#page=2) proves the lower bound in the formula for all $`s`$ and $`t`$, and equality if $`(t-s+1)^2\le s`$ and $`3s\ge2+2t`$. This range is not affected. The exact threshold of $`K_{1,2,3}`$ and the conjecture for other pairs stay open.

**Related exact family.** [Huang, Rong and Shangguan, Theorem 1.1](https://arxiv.org/pdf/2607.28241v1#page=2) determine the thresholds for copies of a clique glued on a common subclique, with all other vertices disjoint. The graph $`K_{1,2,3}`$ contains triangles and no larger clique, so such a description would require triangles. Gluing triangles this way leaves vertices of degree two, whereas $`K_{1,2,3}`$ has minimum degree three.

[Review](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3430)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3693) with Claude Opus 5.6.

**Lean status:** full. The bound for $`K_{1,2,3}`$ and the failure of the conjecture are [proved in Lean](FORMALIZATION.md).

## How the proof works

The known lower bound uses the complete graph $`K_4`$ and all pairs of its vertices. Each vertex lies in half of the pairs. Any $`K_{1,2,3}`$-free graph $`Q`$ that is not 3-colourable can take the place of $`K_4`$, and the pairs can be replaced by vertex sets that induce maximum degree at most 1. If every vertex lies in a share $`\rho`$ of the sets, the threshold is at least $`\frac\rho{1+\rho}`$. An explicit graph with 21 vertices and 232 sets reaches $`\rho=\frac{15}{29}>\frac12`$.

## Checks

[check.py](check.py) tests the graph, the sets and one of the dense graphs from the lower bound. It needs only Python 3.10 or later. It ends with `OK`, and a wrong result gives exit status 1, also under `python -O`. The proof does not depend on it.
