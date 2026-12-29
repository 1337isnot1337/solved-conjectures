# Gishboliner–Huang–Liu Conjecture 1.2 fails for $`K_{1,2,3}`$

**Status, 27 December 2026.** Unreviewed draft. Claim: [issue 3430](https://github.com/1337isnot1337/solved-conjectures/issues/3430).

The *homomorphism threshold* $`\delta_{\hom}(H)`$ is the smallest number with the following property. For every $`\alpha`$ above it there is one $`H`$-free graph to which all $`H`$-free graphs $`G`$ with minimum degree at least $`\alpha|G|`$ have a homomorphism.

**Related exact family.** [Huang, Rong and Shangguan, Theorem 1.1](https://arxiv.org/pdf/2607.28241v1#page=2) determine the thresholds for copies of a clique glued on a common subclique, with all other vertices disjoint. The graph $`K_{1,2,3}`$ contains triangles and no larger clique, so such a description would require triangles. Gluing triangles this way leaves vertices of degree two, whereas $`K_{1,2,3}`$ has minimum degree three.

**Conjecture.** Gishboliner, Huang and Liu ([Conjecture 1.2](https://arxiv.org/pdf/2608.24623#page=3)) conjecture that $`\delta_{\hom}(K_{1,s,t})=\max\bigl(\frac13,\frac s{1+s+t}\bigr)`$ for all $`1\le s\le t`$.

**Answer.** No. For $`K_{1,2,3}`$ the formula gives $`\frac13`$, but the threshold is at least $`\frac{15}{44}\approx0.341`$. The [proof](PROOF.md) can be checked by hand.

**Idea.** The known lower bound uses the complete graph $`K_4`$ and random pairs of its vertices. Each vertex lies in such a pair with probability $`\frac12`$. Any graph $`Q`$ that is not 3-colourable can take the place of $`K_4`$, and pairs can be replaced by sets that induce maximum degree 1. If each vertex is covered with probability $`\rho`$, the threshold is at least $`\frac\rho{1+\rho}`$. An explicit graph with 21 vertices reaches $`\rho=\frac{15}{29}`$.

[check.py](check.py) tests the finite part. It needs only Python 3.10 or later.
