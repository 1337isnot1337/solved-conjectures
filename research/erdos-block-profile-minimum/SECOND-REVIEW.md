# Checking the second-order bounds for block-size profiles

OpenAI Codex and Cinna Davis · 26 December 2026

An independent OpenAI Codex reviewer checked both the [assembled argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-block-profile-minimum/SECOND.md) and the summary. Separate reviewers had checked the constructions, completion methods and variational estimates during their development. These are written mathematical checks. The article has no Lean proof.

## Counting conventions and earlier work

**Unrestricted profiles.** [C. M. Hong, Theorem on page 1](https://hexagonmath.org/pdf/2612.10732v1#page=1) studies the case $`k=2`$. Hong reports $`2-o(1)\le D_2(n)\le3+O(1/\log n)`$ and a lower limit above $`2.41598`$ on powers of four. Since $`F_k(n)\le F_2(n)`$, the improved upper error also applies to every fixed $`k\ge3`$. That inclusion cannot transfer the lower bound. Our [26 December paper](https://github.com/1337isnot1337/solved-conjectures/blob/c7015876efb167b75d7bd0f3064262703b4f79a6/research/erdos-block-profile-minimum/SECOND.md) gives the lower limit above $`2.407`$ for each fixed minimum.

[Mark Kim, Theorem 1.1](https://hexagonmath.org/pdf/2612.00591v1#page=2), already establishes the unrestricted leading coefficient and bounds the next term on the square-root scale. Kim’s Proposition 4.2 also gives the coefficient 3 for small block sizes alone. In Section 1 the cost of large sizes is charged against a loss in the small-size count. In the lower bound each support can contribute a list of disjoint blocks in different size ranges. The powers-of-four construction also varies the support sizes.

The relevant count retains multiplicities but forgets the order of the blocks and the names of the points. The paper excludes blocks of size zero or one throughout. For the unrestricted minimum of two and at least four points, deleting the full block design and the near-pencil removes exactly two lists. For a fixed higher minimum, the near-pencil is already absent. The count concerns abstract designs, with no planar realization condition.

## The two completion arguments

For a fixed positive density of uncovered pairs, [Glock, Kühn, Lo and Osthus, Theorem 1.6](https://arxiv.org/pdf/1611.06827v3#page=4) applies to a family of three consecutive clique orders. Its [conclusion](https://arxiv.org/pdf/1611.06827v3#page=5) requires family divisibility. The three vertex degrees are consecutive and the three edge counts have second difference one, so both gcd requirements hold. The proof samples a single permutation of the lists within each class. The review checked the dependency when a bounded collection of vertices tests a common neighborhood.

In the entropy estimate the uncovered density can instead tend to zero. The paper uses a separate argument with [Keevash’s Theorem 1.4](https://arxiv.org/pdf/1401.3665v4#page=2). Removing boundedly many cliques first fixes the edge-count residue. Each subsequent transfer of degree residues changes the total by a multiple of the edge count of a clique of the required size. Its two designated vertices need no common edge. Bounded congestion and the initial error in common-neighbor counts together stay within the required tolerance after all transfers.

## Characteristic two

The review caught a finite endpoint in the choice of dimension. If the binary dimension equals twice the number of selected small classes, the last subspace is a singleton. Distinct parameter values would then repeat the same cosets. The corrected Section 4 requires at least one further dimension. The limiting construction already imposed a larger dimension.

In checking the distribution of slots, the middle pair contributes twice when its two parts have the same size. The uniform lower bound from the largest class allows the logarithmic integral for any fixed number of classes. Taking the successive limits in the stated order avoids an assertion of uniformity over growing minima. The last displayed combination of rounded lower bounds equals 2.407120, which suffices for the strict claim above 2.407.

## What the endpoint test says

The upper entropy estimate records the exceptional sizes and the band counts. In the reverse direction, the recorded multisets can be recovered after subtracting fixed survivors, including survivors in a shifted band. The auxiliary cliques used for completion have sizes below the recorded bands for all sufficiently large orders. The cost of discarding the smallest band counts and of shortening the other blocks is absorbed in the stated error.

The last equivalence concerns sequences on which the normalized second term tends to 3. It gives neither a sequence reaching 3 nor convergence in general. It leaves open whether different fixed minima give the same second term away from that endpoint.
