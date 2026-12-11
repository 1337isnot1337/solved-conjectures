# Liu and Mubayi’s conjecture on jumps below 4/9

**Disproof.** Infinitely many numbers strictly between $`5/12`$ and $`3/7`$ are non-jumps for simple 3-uniform hypergraphs. Since $`3/7\lt4/9`$, this contradicts [Liu and Mubayi, Conjecture 1.2](https://arxiv.org/pdf/2605.13567v1#page=3).

[Proof](PROOF.md) · [Tree lemma](TREE.md) · [Source comparison and self-audit](REVIEW.md) · [Exact checks](check.py) · [Issue 1546](https://github.com/1337isnot1337/solved-conjectures/issues/1546)

A jump at a density would give a uniform improvement on a smaller subgraph whenever a sufficiently large graph exceeds that density by a fixed positive amount. The examples here rule out any such uniform improvement at a strictly increasing sequence of densities below $`4/9`$.

## Construction

One part of the graph contains a rooted binary tree. Near its optimal value, each of the first several tree vertices must carry a definite fraction of the weight. Those vertices prescribe different cuts of a second part. Balancing successive cuts halves the mass left in a smaller and smaller set. A single triple in the last set gives a positive gain. The estimates prove that the largest possible gain tends to zero.

The argument leaves open the smallest non-jump for triples, including the question at $`2/9`$. Liu and Mubayi proved that $`4/9`$ is a non-jump. [Li and Liu, Theorem 1.1(iii)](https://arxiv.org/abs/2610.07049v2) settle the upper-interval assertion.

This is a written proof with optional exact cross-checks. There has been no independent review, external refereeing or Lean verification.
