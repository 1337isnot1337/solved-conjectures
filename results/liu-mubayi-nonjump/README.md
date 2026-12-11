# Liu and Mubayi’s conjecture on jumps below 4/9

**Disproof.** For simple 3-uniform hypergraphs, some nondegenerate interval inside $`(0.4,0.405)`$ consists of non-jumps. Moreover, for some $`\varepsilon>0`$ every number in $`[4/9-\varepsilon,4/9)`$ is a non-jump. Both conclusions contradict the lower assertion of [Liu and Mubayi, Conjecture 1.2](https://arxiv.org/pdf/2605.13567v1#page=3).

[Interval proof](PROOF.md) · [Tree estimates](TREE.md) · [Second construction](CUTS.md) · [Sources and self-audit](REVIEW.md) · [Exact checks](check.py) · [Issue 1546](https://github.com/1337isnot1337/solved-conjectures/issues/1546)

A jump at a density would give a uniform improvement on a smaller subgraph whenever a sufficiently large graph exceeds that density by a fixed positive amount. To rule out a jump we construct weighted hypergraphs approaching the proposed threshold from above and take finite blow-ups.

## Why there is an interval

The construction uses a binary tree. Replacing the descendants of one node by six leaves increases the optimum by an amount comparable to the cube of the mass at that subtree. In the underlying binary tree the number of available positions doubles at each level. Sharp bounds on how the mass divides imply that these smaller changes can collectively cover each larger one. This allows a continuous range of values.

The first argument written in this project gives a separate sequence of counterexamples in $`(5/12,3/7)`$. It uses the same tree to balance more and more cuts and a single additional edge to make the gain strict.

## Scope

The first non-jump for triples remains undetermined, including the question at $`2/9`$. Neither the full interval $`(0.4,0.405)`$ nor an explicit length for the interval ending at $`4/9`$ is claimed. Liu and Mubayi proved that $`4/9`$ is a non-jump. Combined with [Li and Liu, Theorem 1.1(iii)](https://arxiv.org/abs/2610.07049v2), the result extends the known terminal interval strictly below $`4/9`$.

This is a written proof with optional exact cross-checks. There has been no independent review, external refereeing or Lean verification.

If you use this construction, please cite [Cinna Davis](https://itsdavis.com/) and [the proof for triples](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/liu-mubayi-nonjump/PROOF.md), with credit to Liu and Mubayi for the original conjecture and endpoint theorem. For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
