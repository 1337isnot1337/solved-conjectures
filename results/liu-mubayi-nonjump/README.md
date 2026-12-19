# Liu and Mubayi’s conjecture on jumps below 4/9

**Disproof.** For ordinary densities in simple 3-uniform hypergraphs, there is a non-jump strictly between $`0.33025`$ and $`0.331`$. In addition, a nondegenerate interval inside $`(0.4,0.405)`$ and a left neighborhood of $`4/9`$ consist of non-jumps. Each conclusion contradicts the lower assertion of [Liu and Mubayi, Conjecture 1.2](https://arxiv.org/pdf/2605.13567v1#page=3).

[Below one third](CHAIN.md) · [Interval proof](PROOF.md) · [Tree estimates](TREE.md) · [Cut construction](CUTS.md) · [Sources and self-audit](REVIEW.md) · [Issue 1546](https://github.com/1337isnot1337/solved-conjectures/issues/1546)

A jump at a density would give a uniform improvement on a smaller subgraph whenever a sufficiently large graph exceeds that density by a fixed positive amount. To rule out a jump we construct weighted hypergraphs approaching the proposed threshold from above and take finite blow-ups.

## Three constructions

* A **chain** of finite 3-graphs gives the lowest example. The maximum decreases strictly with every extra step. The key is to force positive weight all the way down to the end, where a local replacement strictly improves the value. This argument includes a finite [rational polynomial certificate](chain_check.py).
* A **binary tree** gives the intervals. Replacing the descendants of one node by six leaves increases the optimum by an amount comparable to the cube of the mass at that subtree. The number of available positions doubles at each level. Bounds on how the mass divides imply that the smaller changes can collectively cover each larger one.
* The first construction written in this project gives a sequence of examples in $`(5/12,3/7)`$. It uses the tree to balance more and more **cuts** and a single additional edge to make the gain strict.

## Scope

The first non-jump for triples remains undetermined, including the question at $`2/9`$. The two short numerical windows above locate one example and a subinterval respectively. We do not claim that either entire window consists of non-jumps. Liu and Mubayi proved that $`4/9`$ is a non-jump. Combined with [Li and Liu, Theorem 1.1(iii)](https://arxiv.org/abs/2610.07049v2), the interval proof extends the known terminal interval strictly below $`4/9`$.

The interval and cut proofs are written arguments with optional [cross-checks](check.py). The chain proof uses an additional exact computation. None has had independent mathematical review or external refereeing.

**Lean status:** partial. [`LiuMubayiNonjump.lean`](../../lean/Conjectures/LiuMubayiNonjump.lean) proves the chain theorem, the non-jump between $`0.33025`$ and $`0.331`$, including the Frankl–Rödl criterion and the certificate, using only the standard axioms. The interval and cut results are not formalized. See the [formalization scope](FORMALIZATION.md).

If you use this construction, please cite [Cinna Davis](https://itsdavis.com/) and [the proof for triples](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/liu-mubayi-nonjump), with credit to Liu and Mubayi for the original conjecture and endpoint theorem. For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
