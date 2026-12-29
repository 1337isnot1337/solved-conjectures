# Liu and Mubayi’s conjecture on jumps below 4/9

**Related work.** [Ledesma Márquez](https://doi.org/10.5281/zenodo.25370845) reports a smaller non-jump near $`0.24041768`$ and intervals of non-jumps near $`0.24310448`$. The [18 December paper, p. 2](https://zenodo.org/records/25370845/files/erdos-837-nonjumps-2026-12-18.pdf#page=2) credits the earlier Davis–Codex construction for the marked chain and branching ideas. Its numerical estimates are separate. See the [theorem statements](https://github.com/AbrahamCete/erdos-837-lean/blob/a6031663ed9df8a16b42b973cc20ed2f5d253fb5/README.md). Neither example decides the endpoint $`2/9`$.

**Disproof.** For ordinary densities in simple 3-uniform hypergraphs, there is a non-jump strictly between $`0.33025`$ and $`0.331`$. Each of the intervals $`(0.4,0.405)`$ and $`(5/12,3/7)`$ contains a closed interval of positive length consisting entirely of non-jumps. Every density sufficiently close to $`4/9`$ from below is also a non-jump. Each conclusion contradicts the lower assertion of [Liu and Mubayi, Conjecture 1.2](https://arxiv.org/pdf/2605.13567v1#page=3).

[Below one third](CHAIN.md) · [Interval proof](PROOF.md) · [Tree estimates](TREE.md) · [Cut construction](CUTS.md) · [Sources and self-audit](REVIEW.md) · [Issue 1546](https://github.com/1337isnot1337/solved-conjectures/issues/1546)

A jump at a density would give a uniform improvement on a smaller subgraph whenever a sufficiently large graph exceeds that density by a fixed positive amount. To rule out a jump we construct weighted hypergraphs approaching the proposed threshold from above and take finite blow-ups.

## Three constructions

* A **chain** of finite 3-graphs gives the lowest example. The maximum decreases strictly with every extra step. The key is to force positive weight all the way down to the end, where a local replacement strictly improves the value. This argument includes a finite [rational polynomial certificate](chain_check.py).
* A **binary tree** gives the intervals. Replacing the descendants of one node by six leaves increases the optimum by an amount comparable to the cube of the mass at that subtree. The number of available positions doubles at each level. Bounds on how the mass divides imply that the smaller changes can collectively cover each larger one.
* The first construction written in this project gives a sequence of examples in $`(5/12,3/7)`$. It uses the tree to balance more and more **cuts** and a single additional edge to make the gain strict.

## Scope

The first non-jump for triples remains undetermined, including the question at $`2/9`$. The bounds above locate an example and two subintervals. They leave open the status of other densities in those ranges. Liu and Mubayi proved that $`4/9`$ is a non-jump. Combined with [Li and Liu, Theorem 1.1(iii)](https://arxiv.org/abs/2610.07049v2), the interval proof extends the known terminal interval strictly below $`4/9`$.

The written interval and cut arguments have optional [cross-checks](check.py). The chain proof uses an additional exact computation. These arguments have had no independent mathematical review or external refereeing.

## Lean verification

[`LiuMubayiNonjump.nonjump_intervals`](../../lean/Conjectures/MubayiResult.lean) proves all four conclusions above. The Lean proof uses finite trees and cones to obtain an interval inside $`(5/12,3/7)`$, strengthening the infinite sequence from the cut construction. The [verification record](https://github.com/1337isnot1337/solved-conjectures/issues/1546#issuecomment-7880160589) reports strict Lean compilation. See the [formalization notes](FORMALIZATION.md) for the proof and its scope.

If you use this construction, please cite [Cinna Davis](https://itsdavis.com/) and [the proof for triples](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/liu-mubayi-nonjump), with credit to Liu and Mubayi for the original conjecture and endpoint theorem. For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
