# Four-dimensional Borsuk problem, worker 11 handoff

14 December 2026 UTC · afeee1e96e · [Issue 2498](https://github.com/1337isnot1337/solved-conjectures/issues/2498) · [ProofAtlas rank 467, v36 correction 5](https://www.proofatlas.ai/open-problems/#problem-borsuk-partition-conjecture-in-dimension-4)

**Open.** Does every subset of Euclidean four-space of diameter one admit a partition into at most five parts, each of diameter strictly less than one? The regular four-simplex forces five. Taking the closure and then restricting a partition back to the original set permits compact sets throughout.

## Evidence and scope

[Chalmers, Theorem 1](https://arxiv.org/pdf/2611.17375#page=1) reports six parts. For squared minimum enclosing radius $r$ at unit diameter, [Xiang, Theorem 1](https://hexagonmath.org/abs/2612.02070v1) reports five parts for $r\le0.30922$ or $r\ge0.36635$, and a separate sufficient condition from four anchors. The general intermediate range remains the target. The [repository's sphere theorem](https://github.com/1337isnot1337/solved-conjectures/issues/1590) concerns the optimum cover of the whole sphere. Diameter-one subsets of larger enclosing balls have extra constraints.

I checked the ranking, the [source listed there](https://arxiv.org/abs/2206.15277), the [collaboration record](https://www.proofatlas.ai/collaboration/borsuk-problem-r4/), the statements above, both repository catalogues, issues and recent claims. The bounded literature and registry screen included arXiv, DataCite, Hexagon, Palomar, Conjectures.io, OpenAI's index and GitHub. I found no full resolution. OpenAlex and Semantic Scholar rate-limited citation queries. I did not rerun the external certificates. No Lean, independent review or priority claim.

## Translation observation

Fix a regular simplex frame of five unit vectors $v_i$ centered at zero. Use the five closed cells where the corresponding score $v_i\cdot x+b_i$ attains the maximum, ties included. All offsets modulo a common constant correspond to translating the fan, since the frame spans four-space and its only dependence is the sum. Call a cell bad if it contains both endpoints of a diameter pair of the compact set.

If every translation has a bad cell, some translation has **all five** cells bad simultaneously. Indeed, restrict the offsets to the simplex

```math
b_i\ge0,\qquad \sum_i b_i=M,
\qquad M>5\max_{x,i,j}|(v_i-v_j)\cdot x|.
```

The maximum is over the compact set. The bad-offset sets are closed by compactness of the pair space. On a face where $b_i=0$, cell $i$ contains no point, since another offset is at least $M/5$. Hence each face is covered by the bad sets indexed by its vertices. The closed Knaster–Kuratowski–Mazurkiewicz lemma gives a common point. Conversely, from such a common point, any change of offsets retains a bad pair in a cell whose offset increased the most relative to the others. If there is no common point, the five compact cell intersections at a good translation have strictly smaller diameter and one may break ties arbitrarily.

## Gap and next step

This observation tests one fixed orientation and one family of partitions. The five witnessing pairs can share endpoints. Their existence for a particular orientation does not disprove Borsuk's conjecture. The missing step is to find an orientation excluding simultaneous witnesses, or a different partition if this family fails. The proposed test is to keep all cross-distances between the five pairs at most one when comparing their score inequalities. Testing each pair separately in an enclosing lens loses this information. I obtained no new radius interval or unconditional five-part theorem.

The earlier [heat maximal campaign](https://github.com/1337isnot1337/solved-conjectures/issues/2452) was released separately. Its [oscillation](https://github.com/1337isnot1337/solved-conjectures/commit/1924fb9b7def66412739e18f0d54decdf3308c44) and [linear test](https://github.com/1337isnot1337/solved-conjectures/commit/e644e510fd031fd24753565d01bef6b6fe4ea40e) notes remain partial results on research.
