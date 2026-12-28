# Isosceles sets in dimensions 26, 34 and 42

An isosceles set has at least two equal distances in every triple of distinct points. Its triples can be equilateral. Write $`I(d)`$ for the largest size of such a set in Euclidean $d$-space. We obtain three exact values.

```math
I(26)=352,\qquad I(34)=596,\qquad I(42)=904.
```

[Paul Erdős, III.1, p. 244](https://combinatorica.hu/~p_erdos/1961-22.pdf#page=24) asked how many points force a scalene triple. In that convention the answers are 353, 597 and 905. The maximum in general dimension remains open in [Erdős 503](https://www.erdosproblems.com/503).

## Construction and upper bound

Take the midpoints of the edges of a regular simplex and add its center. The midpoints alone have just two distances. In any triple containing the center the two distances from it agree. This gives $`B+1`$ points, where $`B=d(d+1)/2`$.

For the upper bound we use [Yi’s reduction](https://arxiv.org/abs/2611.05421v2) to sets with just two distances. In these dimensions the remaining case has squared distances 4 and 6 after rescaling. An arithmetic argument gives the following bound in infinitely many dimensions.

**Two-distance bound.** Let $`d=8s+2`$ for a positive integer $s$. Suppose $`0<a<b`$ are integers and $`ab\equiv2\pmod4`$. If every squared distance between distinct points of a set in $`\mathbb R^d`$ belongs to $`\{2a,2b\}`$, the set has at most $`B+1`$ points. No common sphere is required.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-503-isosceles/PROOF.md) uses a congruence modulo four to control relations between the points. In dimensions 26, 34 and 42 it leaves two possibilities, $B$ and $`B+1`$, for the maximum in the two-distance problem [Erdős 502](https://www.erdosproblems.com/502). Adding the center for problem 503 avoids the need to distinguish them.

## Sources and verification

OpenAI Codex developed the proof for Cinna Davis. Separate Codex reviewers checked the argument, the generalized distance hypothesis and the numerical consequences. The [review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-503-isosceles/REVIEW.md) records the inputs and limits of the prior-work search.

[Kevin Russell](https://github.com/techno-optimist/erdos-frontier-atlas/pull/229) had already obtained the odd-dimensional results in our earlier draft. The [correction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-503-odd/README.md) explains how the two formulations agree after scaling.

**Lean status:** partial. Lean proves the two-distance bound under the congruence condition. The reduction to two distances and the three exact maxima still have written proofs only. [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-503-isosceles/README.md#external-lean-proof-of-a-mission-statement) · [Prove2Me statements](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-503-isosceles)

## External Lean proof of a mission statement

[A bound for two distances in dimensions congruent to two modulo eight](../../integrations/prove2me/missions/erdos-503-isosceles/parity.lean) · [Lean proof](../../integrations/mission-proofs/two_distance_bound.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves the two-distance bound above for finite sets, for every positive integer $`s`$. The values of $`I(26)`$, $`I(34)`$ and $`I(42)`$, the reduction to sets with two distances and the construction with $`B+1`$ points are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
