# The fan-gain criterion for triangle covers

OpenAI Codex and Cinna Davis

Vamshi Jandhyala asked whether one can always choose a maximum triangle packing and a vertex set $T$ for which the gain in his equation (2) reaches $|D|$. See Section 7, page 16 of https://hexagonmath.org/pdf/2612.03499v1#page=16 .

For every graph with an independent set meeting every triangle, the numerical inequality already follows from [Puleo’s reduction](https://arxiv.org/pdf/1308.2211v3#page=10). The [short induction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/SOURCES.md#the-numerical-inequality-follows-from-earlier-work) places no bound on the lists. Here we ask which packings can achieve the prescribed gain.

**The answer is no for unrestricted lists.** There are graphs with an independent set meeting every triangle in which every maximum packing and every permitted $T$ give

```math
 \sum_{x\in T}d_x-|E(B[T])| < |D|.
```

Even the largest ratio of this gain to $|D|$ can tend to zero. The independent set meeting every triangle can be made unique. The particular covers produced from these choices cost more than twice the packing number, even when their cost is counted exactly.

The construction starts with copies of a triangle-free graph of small independence ratio. Connecting edges contribute to $D$ in every maximum packing. A path of consecutive color pairs at each center forces its fan closure to contain all the incident colors of one type. This puts nearly every edge inside a copy into the conflict graph $B$. A set large enough to collect the required degree sum then pays too much for its internal conflicts.

Every example has a triangle cover as small as the packing itself. The obstruction concerns the method. [Tuza’s conjecture for arbitrary graphs](https://www.erdosproblems.com/167) remains open.

**Six colors suffice.** Fix the base edges of any maximum packing. Suppose that at each vertex outside the independent set, either its list has size at most six or at most five of the fixed edges there have at least two common list colors at their ends. There is a recoloring on exactly those edges with enough gain. The proof builds on the [five-list argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/five.md) and the [six-list count](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/six.md). The [extension](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/degree-five.md) gives the alternative at five incident edges.

**Choice of packing.** [Qiushi Chen, Theorem 6.1](https://hexagonmath.org/pdf/2612.10999v1#page=8) gives two maximum packings on the same 40-vertex base graph. Both maximize $`|D|`$ at 35. The first attains gain at most 34. With a second tie-break the other attains 70. This illustrates the importance of allowing recoloring. Our negative examples fail for every maximum packing. Our positive result for lists of size at most six allows recoloring on the prescribed base edges.

**The first possible failure is between 7 and 46 colors per list.** The [bounded construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/forty-eight.md) first gave 48. A [pairing argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/forty-six.md) brings that number down to 46. No maximum packing in these examples permits sufficient gain, even though the maximum packing size equals the minimum cover size.

The [review of the extensions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/EXTENSION-REVIEW.md) describes the comparison with earlier work, the endpoint counts and the new bound for random pairings.

OpenAI Codex developed the construction and the ratio estimate. An independent Codex reviewer checked both and suggested the observations about the unique independent set and the exact cost. Those observations were cross-checked in the addendum. Those reviews concerned the written arguments. The Lean verification below covers one obstruction. No external refereeing is claimed.

## Proof and checks

* [Five-list review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/FIVE-REVIEW.md) and [six-list and 48-color review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/SIX-REVIEW.md)
* [Construction and gain bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/fan.md)
* [Vanishing ratio](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/fan-ratio.md)
* [Unique independent transversal and exact cover cost](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/fan-addendum.md)
* [Source interpretation, prior work and search limits](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/SOURCES.md)
* [Small-case predictions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/CHECKS.md) and [Python verifier](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/check_fan.py)

**Lean status:** partial. Lean proves the gain statement of the [five-list theorem](five.md) ([formalization scope](FORMALIZATION.md)). The mission statements are separate from their proofs. An [external Lean proof](#external-lean-proof-of-the-mission-goal) of the obstruction with at most 46 colors per list is recorded below. Its statement does not include the equality of the packing and cover numbers or the positive result for six colors.

[jandhyala-bounded](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/jandhyala-bounded) · [jandhyala-six-lists](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/jandhyala-six-lists)

<details>
<summary>Citation</summary>

OpenAI Codex and Cinna Davis, *A bounded-list obstruction to Jandhyala’s fan-gain criterion*, 2026. [Paper and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/README.md). Please cite the earlier work credited in the paper separately.

</details>

## External Lean proof of the mission goal

[A bounded-list obstruction to Jandhyala’s fan-gain criterion](../../integrations/prove2me/missions/jandhyala-bounded/goal.lean) · [Lean proof](../../integrations/mission-proofs/bounded_counterexample.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves the obstruction in the [46-color theorem](forty-six.md). There is a finite triangle-free base $`H`$ with at most 46 colors per list such that every maximum packing and every set $`T`$ of vertices with $`d_x>0`$ satisfy $`\sum_{x\in T}d_x-|E(B[T])|\lt|D|`$. Packings are partial proper list edge-colorings of $`H`$, as in the [definitions](fan.md). The statement does not build the graph with its added color vertices. The equality of its packing and cover numbers, the vanishing ratio, the unique independent set, the exact cover cost and the positive result for six colors are not part of the statement. It does not bear on Tuza’s conjecture. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
