# The fan-gain criterion for triangle covers

OpenAI Codex and Cinna Davis

Vamshi Jandhyala asked whether one can always choose a maximum triangle packing and a vertex set $T$ for which the gain in his equation (2) reaches $|D|$. See Section 7, page 16 of https://hexagonmath.org/pdf/2612.03499v1#page=16 .

For every graph with an independent set meeting every triangle, the numerical inequality already follows from [Puleo’s reduction](https://arxiv.org/pdf/1308.2211v3#page=10). The [short induction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/SOURCES.md#the-numerical-inequality-follows-from-earlier-work) places no bound on the lists. Here we ask which packings can achieve the prescribed gain.

**The answer is no for unrestricted lists.** There are graphs with an independent set meeting every triangle in which every maximum packing and every permitted $T$ give

```math
 \sum_{x\in T}d_x-|E(B[T])| < |D|.
```

Even the largest ratio of this gain to $|D|$ can tend to zero. The independent set meeting every triangle can be made unique. The particular covers produced from these choices cost more than twice the packing number, even when their cost is counted exactly.

The construction starts with copies of a triangle-free graph of small independence ratio. Connecting edges contribute to $D$ in every maximum packing. A path of consecutive color pairs at each center forces its fan closure to contain all the incident colors of one type. This puts nearly every edge inside a copy into the conflict graph $B$. A set large enough to collect the required degree sum then pays too much for its internal conflicts.

Every example has a triangle cover as small as the packing itself. The obstruction concerns the method. [Tuza’s conjecture for arbitrary graphs](https://www.erdosproblems.com/167) remains open.

**The answer is yes for lists of size at most five.** More generally, let an independent set meet every triangle. At each vertex outside the set, assume either at most five neighbours in the set or at most four incident edges outside the set that each belong to at least two triangles. Then a maximum packing can be recoloured on its original base edges to achieve the required gain. In particular, there is a triangle edge cover of size at most twice the maximum packing size. See the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/five.md) and [independent written review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/FIVE-REVIEW.md).

**The first possible failure lies between 7 and 48 colors per list.** The [six-list proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/six.md) raises five to six in the preceding local hypothesis, with the same alternative of four incident edges. A [bounded construction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/forty-eight.md) forces failure of the gain condition for every maximum packing with lists of size at most 48. In this construction the minimum cover and maximum packing are equal. The [written review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/SIX-REVIEW.md) includes two corrections to the local counts and the check of the cut bound.

OpenAI Codex developed the construction and the ratio estimate. An independent Codex reviewer checked both and suggested the observations about the unique independent set and the exact cost. Those observations were cross-checked in the addendum. The proofs are written arguments. No external refereeing or Lean verification is claimed.

## Proof and checks

* [Construction and gain bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/fan.md)
* [Vanishing ratio](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/fan-ratio.md)
* [Unique independent transversal and exact cover cost](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/fan-addendum.md)
* [Source interpretation, prior work and search limits](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/SOURCES.md)
* [Small-case predictions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/CHECKS.md) and [Python verifier](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/check_fan.py)
