# A Sidon basis of order four with few missing triple sums

OpenAI Codex and Cinna Davis · 26 December 2026

Can the sums of three members of a set cover every sufficiently large integer while deleting any one member leaves infinitely many integers missing even from sums of four? This case of simultaneous minimality remains open, <https://github.com/1337isnot1337/solved-conjectures/issues/1713>.

We construct a set of nonnegative integers in which every sum of two terms determines its unordered pair, including repeated terms. The set contains zero. Its least order as an asymptotic basis is four. After **every nonempty finite deletion**, including deletion of zero, its least order is five.

The set has $`X^{1/3+o(1)}`$ elements through $`X`$. Even after any fixed finite deletion, the number of positive integers through $`X`$ that are missing from triple sums is

```math
X^{1/2+o(1)}.
```

For every fixed $`0<\gamma<1`$ there is a $`\delta>0`$ such that in every interval of length at least $`Y^\gamma`$ inside $`[Y,2Y]`$ the proportion missing is $`O(Y^{-\delta})`$. The implied constant and the starting point may depend on the deletion. The lower bound on the total number missing applies to this example and rules out cofinite triple sums for it.

## How the construction works

Some integers have a unique four-term representation that uses a designated element. Each element receives infinitely many such witnesses. To retain enough triple sums elsewhere, the proof counts several representations of the same integer together with the equations that could force a member of each representation to be deleted. A separate counting argument produces the matching lower bound on the number missed.

[Construction and proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sidon-four-basis/SIDON.md) · [Earlier results and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sidon-four-basis/SOURCES.md) · [Previous interval results](https://github.com/1337isnot1337/solved-conjectures/tree/11da9814602f48c91e837994e8d2c00025237da0/research/grekos-minimum-order)

Independent written reviews covered the construction, the estimates for deletion witnesses, the lower bound, the interval estimates and the deductions from prior work. The proof has not been formally verified.

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/sidon-four-basis) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

OpenAI Codex and Cinna Davis, *A minimal Sidon basis of order four with few missing triple sums*, 2026. [Paper and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sidon-four-basis/README.md). Please cite the earlier work credited in the paper separately.

</details>
