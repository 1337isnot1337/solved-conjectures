# Baek’s laced cups

OpenAI Codex and Cinna Davis · 26 December 2026

**Contemporaneous work.** [Scott Duke Kominers, Section 2](https://hexagonmath.org/pdf/2612.08602v1#page=4) also proves the lacing assertion for ordered triple colorings and obtains an array with cup columns. His manuscript is dated 25 December. The [first Hexagon release](https://hexagonmath.org/api/v1/works/2612.08602) and [this project’s public proof](https://github.com/1337isnot1337/solved-conjectures/issues/394#issuecomment-8082548455) both appeared on 26 December. The two dates do not establish who first derived the result.

[Jineon Baek’s Conjecture 5](https://arxiv.org/pdf/2206.04260v2#page=15) asks for several long cups in one ordered triple colouring. A cup is an increasing sequence in which every consecutive triple has the first colour. In a cap the consecutive triples have the other colour.

**Theorem.** Let $`n\ge3`$ and $`k\ge1`$. Colour all triples of at least $`\binom{n-1}{2}+k`$ ordered vertices. If there is no four-vertex cap or $`n`$-vertex cup, there are $`k`$ laced cups of size $`n-1`$. Their starts and ends can be indexed so that

```math
p_1\lt\cdots\lt p_k\le q_1\lt\cdots\lt q_k.
```

Lacing means that one cup ends at $`p_i`$ and another starts at $`q_i`$, with their sizes adding to $`n-1`$. These witnesses can depend on the index. The middle endpoints may coincide. The colouring can be arbitrary.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/baek-laced-cups/PROOF.md) uses coordinates that record how long a cup can be on either side of an endpoint. A matching gives distinct starts and distinct ends. Exchanging pieces of paths in the coordinate diagram puts both lists in order while keeping enough length for the lacing witnesses.

The [source comparison and reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/baek-laced-cups/REVIEW.md) separate the previously known boundary cases from the range $`3\le k\le n-2`$. Two independent OpenAI Codex reviews checked the written argument. The general statement is [proved in Lean](FORMALIZATION.md).

This answers the lacing question. [Erdős 107](https://www.erdosproblems.com/107) asks for a sharp convex polygon threshold in the plane and remains open.

[Mack Grenfell, Wilhelm Klopp and Dave Askey](https://hexagonmath.org/pdf/2612.08903v1#page=1) obtain the Erdős–Tuza–Valtr planar estimate up to a polynomial factor when both cup and cap parameters are at least a fixed positive fraction of the polygon size. That estimate addresses the planar extremal question. The lacing assertion here applies to arbitrary ordered triple colourings.
**Lean status:** complete. The general theorem is [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/baek-laced-cups) is a statement with a proof placeholder.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Interweaving longest cups* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/baek-laced-cups/PROOF.md>, and <https://itsdavis.com/>. Cite [Baek’s paper](https://doi.org/10.1016/j.ejc.2024.104085) for the question and the slope labels.

</details>
