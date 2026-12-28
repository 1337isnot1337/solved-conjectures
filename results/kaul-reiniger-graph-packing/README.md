# Kaul–Reiniger graph packing questions

OpenAI Codex and Cinna Davis, 27 December 2026

Two graphs of the same order pack when a bijection places the edges of one on nonedges of the other. Consider two disjoint triangles and a forest consisting of a three-leaf star and one other edge. They cannot pack. The two places beside the star center in its triangle must avoid all star leaves, but the two remaining vertices are adjacent. This is the smallest of a family missing from the examples in [Kaul and Reiniger’s Question 6](https://arxiv.org/pdf/2111.12762v1#page=3).

We classify all extremal pairs for the degree-sum theorem in that question and for the forest bound in [Question 7](https://arxiv.org/pdf/2111.12762v1#page=4). We also answer their question about logarithmic truncation. The proofs use repeated exchanges of the two labels at a conflicting edge.

## Degree sums

For graphs $`G,H`$ of order $`n`$, put $`b=\Delta(G)`$, take a degeneracy bound $`d`$ for $`H`$ and let $`S_j`$ denote the sum of the $`j`$ largest degrees. Kaul and Reiniger prove packing if $`S_b(H)+S_d(G)\lt n`$. At equality, **every pair with $`b,d\ge2`$ still packs**. The [full classification](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kaul-reiniger-graph-packing/DEGREE.md) describes the matching and [forest](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kaul-reiniger-graph-packing/FOREST.md) exceptions. In the higher-degree case, a single conflict gives a family of placements with an arbitrary permutation on $`db`$ positions. Reversing that conflict forces incompatible conditions on their neighborhoods.

## Excess leaves

Write $`\ell^*(H)`$ for the sum of the positive parts of the degrees minus two. Suppose $`H`$ is a forest and either $`n`$ is odd or $`b\ge2`$. At $`3b+\ell^*(H)=n+1`$ the [only failures](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kaul-reiniger-graph-packing/LEAF.md) occur when $`G`$ is a union of at least two triangles and $`H`$ consists of a star with $`n-3`$ leaves and a single edge, with an optional edge from a star leaf to one endpoint of that edge.

## How many degrees are needed?

In the [two separate degree-sum inequalities](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kaul-reiniger-graph-packing/TRUNCATION.md), retaining only logarithmically many degrees on the $`H`$ side fails even for connected graphs of equal maximum degree. Uniform constants require a positive fraction of $`b`$ terms, and that many suffice. A separate extension theorem shows when a prescribed placement of the highest-degree vertices can compensate for a shorter sum.

[Sources and independent reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kaul-reiniger-graph-packing/REVIEW.md) · [Finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kaul-reiniger-graph-packing/check.py) · [Original paper](https://doi.org/10.1007/s00493-022-4932-3)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) [formalized the written results](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kaul-reiniger-graph-packing/FORMALIZATION.md) with Claude Sonnet 5.6. **Lean status:** full. These results do not settle the [Bollobás–Eldridge–Catlin maximum-degree conjecture](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-bollob-s-eldridge-catlin-graph-packing-conjecture).
