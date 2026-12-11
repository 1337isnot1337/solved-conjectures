# The sharp seven-cycle density curve and stability at the threshold

**Written proof, 11 December 2026.** Cinna Davis with OpenAI Codex. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1470) · [Source and self-review](REVIEW.md) · [Finite checks](check.py)

This answers **Questions 1–5** in [Plasma AI, *The seven-cycle case of the maximal anti-Ramsey conjecture*, Section 8](https://github.com/plasma-ai/erdos-809/blob/eb385a88c1c98f88cafcc7d833abfb86d63b8bfc/paper/c7_threshold.pdf#page=11). The leading threshold asymptotic of [Erdős 809](https://www.erdosproblems.com/809) was already known.

For a simple graph $`G`$, let $`k(G)`$ be the largest size of a family of edges in which every pair lies on a common seven-cycle. Different pairs may use different cycles. Every coloring making all seven-cycles rainbow needs at least $`k(G)`$ colors.

## At a fixed density above one quarter

Fix $`1/4\lt q\lt1/2`$. Let $`s\in(0,1/2)`$ satisfy $`q=1/2-3s^2+4s^3`$. Over all $`n`$-vertex graphs with $`\lfloor qn^2\rfloor`$ edges, both the minimum of $`k(G)`$ and the minimum number of colors are

```math
(q-s^3)n^2+o(n^2).
```

The [density proof](WALKS.md) uses a random ordering from exponential waiting times, followed by a scaling argument that enlarges a vertex set whenever a weight constraint becomes tight. This proves that the five-clique construction of Plasma AI is asymptotically optimal, even for the pairwise family question.

## One edge above the bipartite threshold

For $`e(G)=\lfloor n^2/4\rfloor+1`$, let $`D(G)`$ be the minimum number of edits to two disjoint cliques on the same vertex set. The [threshold proof](PROOF.md) gives absolute constants $`c,C>0`$ such that

```math
k(G)\ge n^2/8+cD(G)-Cn.
```

It follows that near-optimal colorings force the host to be within $`o(n^2)`$ edits of two cliques of orders $`n/2+o(n)`$. Every graph with more than $`\lfloor n^2/4\rfloor`$ edges has a pairwise compatible family of size at least $`n^2/8-Cn`$. At the threshold the minimum palette size is $`n^2/8+O(n)`$.

The proof first separates nearly bipartite graphs by a constant gap. A matching of incompatible edge pairs then accounts for the individual vertices outside two nearly complete subgraphs.

## Verification

Run `python3 check.py` here for supplementary finite checks. These include an exhaustive small weighted-graph calculation, algebra checks and direct searches for seven-cycles through specified edge pairs. The general argument is written mathematics, without independent review, peer review or Lean verification. The [spectral cleaning proof](CLEANING.md) supplies the method requested in Question 5, avoiding Szemerédi’s regularity lemma. This part is qualitative.
