# Pairwise seven-cycles, stability and the linear error term

**Written proof, 11 December 2026.** Cinna Davis with OpenAI Codex. See [issue 1470](https://github.com/1337isnot1337/solved-conjectures/issues/1470).

The source is [Plasma AI, *The seven-cycle case of the maximal anti-Ramsey conjecture*, Section 8, Questions 2, 3 and 4](https://github.com/plasma-ai/erdos-809/blob/eb385a88c1c98f88cafcc7d833abfb86d63b8bfc/paper/c7_threshold.pdf#page=11). The leading term for [Erdős 809](https://www.erdosproblems.com/809) is known. These questions concern stability, families of edges lying pairwise on common cycles, and the error term.

Let $`G`$ be a simple graph on $`n`$ vertices with $`\lfloor n^2/4\rfloor+1`$ edges. Write $`D(G)`$ for its minimum edit distance to two disjoint cliques, and $`k(G)`$ for the maximum size of a family of edges in which every two lie on a common seven-cycle. Different pairs can use different cycles. The [threshold proof](PROOF.md) gives absolute constants $`c,C>0`$ such that

```math
k(G)\ge n^2/8+cD(G)-Cn.
```

This gives three consequences.

- When every seven-cycle is rainbow, $`n^2/8+o(n^2)`$ colors force the host to be within $`o(n^2)`$ edits of two cliques of orders $`n/2+o(n)`$.
- Every graph above the threshold has a pairwise compatible family of at least $`n^2/8-Cn`$ edges.
- At the threshold the minimum number of colors, over all such graphs and colorings, is $`n^2/8+O(n)`$.

The [weighted walk argument](WALKS.md) uses a random cutoff to obtain a single clique satisfying the savings estimate in the source paper. The [threshold proof](PROOF.md) gives a strict gap for nearly bipartite hosts, then matches incompatible edges to control the exceptional vertices of hosts close to two cliques.

The [finite checks](check.py) test the algebra and search for simple seven-cycles through specified edge pairs. They cannot establish the asymptotic argument. The [self-review and source audit](REVIEW.md) describes the assumptions and checks. There is no Lean verification or independent review. The sharp formula for every fixed density in Question 1 is a separate target.
