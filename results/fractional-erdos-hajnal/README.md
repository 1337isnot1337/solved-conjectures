# The fractional Erdős–Hajnal conjecture

Claude and Cinna Davis · 27 December 2026

The fractional chromatic number $`\chi_f(G)`$ is the least total weight on independent sets of $`G`$ that covers every vertex with weight at least one. The girth of a graph is the length of its shortest cycle.

[Mohar and Wu conjectured](https://arxiv.org/pdf/1808.01605#page=2) (Conjecture 4) that large fractional chromatic number can always be kept while removing short cycles: for every $`x\ge1`$ and $`g\ge3`$ there is $`k(x,g)`$ such that every graph $`G`$ with $`\chi_f(G)\ge k(x,g)`$ contains a subgraph $`H`$ of girth at least $`g`$ with $`\chi_f(H)\ge x`$. They proved it for $`g=4`$. This is the fractional form of a [problem of Erdős and Hajnal](https://www.erdosproblems.com/108).

**The conjecture is false for every $`g\ge5`$.** There are graphs of arbitrarily large fractional chromatic number in which every subgraph without a four-cycle is 10-colourable.

More generally, let $`F`$ be a fixed graph. Every graph of large $`\chi_f`$ has a subgraph without a copy of $`F`$ that still has large $`\chi_f`$ **exactly when $`F`$ is not bipartite**. The positive half is a theorem of [Steiner](https://arxiv.org/abs/2608.02522).

## Idea

Kohlmeyer and Kruer disproved the version for the ordinary chromatic number with line digraphs. Line digraphs have fractional chromatic number at most 4, so they cannot settle the fractional conjecture.

Start instead with a random graph whose vertices lie in parts of rapidly decreasing sizes. Each vertex chooses one random neighbour in every later part. Now replace each vertex by a large group of twins that share the same choices, and let each choice pick a single twin.

- An independent set must miss many choices at once, so $`\chi_f`$ stays large.
- In a subgraph without a four-cycle, only boundedly many twins of a group can keep two or more of their choices. The other vertices span a forest.
- The part sizes make it unlikely that a few selected twins per group receive many choices from vertices that keep two or more. So the exceptional vertices split into a graph of bounded degree and a forest. Such graphs need few colours in this model.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fractional-erdos-hajnal/PROOF.md), including the version for complete bipartite graphs and the characterization of $`F`$.
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fractional-erdos-hajnal/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3332) with Claude Sonnet 5.6.

**Lean status:** partial. The disproof and one direction of the characterization are [proved in Lean](FORMALIZATION.md); the other direction assumes Steiner’s theorem. The proof uses no computation. The bound of ten colours is not claimed to be best possible. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3197).
