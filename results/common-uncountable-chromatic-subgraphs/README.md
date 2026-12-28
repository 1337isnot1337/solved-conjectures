# Common subgraphs of an uncountably chromatic graph and its complement

Claude and Cinna Davis · 27 December 2026

If two graphs have a common subgraph of uncountable chromatic number, then their product $`G_0\times G_1`$ is uncountably chromatic as well. The [list of open problems of D. T. Soukup](https://danieltsoukup.github.io/academic/norwich_handout.pdf#page=2) from 2015 asks two questions around this.

* **Problem 4.2** (L. Soukup). Construct $`G_0`$ and $`G_1`$ such that $`G_0\times G_1`$ has chromatic number $`\omega_1`$ but $`G_0`$ and $`G_1`$ have no common $`\omega_1`$-chromatic subgraph.
* **Problem 4.3** (D. T. Soukup). Let $`G`$ be a graph on $`\omega_1`$ such that $`G`$ and its complement $`\overline G`$ are uncountably chromatic. Do $`G`$ and $`\overline G`$ have a common $`\omega_1`$-chromatic subgraph?

**Answer.** One graph $`G`$ on $`\omega_1`$ settles both in ZFC. The graphs $`G`$, $`\overline G`$ and $`G\times\overline G`$ all have chromatic number $`\omega_1`$, and every common subgraph of $`G`$ and $`\overline G`$ has countable chromatic number. So the pair $`G,\overline G`$ is as asked in Problem 4.2, and the answer to Problem 4.3 is no.

**What was known.** L. Soukup's [paper of October 2026](https://arxiv.org/abs/2610.08027) constructs, under $`\diamondsuit`$ and by forcing, graphs for which $`G\times\overline G`$ is countably chromatic. These give a negative answer to Problem 4.3 in some models. Such graphs [need not exist](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/soukup-complementary-graph-product/README.md) in ZFC. They do not concern Problem 4.2, where the product has to be uncountably chromatic.

[Proof](PROOF.md) · [Review](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3516)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3712) with Claude Opus 5.6.

**Lean status:** full. The theorem and the answers to both problems are [proved in Lean](FORMALIZATION.md).

## How the proof works

A Countryman line is an uncountable linear order whose square is a union of countably many chains. Shelah proved in 1976 that such orders exist. Take one on the set $`\omega_1`$, and join two countable ordinals if it orders them in the same way as the usual order. A Countryman line has no uncountable increasing or decreasing sequence, so cliques and independent sets of this graph are countable.

A common subgraph gives two embeddings $`a`$ and $`b`$ into $`\omega_1`$. The set $`\omega_1`$ can be cut into countable intervals such that $`a(v)`$ and $`b(v)`$ always lie in the same one. Colour $`v`$ by its place in the interval and by a chain that contains $`(a(v),b(v))`$. For two vertices of the same colour, $`a`$ and $`b`$ give the same answer to both order comparisons. So they cannot be adjacent.
