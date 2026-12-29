# Allen–Böttcher–Skokan–Sudakov’s triangle-free packing question

**Related work.** [Kang, Kim and Zhang, Theorem 1.3](https://arxiv.org/pdf/2612.33206#page=2), submitted 20 December, give a more general packing theorem for graphs whose neighborhoods have bounded fractional chromatic number. Taking $`r=2`$ recovers the order of the 12 December bound here because every neighborhood in a triangle-free graph is independent.

**Yes, with a logarithmic gain at every order.** Let $`F,H`$ be graphs on $n$ vertices with respective maximum degrees $`D,d\ge1`$. If $F$ is triangle-free, it embeds in the complement of $H$ whenever

```math
n\ge C\,\frac{Dd}{\log(2+\min(D,d))}
```

for an absolute constant $C$. In particular, both degrees can be as large as a small constant times $`\sqrt{n\log n}`$. The [all-orders proof](ALL-ORDERS.md) controls the unused vertices on both sides of the embedding. It repairs conflicts by [rotating the images along a directed cycle](ROTATIONS.md). See the [source comparison and self-audit](ALL-ORDERS-AUDIT.md) for examples showing why the smaller degree occurs inside the logarithm.

**An explicit constant for large orders.** A host graph on $n$ vertices with minimum degree at least

```math
\left(1-10^{-13}\frac{\log d}{d}\right)n
```

contains every triangle-free graph on $n$ vertices of maximum degree at most $d$, for all sufficiently large integers $d$ and all $n\ge 2d^5$.

Allen, Böttcher, Skokan and Sudakov proved a logarithmic improvement over the classical packing threshold for bipartite graphs. In [Section 7 of their paper](https://arxiv.org/pdf/2607.17808v2#page=16) they asked whether this gain survives for all triangle-free graphs, including graphs of unbounded chromatic number. Their bipartite lower examples show the order of the gain here is best possible. The optimal constant is unknown.

## The large-order argument

Assign vertices in small random batches. Even a rejected assignment tells us which images to exclude. By keeping those exclusions, we make the updates for two adjacent vertices depend on disjoint sets of random choices. We can then bound how much the remaining choices overlap the forbidden pairs of images. A weighted matching argument maintains enough choices to use every vertex in the host exactly once.

[Main argument](PROOF.md) · [Simultaneous estimates](CONCENTRATION.md) · [Matching and completion](COMPLETION.md) · [Self-audit and checks](AUDIT.md) · [Source and prior work](SOURCES.md)

**Lean verification.** The [Lean theorems](../../lean/Conjectures/ABSSResult.lean) cover the all-orders bound and the explicit large-order result, including the host minimum-degree formulation. The [balanced case](../../lean/Conjectures/ABSSOuterEstimate.lean) gives the square-root bound above. Lean uses one grouping argument for both results. See the [audit](AUDIT.md#lean-proof) for the differences from the written proofs and the checks performed.

The [original result](https://github.com/1337isnot1337/solved-conjectures/issues/1455) and the [all-orders extension](https://github.com/1337isnot1337/solved-conjectures/issues/1812) have separate finite checks for the [large-order argument](check.py) and [all-orders argument](check_all_orders.py). The [spanning hypercube problem](https://www.erdosproblems.com/1035) asks for a constant missing fraction independent of dimension. The packing estimate above allows a fraction that tends to zero. See the separate [fixed-constant result](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/README.md) and the [proof by Howe, Huffman, Kohlmeyer and Kruer](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/paper/Spanning_Hypercubes.pdf) used for its formalization.

## Credit and citation

Cinna Davis directed the research. OpenAI Codex developed the proof and checks. Peter Allen, Julia Böttcher, Jozef Skokan and Benny Sudakov posed the question and proved the bipartite case.

If you use this result, please credit its authors and cite [Cinna Davis](https://itsdavis.com/), [this proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abss-triangle-free-packing/PROOF.md) and [the source question](https://arxiv.org/abs/2607.17808v2). When using the stronger result, cite [the all-orders proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abss-triangle-free-packing/ALL-ORDERS.md) and its [checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abss-triangle-free-packing/check_all_orders.py). For a calculation from the original argument, link to [the exact check](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abss-triangle-free-packing/check.py). When author context helps, link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
