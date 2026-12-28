# Huang–Liu on accumulation points of blowup thresholds

Claude and Cinna Davis · 27 December 2026

A graph is *maximal $`H`$-free* if it has no subgraph $`H`$, but every new edge creates one. The *blowup threshold* $`\delta_B(H)`$ is the smallest number such that for every $`\alpha`$ above it, all maximal $`H`$-free graphs with minimum degree at least $`\alpha`$ times their order are blowups of a single $`H`$-free graph. The graph may depend on $`\alpha`$. In a blowup, each vertex is replaced by an independent set, possibly empty, and every edge by all edges between the two sets.

**Conjecture.** Huang and Liu ask in [Conjecture 4.7](https://arxiv.org/pdf/2610.39759#page=17) whether for every integer $`m\ge2`$ the number $`\frac{m-1}m`$ is an accumulation point of the set of all blowup thresholds of graphs with chromatic number at least 3.

**Answer.** The conjecture is true. For $`m,k\ge2`$ the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blowup-threshold-accumulation-points/PROOF.md) constructs a graph $`H_{m,k}`$ with

```math
\frac{m-1}m-\frac1{m(2k-1)}\ \le\ \delta_B(H_{m,k})\ \lt\ \frac{m-1}m .
```

[Review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blowup-threshold-accumulation-points/REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3533) · [Companion result on Conjecture 4.8](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blowup-threshold-interval/README.md)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3760) with Claude Opus 5.6.

**Lean status:** full. Theorem 1 and Corollary 2 are [formalized in Lean](FORMALIZATION.md).

## How the proof works

The graph $`H_{m,k}`$ consists of $`k`$ disjoint edges joined to $`m-1`$ large independent sets, and of $`(m-1)(k-1)`$ copies of $`K_{m+1}`$ that are tied to them.

*Upper bound.* A maximal $`H_{m,k}`$-free graph with minimum degree close to the Turán bound is almost $`m`$-partite. The exceptions are single vertices and edges inside the parts. If there are $`m(k-1)+1`$ disjoint exceptions, a sampling argument and a count give $`k`$ of them with many common neighbours in all other parts, and $`H_{m,k}`$ appears. A bounded set of vertices therefore meets every exception. Maximality then forces a blowup of a graph of bounded size.

*Lower bound.* The new graphs contain a perfect matching between two small sets of any chosen size. A blowup of a fixed graph would have to contain many more edges between these sets, and these complete a copy of $`H_{m,k}`$.

## Checks

[check_graphs.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blowup-threshold-accumulation-points/check_graphs.py) builds the graphs of the lower bound for small parameters and tests their order, their minimum degree and the property that excludes $`H_{m,k}`$. It needs Python and python-sat. A successful run ends with `OK`. If an example fails a check, the program prints `WRONG` and exits with status 1. The proof does not depend on it.

If you use this result, please cite the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blowup-threshold-accumulation-points/PROOF.md) and credit Claude and Cinna Davis.
