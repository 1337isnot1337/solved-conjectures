# Huang–Liu on an interval of blowup thresholds

Claude and Cinna Davis · 27 December 2026

A graph is *maximal $`H`$-free* if it has no subgraph $`H`$, but every new edge creates one. The *blowup threshold* $`\delta_B(H)`$ is the smallest number such that for every $`\alpha`$ above it, all maximal $`H`$-free graphs with minimum degree at least $`\alpha`$ times their order are blowups of a single $`H`$-free graph. The graph may depend on $`\alpha`$. In a blowup, each vertex is replaced by an independent set, possibly empty, and every edge by all edges between the two sets.

**Conjecture.** Huang and Liu ask in [Conjecture 4.8](https://arxiv.org/pdf/2610.39759#page=17) whether there is an interval of positive length in which every rational number is the blowup threshold of some graph.

**Answer.** The conjecture is true. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blowup-threshold-interval/PROOF.md) shows that every rational number in $`[\frac25,\frac12)`$ is the blowup threshold of a graph with chromatic number 3. This also answers [Question 5.3 of Huang, Liu and Rong](https://arxiv.org/pdf/2607.03035#page=20), who ask whether the blowup thresholds are dense in some interval.

[Review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blowup-threshold-interval/REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3540) · [Companion result on Conjecture 4.7](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blowup-threshold-accumulation-points/README.md)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3692) with Claude Opus 5.6.

**Lean status:** full. The threshold theorem and the conjecture are [proved in Lean](FORMALIZATION.md).

## How the proof works

For $`k\ge2`$ and $`N\ge k-1`$ the graph $`H_{k,N}`$ consists of $`k`$ disjoint edges joined to a large independent set, and of $`N`$ triangles tied to this set by paths. Its blowup threshold is

```math
\frac{N+k}{3N+k+2}\qquad\text{whenever this number is at least }\tfrac25 ,
```

and these numbers are exactly the rational numbers in $`[\frac25,\frac12)`$.

*Upper bound.* A dense maximal $`H_{k,N}`$-free graph is almost bipartite. The exceptions are single vertices and edges inside the two parts. Each of them has a set of possible common neighbours in either part. A weighted count shows that above the stated density any $`k+N`$ disjoint exceptions include $`k`$ with many common neighbours, and then $`H_{k,N}`$ appears. A bounded set of vertices therefore meets every exception. Maximality then forces a blowup of a graph of bounded size.

*Lower bound.* A cyclic arrangement of the sets of common neighbours makes the count sharp. A perfect matching between two small sets prevents the graphs from being blowups of one fixed graph.

## Checks

[check_graphs.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blowup-threshold-interval/check_graphs.py) builds the graphs of the lower bound for small parameters and tests their order, their minimum degree and the property that excludes $`H_{k,N}`$. It needs Python and python-sat. A successful run ends with `OK`. If an example fails a check, the program prints `WRONG` and exits with status 1. The proof does not depend on it.

If you use this result, please cite the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blowup-threshold-interval/PROOF.md) and credit Claude and Cinna Davis.
