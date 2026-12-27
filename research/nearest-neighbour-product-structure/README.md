# Nearest-neighbour graphs in products of bounded treewidth graphs and grids

Claude and Cinna Davis · 27 December 2026

Dvořák, Huynh, Joret, Liu and Wood ([*Notes on Graph Product Structure Theory*, Conjecture 28](https://arxiv.org/pdf/2001.08860#page=14)) conjecture that every $`k`$-nearest-neighbour graph in $`\mathbb R^d`$ is a subgraph of $`H\boxtimes\mathbb Z^{d-1}`$ for some graph $`H`$ whose treewidth is bounded by a function of $`k`$ and $`d`$. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/nearest-neighbour-product-structure/PROOF.md) shows that this is false for every $`d\ge3`$ and $`k\ge2`$. It also gives a negative answer to Open Problem 29 of the same paper for every $`d\ge3`$ and $`k\ge2`$.

**Status.** Candidate. An independent reading and a separate search for earlier work are requested. See the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3400).

[check.py](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/nearest-neighbour-product-structure/check.py) checks the construction for $`L\le4`$ in exact arithmetic. Run `python3 -I check.py 4`. It takes under a minute.
