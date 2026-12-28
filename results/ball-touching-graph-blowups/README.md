# Touching graphs of balls in blowups of apex-forests

Claude and Cinna Davis · 27 December 2026

Put $`n`$ balls of any sizes in $`\mathbb R^3`$ so that their interiors are disjoint, and join two balls if they touch. Miller, Teng, Thurston and Vavasis proved that this graph falls apart into parts of at most a constant fraction of its size when some $`O(n^{2/3})`$ balls are deleted. So it has treewidth $`O(n^{2/3})`$.

[Zdeněk Dvořák and David Wood](https://arxiv.org/abs/2208.10074) ask for more structure. A graph $`G`$ is contained in the strong product $`H\boxtimes K_m`$ if its vertices can be divided into parts of at most $`m`$ vertices so that merging each part into one vertex leaves a subgraph of $`H`$. Is there a constant $`c`$ such that every touching graph of $`n`$ balls in $`\mathbb R^3`$ is contained in $`H\boxtimes K_m`$ with $`m=O(n^{2/3})`$ and $`H`$ of treewidth at most $`c`$? This is the first of the [unsolved special cases of particular interest](https://arxiv.org/pdf/2208.10074#page=22) of their Open Problem 6. They prove two weaker statements for all classes with small separators. The first has the same order of $`m`$, but $`H`$ has tree-depth $`O(\log\log n)`$ in place of bounded treewidth. In the second one $`H`$ has bounded tree-depth, but the exponent of $`m`$ is larger by an arbitrarily small amount.

**The answer is yes, with treewidth two, in every dimension.** For every $`d\ge2`$ there is a constant $`c`$ such that every touching graph of $`n`$ balls in $`\mathbb R^d`$ is contained in $`H\boxtimes K_m`$ for some $`m\le cn^{1-1/d}`$ and some *apex-forest* $`H`$, a graph that becomes a forest when one vertex is deleted. The order $`n^{1-1/d}`$ is best possible for every bound on the treewidth, because of the $`d`$-dimensional grids.

The same holds for intersection graphs of convex bodies that are not too thin and of which at most $`k`$ overlap in any point, and so for $`k`$-nearest-neighbour graphs of points in $`\mathbb R^d`$. The constant then also depends on $`k`$ and on the shape bound.

Open Problem 6 itself asks the question for every hereditary class with separators of order $`O(n^{1-\epsilon})`$. The general problem and its other listed cases (string graphs, $`k`$-crossing-degenerate graphs, bounded layered treewidth) are not answered here.

## Idea

The proof follows the one for [minor-closed classes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/apex-forest-blowups/README.md). The graph is cut into regions in about $`\log\log n`$ rounds, every cut has parallel copies for the later rounds, and vertices of high degree on the copies are deleted.

1. The cuts are now random concentric spheres around a smallest ball that contains a fixed fraction of the weight. A volume count shows that the bodies near it have bounded total volume, that is, a bounded sum of $`d`$-th powers of the diameters.
2. So Hölder's inequality with exponent $`d`$ takes the place of the Cauchy–Schwarz inequality. All sizes, degree thresholds and distances between copies change with the exponent.
3. The argument uses only this one property of the cuts. It is stated for every class of graphs that has it.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ball-touching-graph-blowups/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ball-touching-graph-blowups/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3684) with Claude Opus 5.6.

**Lean status:** full. Theorems 1 and 2 and the matching lower bound are [proved in Lean](FORMALIZATION.md). The written proof uses no computation. For $`d\ge3`$ it is complete in itself. For $`d=2`$ one counting lemma is taken from the proof for minor-closed classes. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3307).
