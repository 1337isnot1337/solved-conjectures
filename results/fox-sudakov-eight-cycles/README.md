# Fox and Sudakov’s eight-cycle exponent question

**The threshold is $`\beta=1/3`$, including equality on the positive side.**

In 1984 Duke, Erdős and Rödl asked how many edges a graph always retains if each two retained edges must lie together on a cycle of length at most eight using only retained edges. Write $`f_4(n,m)`$ for the largest number guaranteed in every simple graph with $`n`$ vertices and $`m`$ edges. For $`m=\lceil n^{2-\beta}\rceil`$, [Fox and Sudakov, p. 1061](https://people.math.ethz.ch/~sudakovb/cycle-connected.pdf) asked exactly which fixed $`0\lt\beta\lt1`$ permit a guarantee of order $`n^{2-2\beta}`$.

[Eric Li](https://arxiv.org/abs/2606.06522v1) proved the positive result through $`1/3`$. Our [converse](polynomial.md) gives a power loss for every fixed exponent above $`1/3`$. The examples are bipartite and the positive arguments use even cycles. The [incident-edge theorem](strong.md) proves that the threshold **stays the same** when two edges meeting at a vertex must also share a cycle of length at most six. The sparse orders below are for ordinary connectivity.

| Exponent | Guaranteed size |
| --- | --- |
| $`0\lt\beta\le1/3`$ | $`\Theta(n^{2-2\beta})`$ by the known lower bound and disjoint dense components. |
| $`1/3\lt\beta\lt2/3`$ | At most $`O_\beta(n^{2-2\beta-\eta})`$ for some $`\eta(\beta)>0`$. The sharp order remains open here. |
| $`2/3\le\beta\lt3/4`$ | $`\Theta_\beta(n^{3-4\beta})`$ by the [matching sparse estimates](sparse.md). |
| $`3/4\le\beta\lt1`$ | $`\Theta_\beta(1)`$, including the endpoint. |

The classification concerns a quadratic guarantee in $`m/n`$. A separate transition at $`3/4`$ determines when any unbounded guarantee is possible.

**Lean proof.** [`EightCycle.ordinary_threshold` and `EightCycle.incident_threshold`](../../lean/Conjectures/EightCycleThreshold.lean) prove both classifications. [`EightCycle.converse`](../../lean/Conjectures/EightCycleConverse.lean) gives bipartite examples for each fixed $`1/3\lt\beta\lt1`$. They have exactly $`\lceil n^{2-\beta}\rceil`$ edges for every sufficiently large n. The [Lean checks](audit.md#lean-checks) also cover the orders in the table and the transition at $`3/4`$.

## Why the bound fails

The [proof](polynomial.md) first replaces each vertex of a high-girth graph by vertices labelled with pairs of polynomials, then gives each labelled vertex a second set of copies. A subgraph meeting the cycle condition projects to a tree of radius at most two. If many branches are used, interpolation forces paths between leaves on different branches to pass through the same polynomial label at the center. The two arcs of a simple eight-cycle must use two distinct copies of it. A [matrix construction](https://github.com/1337isnot1337/solved-conjectures/blob/e44a22f399c10238a1b14481fe79ce3375a6b3cd/research/erdos-584-strong-c6/proof.md) bounds how many branches can satisfy this requirement. Random thinning controls the remaining case of few branches.

The [sparse proof](sparse.md) converts families of paths into subgraphs with internal witness cycles. It gives a lower bound of order $`1+\min\{d,d^4/n\}`$ for $`d=m/n`$. The matching upper bound through degree of order $`n^{1/3}`$ uses a random graph and, at degree of order $`n^{1/4}`$, an adaptation of [Conlon’s random algebraic method](https://arxiv.org/abs/1411.0856).

See the [sources and self-audit](audit.md) and the finite checks for [cycles](check.py), [polynomials](polynomial.py), [center labels](center.py) and [incident-edge routing](strong.py).

## Credit and citation

Cinna Davis directed this research. OpenAI Codex developed the converse, the sparse estimates, the incident-edge strengthening and the checks. The ordinary positive direction is due to Fox and Sudakov in the initial range and Li through the endpoint. The [source record](audit.md) also discusses the work of Guorong Gao and Run Zhao on other cycle lengths.

If you use this work, please credit the authors and cite [Cinna Davis](https://itsdavis.com/), the [threshold proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fox-sudakov-eight-cycles/polynomial.md), [incident-edge proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fox-sudakov-eight-cycles/strong.md) or [sparse proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fox-sudakov-eight-cycles/sparse.md) as appropriate, and the [problem source](https://people.math.ethz.ch/~sudakovb/cycle-connected.pdf). When author background helps, link to [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
