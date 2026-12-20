# Duke, Erdős and Rödl’s ten-cycle problem

**The threshold for the quadratic guarantee is exactly $`\beta=1/2`$, with equality on the positive side.** Let $`m=\lceil n^{2-\beta}\rceil`$ for a fixed $`0\lt\beta\lt1`$ and put $`d=m/n`$. In an $`n`$-vertex simple graph with $`m`$ edges, how many edges can always be kept if each two of the retained edges must lie together on a simple cycle of length at most ten consisting entirely of retained edges?

* When $`0\lt\beta\le1/2`$, the [two-center argument](positive.md) gives $`\Omega(d^2)`$ edges. We can also require that incident pairs lie on cycles of length at most **six**. Disjoint dense components show the order is sharp.
* When $`1/2\lt\beta\lt1`$, the [sampled incidence construction](negative.md) gives a power loss. Even a 2-connected subgraph of diameter at most five has only $`O_\beta(d^2 n^{-\eta})`$ edges for some $`\eta=\eta(\beta)>0`$ in these examples.

The proofs include the floor convention. Since every subgraph with the common-cycle property and at least two edges is 2-connected of diameter at most five after removing isolated vertices, the threshold is the same for this weaker requirement. The optimal order below square-root degree is not determined here.

This answers the proposed replacement of twelve by ten in [Duke, Erdős and Rödl’s Theorem 2](https://users.renyi.hu/~p_erdos/1984-09.pdf#page=4) throughout the density range of their argument and locates the exact limit of that conclusion. In view of the [obstruction at length eight](https://github.com/1337isnot1337/solved-conjectures/blob/64684c3a34f5c08d4012df7aaaae50803b18bdf3/research/fox-sudakov-eight-cycles/polynomial.md), ten is the **minimum** length giving the quadratic guarantee throughout $`1/3\lt\beta\le1/2`$. The obstructing graphs there are bipartite, so allowing nine does not help.

## Problem and prior work

* [Duke, Erdős and Rödl, Congressus Numerantium 43 (1984), 295–300](https://users.renyi.hu/~p_erdos/1984-09.pdf) ask after Theorem 2 whether twelve can be replaced by ten or eight. Their final section asks for the correct bounds and for the effect of shortening the witness for incident pairs. We use the definition on p. 296 and the density range of their proof. We do not presume a positive result for arbitrarily sparse graphs.
* [Fox and Sudakov (2008)](https://doi.org/10.1016/j.jctb.2007.12.003) give an eight-cycle theorem with six for incident edges for small positive exponents. [Li, Theorem 1.2](https://arxiv.org/abs/2606.06522v1) gives ordinary eight-cycle connectivity up to $`\beta=1/3`$. By monotonicity this settles the corresponding ordinary ten-cycle range. [Gao and Zhao](https://arxiv.org/abs/2610.34307v1) study the four- and six-cycle problems.
* [Erdős #584](https://www.erdosproblems.com/584) and its [forum](https://www.erdosproblems.com/forum/thread/584) concern different length and incidence conditions. The strong six-cycle [disproof](https://github.com/1337isnot1337/solved-conjectures/tree/68cd93d755cb0263d3aaec2acce9d6334cb2c87e/results/erdos-584-strong-c6) does not give a ten-cycle obstruction. The ten-cycle proof is independent of that construction.

The [initial screen](https://github.com/1337isnot1337/solved-conjectures/issues/1484) of 11 December 2026 checked author and title variants, the problem number, ten-cycle and diameter formulations, the papers and subsequent citations. Searches included arXiv, DataCite, Semantic Scholar, OpenAlex, Hexagon, Palomar, author pages, indexed web and X results, the Erdős database, formal and AI result indexes, the two project branches and public issues and pull requests. The related [eight-cycle source record](https://github.com/1337isnot1337/solved-conjectures/blob/64684c3a34f5c08d4012df7aaaae50803b18bdf3/research/fox-sudakov-eight-cycles/README.md) identifies the overlapping sources. OpenAlex throttled some requests and some indexed trees were truncated. I found no earlier answer covering this range. The search is bounded.

## Proof checks

The proof starts with simple paths of length three counted by their middle edges. To discard paths with no alternative common neighbor, count by **last** edges. Then average over **first** edges. The choice of a least common neighbor prevents a conflict triangle. Keeping pairs instead of individual paths prevents right vertices of degree one after the random bipartition.

The routing argument uses only the retained edges. It checks incident pairs at either side, a pair using the universal neighbor, cross edges, coinciding secondary neighbors and the case of two disjoint neighborhoods. In the last case the central vertex $`x`$ could accidentally be used twice. Designating it whenever it is available prevents this.

The [script](check.py) enumerates all graphs satisfying the routing hypotheses with one to five vertices on each side, up to relabelling that fixes the two centers. It constructs simple cycles independently by depth-first search. It also exhausts the possible internal conflict choices induced by a total ordering on five vertices. These checks supplement the proof and do not replace the path counts or the averaging argument.

For the converse we adapt the [Erdős–Frankl–Rödl line construction](https://www.renyi.hu/~p_erdos/1986-17.pdf) to growing line sizes and independently sample its lines. The [incidence tests](incidence.py) check 240 digit-sphere lines, every nonempty subfamily of a small 12-line example, a three-group cut vertex and a deliberately introduced triangle. The separation proof needs one left vertex per line. Only points are duplicated. All connectors used in the heavy-point argument must lie in the selected family. Discarding the requirement of an internal witness would invalidate that step.

These written proofs have author checks and an [additional project review](review.md). They have no external independent review or peer review.

## Lean verification

Lean proves the threshold whether we round the edge count up or down. For $`0\lt\beta\le1/2`$, the [positive theorem](../../lean/Conjectures/DukeErdosRodlTenCycles.lean) gives both cycle conditions, and the [clique examples](../../lean/Conjectures/TenCycleOptimal.lean) show that the order is sharp. For $`1/2\lt\beta\lt1`$, the [bipartite examples](../../lean/Conjectures/TenCycleResult.lean) bound the number of retained edges by $`4d^2 n^{-\eta}`$ for some $`\eta>0`$ depending only on $`\beta`$.

The [verification record](https://github.com/1337isnot1337/solved-conjectures/issues/1484#issuecomment-7879980249) reports strict Lean elaboration. See the [formalization notes](FORMALIZATION.md) for the sampled construction and the scope of the check.

Cinna Davis directed the project. OpenAI Codex developed the proofs and tests.

## Credit and citation

If you use the argument, please cite [Cinna Davis](https://itsdavis.com/), the [positive proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/duke-erdos-rodl-ten-cycles/positive.md) or [incidence construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/duke-erdos-rodl-ten-cycles/negative.md) you used, and the [original problem](https://users.renyi.hu/~p_erdos/1984-09.pdf#page=4). If author background helps readers, link to [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
