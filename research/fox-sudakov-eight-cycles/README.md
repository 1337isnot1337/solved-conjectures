# The sparse order of eight-cycle connectivity

This is a partial answer to the [exponent question of Fox and Sudakov](https://people.math.ethz.ch/~sudakovb/cycle-connected.pdf), p. 1061. See [the tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1391). These are written arguments with author checks only.

Write $`f_4(n,m)`$ for the minimum, over simple graphs with $`n`$ vertices and $`m`$ edges, of the largest number of edges in a subgraph in which every two distinct edges lie on a common simple cycle of length at most eight **inside that subgraph**. A single edge qualifies. This is ordinary connectivity. No shorter cycle is required for incident edges.

For every fixed $`2/3\le\beta\lt 1`$ and $`m=\lceil n^{2-\beta}\rceil`$, the [proof](sparse.md) gives

```math
f_4(n,m)=\Theta_\beta\left(1+n^{3-4\beta}\right).
```

The same result holds with the floor, or any fixed positive constant multiplying the host edge count. This excludes the proposed order $`n^{2-2\beta}`$ throughout the displayed interval. In the subinterval $`2/3\le\beta\lt3/4`$ the guaranteed size still grows polynomially. It is bounded at and above $`3/4`$. Boundedness here does not require a graph of girth greater than eight.

[Li](https://arxiv.org/abs/2606.06522) proves the proposed order through $`\beta=1/3`$. The interval $`1/3\lt\beta\lt2/3`$ remains to be classified in this note.

## Sources and scope

* [Duke, Erdős and Rödl (1984), §3](https://users.renyi.hu/~p_erdos/1984-09.pdf) and [Fox and Sudakov (2008), Problem 1.1 and §3](https://doi.org/10.1016/j.jctb.2007.12.003) distinguish the small-positive-exponent assertion from the question of determining all the exponents. Fox and Sudakov settle the former, even with a stronger requirement for incident edges.
* [Li, Theorem 1.2](https://arxiv.org/abs/2606.06522v1) extends the ordinary conclusion to the one-third threshold. [Gao and Zhao](https://arxiv.org/abs/2610.34307v1) give the ordinary six-cycle order and a four-cycle result. Their three-edge path count is a useful comparison for the layered argument here. The [strong six-cycle question](../erdos-584-strong-c6/) imposes different witnesses and has a different target size.
* The [problem discussion](https://www.erdosproblems.com/forum/thread/584), [Ulam note](https://www.ulam.ai/research/erdos584.pdf) and [Erdős Problem a Day report](https://www.erdosproblemaday.com/report/584) include counterexamples to unrestricted readings. Very sparse high-girth examples need not even have two edges on a short cycle. The [affine-plane example](https://github.com/AItoBit/erdos584-palomar) concerns the first clause.
* We use [Conlon's random algebraic argument](https://arxiv.org/abs/1411.0856) at the endpoint. Few paths between a pair do not immediately bound the number of edges in an eight-cycle-connected graph. The proof gives the needed implication.

On 11 December 2026 I searched the authors, source identifiers, problem number, cycle-connected subgraphs, eight-cycle formulations and corresponding diameter and path problems. The screen included the papers and their later versions, the authors’ pages, arXiv, Semantic Scholar citations, OpenAlex, DataCite, Hexagon, Palomar, aiXiv, the OpenAI index, Math Discoveries, Wikipedia and indexed web and X results. Some OpenAlex and Semantic Scholar requests hit rate limits. The Fox–Sudakov citation record returned both 2026 papers above.

The project comparison covered the catalogues on both branches, research notes, issues and PRs. It located the screening notes and the separate strong six-cycle project. The external search covered the Omega tracker and dev problem tree, Principia Math source, Lee Marshall’s results and releases, formal-conjectures, Mathlib, Open Math Agents, Justin Sun Prize submissions, personal repositories, graph-theory-AI, open-problems-catalog and count-ex-machina. Some large tree and search results were truncated. I found no earlier matching sparse law in this bounded search. It cannot certify novelty.

## Checks and limits

[The checker](check.py) uses only the Python standard library. It examines 255 nonempty choices of paths through three two-element layers with a separate anchor. It checks cycle coverage by direct enumeration. The same paths without an anchor can fail when two cycles share an articulation point.

It also tests all 65,536 labelled subgraphs of the complete bipartite graph on four vertices per side. Exactly 9,269 graphs with at least two edges meet the internal cycle condition after ignoring isolated vertices. The test finds 3,528 same-side pairs at distance four across these graphs. Each such pair has at least two different middle vertices on four-edge paths, and the number of paths is at least the larger endpoint degree. The distinction between **paths** and **middle vertices** matters when several paths run through one vertex.

These tests check finite combinatorial implications. The probability estimates and the use of finite-field geometry are written arguments. There has been no independent review or Lean verification.
