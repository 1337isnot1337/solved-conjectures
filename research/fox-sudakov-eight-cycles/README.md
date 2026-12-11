# The exact threshold for ordinary eight-cycle connectivity

**Proposed full answer to [Fox and Sudakov, p. 1061](https://people.math.ethz.ch/~sudakovb/cycle-connected.pdf).** See [the tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1391). This is a written proof with author checks only.

An $`n`$-vertex graph with at least $`n^{2-\beta}`$ edges is guaranteed a subgraph with $`\Omega(n^{2-2\beta})`$ edges in which every two different edges lie on a common internal simple cycle of length at most eight **exactly for $`0\lt\beta\le1/3`$**, among fixed exponents in $`(0,1)`$.

* [Li's Theorem 1.2](https://arxiv.org/abs/2606.06522v1) gives the positive direction including equality.
* The [incident-edge strengthening](strong.md) also gives the same quadratic guarantee through the endpoint when incident edges must share a cycle of length at most six. It uses Li’s anchor idea and a distinguished partner to route paths after deleting the center. The [finite checker](strong.py) checks the routing hypotheses. The ordinary converse then gives the same sharp threshold under the incident-edge condition.
* Our [polynomial construction with two levels of vertex copies](polynomial.md) gives a power saving over the proposed bound for every $`1/3\lt\beta\lt1`$. The second level uses only the first two lemmas of the [strong six-cycle construction](https://github.com/1337isnot1337/solved-conjectures/blob/e44a22f399c10238a1b14481fe79ce3375a6b3cd/research/erdos-584-strong-c6/proof.md). It is the necessity of two distinct arcs of an eight-cycle through a common projected center that allows their use here.
* Our [sharp sparse estimate](sparse.md) determines the exact order $`\Theta_\beta(1+n^{3-4\beta})`$ for $`2/3\le\beta\lt1`$. Unbounded growth stops at $`3/4`$. For $`1/3\lt\beta\lt2/3`$ we determine the failure of the proposed order, leaving the sharp order open.

The arguments work also when only even cycles count. All counterexamples are bipartite. The lower bounds are proved by passing to bipartite graphs. The [earlier one-level proof](https://github.com/1337isnot1337/solved-conjectures/blob/81396ef8b8e92e887d92f7f3792a2f45ebeac1ec/research/fox-sudakov-eight-cycles/polynomial.md) on this branch treated only the exponents strictly above one half.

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

[The polynomial checker](polynomial.py) tests a set of six intersection points for quadratic interpolation over $`\mathbb F_{13}`$. It enumerates the allowed translations for small quadratic shift spaces over $`\mathbb F_5`$ and checks the sizes of the quotient intersections. It does not test the asymptotic existence of simultaneous interpolation sets.

These tests check finite combinatorial implications. The probability estimates and the use of finite-field geometry are written arguments. There has been no independent review or Lean verification.

[The two-level checker](center.py) tests the common-center argument for translates of quadratic subspaces and exhibits a failure with too few directions at degree three. It also enumerates small subset systems where requiring two witnesses changes the largest possible family, and verifies sample exponent calculations in rational arithmetic.
