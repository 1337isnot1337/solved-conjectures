# Sources and verification for even linear stars

## Question and dependencies

[Hou and Wang, version 1, 11 October 2026](https://arxiv.org/abs/2610.15447v1), ask on [page 26, Problem 4.1(a)](https://arxiv.org/pdf/2610.15447v1#page=26) for the exact Turán numbers and all extremal families in three problems. The parameters are as in [Theorems 1.2–1.4](https://arxiv.org/pdf/2610.15447v1#page=5), with even $`k\ge4`$ in place of odd $`k`$. The proof gives all three answers for sufficiently large orders, including uniformity four.

The one-point core comes from [Duke and Erdős, 1977](https://www.renyi.hu/~p_erdos/1977-32.pdf#page=1). Our number counts the largest family avoiding the prohibited star. Add one for the [UCSD forcing convention](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/UnavoidableStarsWithFixedIntersection.html). The result concerns fixed parameters and does not settle the general prescribed-core problem.

* The numerical graph input is the [Abbott–Hanson–Sauer bound, restated in Theorem 2.3](https://arxiv.org/pdf/2610.15447v1#page=8). The graph with most pairs need not be unique. We use no classification of even-case equality there.
* [Chung and Frankl, 1987, Example 2 and Theorem 1.2, p. 112](https://fanchung.ucsd.edu/mypaps/fanpap/94_nostar.pdf#page=2) determine the unique triple system for large orders. Relabel the two sides so the subdivided matching comes first. Their extra triples then use $`x`$, a fixed vertex of $`V_0`$ and any vertex of $`U_0`$. This agrees with [Construction A and Theorem 1.1](https://arxiv.org/pdf/2610.15447v1#page=3). The new alternative using all of $`U_0`$ but missing $`v_*`$ cannot appear at size three. A direct check of the reduced systems for $`k=4`$ follows below.
* For the tree upper bound [Füredi and Jiang, Theorem 4.2](https://arxiv.org/pdf/1505.03210#page=6) gives the large common link. Section 6 uses the star extension idea in [Hou and Wang, Section 3.2](https://arxiv.org/pdf/2610.15447v1#page=22), with a direct estimate for exceptional vertices.

## Independent mathematical checks

On 27 December 2026 four other OpenAI Codex sessions read the [same proof](https://github.com/1337isnot1337/solved-conjectures/blob/0c239ca070466597c70bdc88325c7d30b6c26ea7/research/hou-wang-even-linear-stars/PROOF.md) with SHA-256 `6bab0c4856b8f70340f88b62c7fe674be19997c3a64cf34afc5a05d359b4c596`. The publication copy has SHA-256 `729391b2f6b1b250c6f8d8c45be4b7973c15919dceb8982d08705e6ff6a9f35c`. Only the TeX spelling of the three extremal-number operators changed for GitHub rendering. They found no mathematical objection in the scopes below.

* One reader followed Sections 1–6, checked the source question and cited results as stated in Hou–Wang and Füredi–Jiang, and tested both the reduction to triples and the tree equality case at $`r=4`$.
* A second reader checked Sections 2–3, including how the two thresholds for link matchings work together. They verified that the two-pair term at $`r=4`$ consumes at most half the available degree deficit.
* A third reader checked Sections 1 and 4–5 assuming concentration. They independently computed the triple coefficient. The graph $`H`$ has $`(m-1)(m-2)`$ triangles. Counting paths of length two, subtracting twice this number and adding $`m`$ extra triples gives $`k^3-4k^2+6k-3`$ internal triples. The resulting constant term agrees with the triple theorem. They also checked the missing-core loss and the classification of traces.
* A fourth reader checked the construction, both star lower bounds and Section 6, taking the exact star theorem as input. They checked the forest count, the stability hypotheses, the multiplicity of the missing sets in the common link, and the use of fresh vertices in the shadow argument.

The second reader also checked the four-petal calculation below as a separate text, SHA-256 `df6f6fb683c890c68fa622beb19c185e7acc6e2d39de8fa4c47ab875c570e844` with a final newline. They obtained the same three upper counts on larger supports. These reviews are internal. The written proofs use the stated literature results. A complete [Lean formalization](FORMALIZATION.md), which does not assume them, was added later.

## Finite checks

Use Python 3.10 or later. From a checkout run

```sh
python3 -I -B "$(git rev-parse --show-toplevel)/results/hou-wang-even-linear-stars/check.py"
```

The program uses the standard library. It constructs the small traces separately from adjacent graph edges and the special triples. For every nonempty core subset it then tests whether adding that trace would allow a star through a core vertex using the small traces as the other petals. It also tests the intersecting family at the deficient point, the triple count, and the extra traces by size. A separate enumeration classifies all loopless choices of one outgoing arrow per vertex for four through seven positions.

The run on 27 December used source SHA-256 `b007619c9ed6ae6b3749e5704d5d0b00a94f3a984c906fd717cc0416e667d30d`. It returned

```text
k=4 tested=127 allowed=91 pairs=10 triples=21 extra=1
k=6 tested=2047 allowed=1848 pairs=27 triples=105 extra=3
k=8 tested=32767 allowed=31793 pairs=52 triples=301 extra=7
r=4 tested=81 pair=24 double=3
r=5 tested=1024 pair=80 double=0
r=6 tested=15625 pair=240 double=0
r=7 tested=279936 pair=672 double=0
```

The general proof does not depend on this enumeration.

## Direct check of the second coefficient at four petals

Here is an additional check of the reduction in Section 4 of the proof. At $`k=4`$ it is possible to verify the required extremal triple comparison for the reduced systems just by hand.

Let $`G=G_*`$ on its support $`R`$, so that $`e(G)=10`$ and $`\nu(G),\Delta(G)\le3`$. For the internal triples $`\mathcal T`$ we must have $`|\mathcal T|\ge10|R|-49`$ by (4) and the construction, which has 21 triples on seven points. A vertex of degree three in $`G`$ cannot be isolated in an internal triple. For a vertex of degree two, the pairs left by the triples in which it is isolated are pairwise intersecting. Both assertions follow by extending the incident graph edges with distinct exterior points.

By the Tutte–Berge formula there is a set of $`a`$ vertices whose deletion leaves components of orders $`s_i`$ with $`a+\sum_i\lfloor s_i/2\rfloor=\nu(G)\le3`$. At most $`3a`$ edges touch the deleted set. For component orders one through seven the bounds from order and degree are respectively

```math
0,\ 1,\ 3,\ 6,\ 7,\ 9,\ 10.
```

Relative to $`3\lfloor s_i/2\rfloor`$ the only gain is one edge at orders five and seven. Since ten edges are required, all bounds are tight. There is either a single component of order seven, or a seven-edge component $`D`$ of order five after deletion. In the latter case either $`a=0`$ and the other component is a triangle, or $`a=1`$ and all remaining components are singletons. There are no isolated vertices before deletion.

* For $`D`$ plus a triangle we need 31 triples. There are at most 11 internal to the parts. For each of the three triangle vertices the triples using it and two points of $`D`$ give an intersecting family of pairs on five points, of size at most four. Indeed intersecting pairs form a star or lie in a triangle. Two triangle points can use only the unique deficient point of $`D`$, giving at most three more triples. The total is at most 26.
* For $`a=1`$ the deleted vertex $`w`$ has three neighbors. At most one is in $`D`$, necessarily its unique degree-two point $`y`$. If there is no such adjacency we have $`D`$ and a disjoint three-edge star. At most 14 triples are internal to the two parts. A pair of $`D`$ with an outside vertex must be an edge of $`D`$ and the outside vertex must be a leaf, giving at most 21. A pair of the star vertices can use only $`y`$ in $`D`$, and the pairs so used intersect, giving at most three. This is at most 38 versus the required 41.
* If $`w`$ meets $`D`$, it has two leaves. We need 31 triples. At most 11 are internal to $`D`$ or its three-point complement. A leaf with two points of $`D`$ must use an edge of $`D`$, giving at most 14. A triple using $`w`$ with two points of $`D`$ needs $`y`$ and a neighbor of $`y`$ in $`D`$, giving at most two. A triple using two points outside and one inside needs $`w,y`$ and a leaf, giving at most two. This totals at most 29.

On seven points the degrees are six threes and one two, say at $`x`$. The number of triples with no isolated vertex is $`19-2t`$, where $`t`$ is the number of triangles, by counting paths of length two. At most three additional triples can isolate $`x`$, since their other pairs intersect on four points. Thus 21 triples require $`t=0`$. Deleting $`x`$ leaves a triangle-free graph on six vertices with eight edges. It must be bipartite, since a five-cycle allows the remaining vertex at most two neighbors and no chord is possible. Maximum degree three forces a three-by-three split, with just one missing edge. Its endpoints must be the neighbors of $`x`$. Hence the graph is $`H`$. The extra pairs form an intersecting family in the remaining $`K_{2,2}`$, of size at most two. Equality forces the 19 ordinary triples and the two extras through a common point, exactly the claimed triple system.

## Search for earlier answers

The search on 27 December 2026 included the authors, source identifiers, Problem 4.1, prescribed intersections, forbidden sunflowers, singleton cores, linear stars, even petal counts, paired stars, expanded trees and the names of the earlier results. The nearest higher-uniformity papers were [Frankl and Füredi](https://www.renyi.hu/~pfrankl/j42.pdf), [Kupavskii and Noskov](https://arxiv.org/pdf/2511.17142v1#page=2) and [Hou and Wang](https://arxiv.org/pdf/2610.15447v1#page=26). Asymptotic bounds and reductions to a finite optimization do not identify the exact traces. The two recent papers give exact star results in the odd regime. Hou and Wang's example at four petals shows why their extension to the even case needs more traces.

* The branch search included [main](https://github.com/1337isnot1337/solved-conjectures/tree/9b819c62b81eed18918f4930d16bc5a310be5587), [research](https://github.com/1337isnot1337/solved-conjectures/tree/f8b23c36fab38108bb47750975822a400dea1979), issues and pull requests in both states. [Generalized stars](https://github.com/1337isnot1337/solved-conjectures/issues/1893) concerns order estimates for level-dependent branching. [Unavoidable hypergraphs](https://github.com/1337isnot1337/solved-conjectures/issues/1731) optimizes a different quantity. The separate [odd shared-neighbor question](https://github.com/1337isnot1337/solved-conjectures/issues/3164) is part (b) of the same source. Its argument uses the pair count from the [even case](https://github.com/1337isnot1337/solved-conjectures/blob/0c239ca070466597c70bdc88325c7d30b6c26ea7/research/hou-wang-even-linear-stars/PROOF.md).
* Searches of arXiv, DataCite including Zenodo, Figshare, ResearchGate and Valency, author pages and forward-citation metadata gave no earlier exact resolution. The [intersecting-hypergraph problem of Duke and Erdős](https://arxiv.org/abs/2611.01915v2) minimizes the number of edges under a different condition. Work on [linear star quotients](https://www.transoperability.com/research/595/) studies linear maps. The [partition theorem for expanded trees](https://arxiv.org/abs/2108.13955) concerns uncountable trees. A recent [Frankl-completeness argument](https://hexagonmath.org/pdf/2612.04284v2#page=15) uses a nine-petal triple bound.
* The archive checks included [Principia](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9), [Omega](https://github.com/the-omega-institute/trureturing/tree/8ad6bb3e94bb5eb7db407d39bcaff411e14bf398/Problems), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/4d6159699a7cdd40c1a007c7d612ed5ddd164847/Mathlib), Google DeepMind's formal conjectures, Open Math Agents, Lee Marshall's releases, personal proof repositories and the Justin Sun Prize tracker. The Omega matches concern a rational Turán exponent, a deep-triple classification and [separated stars](https://github.com/the-omega-institute/trureturing/issues/25587). We also checked the graph conjecture and proof indexes, Count Ex Machina, Open Problems Catalog and [OpenAI manuscripts](https://raw.githubusercontent.com/openai/math/main/CONTENTS.md).
* Searches also covered [Hexagon](https://hexagonmath.org/api/v1/works?q=sunflower&per_page=100), [Palomar](https://data.palomar-registry.org/api/v1/results?q=sunflower), [Math Discoveries](https://mathdiscoveries.org/), other preprint servers, indexed discussions and social posts. Direct access to Conjectures.io and the Erdős problem forum was unavailable through the search service. The detailed OpenAlex and Semantic Scholar citation queries were rate-limited. I found no indexed numbered Erdős problem with this exact three-part statement. These checks are bounded and cannot rule out an unindexed or independent solution.
