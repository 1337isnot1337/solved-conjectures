# Sources, scope and checks for the binary bounds

**12 December 2026.** [Conway's 2017 update, Problem 2](https://oeis.org/A248380/a248380.pdf#page=1) asks whether 99 points can have exactly one common neighbor per adjacent pair and two per distinct nonadjacent pair. These conditions force degree 14. Indeed the diagonal matrix with entries $`d_x-2`$ equals $`A^2+A-2J`$, so the commutator with adjacency gives $`(2-A_{xy})(d_x-d_y)=0`$. The common degree has square 196 by row sums. See [Cesarz and Woldar](https://doi.org/10.5802/alco.418) and [Brouwer's parameter table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html).

## Relation to previous work

The [Wave 102 proof](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave102-prism-incidence-code/derivation.md) gives the binary Gram identity, the lower bound 45 on the incidence rank, the interpretation of the dual and the even weight range 36 through 60. The [binary LCD study](https://github.com/YesterdaysLemon/conway-99-research/tree/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave131-binary-lcd-enumerator) treats the adjacency code. Here the code under study is the kernel of the transpose of point-triangle incidence. The weight congruence, the five-point count and the shortened rank argument use the triangles themselves.

The 84-point description at a root is standard. Compare the [forced structure and SAT reduction](https://arxiv.org/abs/2608.11211v3) and [Cinna Davis's outer-edge workspace](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/STATE.md). The [triangle exterior](https://github.com/1337isnot1337/solved-conjectures/blob/cdf1cd71f74c53d8be64c65dce14089b5ce01120/research/conway-99-triangle/README.md) in this repository is a different partition. [Opposite-edge connectivity](../PROOF.md) involves square moves and is not assumed here.

## Bounded eligibility screen

I checked both permanent branches, including main `46484a501` and research `439275a2f`, the open and closed issue and pull request records, the two Conway archives linked above including the root-grid and global constraints branches, and the [earlier project screen](https://github.com/1337isnot1337/solved-conjectures/blob/cdf1cd71f74c53d8be64c65dce14089b5ce01120/research/conway-99-triangle/SOURCES.md). Terms included the parameters, their complement $`(99,84,71,72)`$, partial quadrangles $`PQ(2,6,2)`$, even sets, binary line codes, embedding ranks, triangle incidence and the names and identifiers of the source papers.

I checked indexed papers and forward citations, arXiv, DataCite including Zenodo, figshare and the Valency prefix, Mathlib, [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Conway99Graph.lean), open-math-agents, Hexagon, Palomar, the Omega tracker and problem tree, Principia MathDB, Lee Marshall's releases and results, the Justin Sun Prize tracker, the OpenAI manuscript index, personal GitHub projects, both graph-theory-AI indexes, open-problems-catalog, count-ex-machina, mathdiscoveries.org and web results including Wikipedia, X, trureturing.org, aixiv.online and erdosproblemaday.com. The OEIS archive supplies Conway's source. No numbered Erdős or group-notebook problem is the target. Some checks reached only indexes or snippets. An OpenAlex refresh and one Semantic Scholar request were rate-limited.

The initial nonexistence claim at arXiv:2610.16266 was superseded by [version 2](https://arxiv.org/abs/2610.16266v2). The [J-STAGE audit](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/STATE.md#unrestricted-outer-edge-moments-and-status-audit) identifies a common-neighbor overcount in equation (88). The [11 December update](https://doi.org/10.5281/zenodo.25077422) concerns automorphisms. I found no general resolution or earlier derivation of these binary bounds in this search.

## Improvement to rank 89

The [four-word argument](FOUR-WORDS.md) uses the weight congruence above and the grid crossing count in [the Conway archive](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/grids-and-triangles/grid_intersections.md). The [research receipt](https://github.com/1337isnot1337/solved-conjectures/issues/1352#issuecomment-7655875568) links the proof and author checks. The graph's existence and the possibility of a nonzero kernel remain open.

Run `python3 -B check_four.py` here. The [checker](check_four.py) tests 84 weight triples and 758 size and edge choices, the grid bound, and the character and Gram comparisons. The final strict inequality has integer margin 377,856.

## Reproduction

Run `python3 check.py` from this directory. The script evaluates the fifth-degree identity for all 100 weights by direct binomial sums. It checks the spectral and integer cutoffs, enumerates the even profiles of the shortened moments and tests the final subset sum. The output gives the upper bound 3477 before rounding down to a power of two, the shortened weight interval and one extremal profile before the subset-sum contradiction. These checks do not enumerate graphs. No independent review, refereeing or Lean verification is claimed.
