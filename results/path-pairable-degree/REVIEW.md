# Path-pairable graphs, sources and proof audit

Author audit of the [written proof](PROOF.md), 11 December 2026, with a
later account of the Lean proof. No independent mathematical review or
external refereeing is claimed.

## Source and scope

* [Faudree, Gyárfás and Lehel, *Path-pairable graphs*, Theorem 4
  on p. 155 and the problem on p. 156](https://users.renyi.hu/~gyarfas/Cikkek/91_FaudreeGyarfasLehel_PathPairableGraphs.pdf#page=11)
  bound the order at maximum degree $`k`$ by $`2k^k`$ and ask for a good
  estimate of $`f(k)`$. Their definition uses every vertex as a terminal.
  Our lower-bound argument repeats their distance method with an
  immaterial change from 2 to 4.
* [Mészáros, *On path-pairability in the Cartesian product of graphs*,
  p. 744](https://www.dmgt.uz.zgora.pl/publish/pdf.php?doi=1888#page=2)
  and [Győri, Mezei and Mészáros, *Note on terminal-pairability in
  complete grid graphs*, arXiv v1, p. 1](https://arxiv.org/pdf/1606.06826#page=1)
  state that the degree lower bound is conjectured to be asymptotically
  sharp. The latter paper obtains degree of order $`\log n`$ using
  complete grids. See also the [journal version](https://doi.org/10.1016/j.disc.2017.01.014)
  and the explicit interval for $`\Delta_{\min}(n)`$ in
  [Girão, Mészáros, Popielarz and Snyder, p. 2](https://arxiv.org/pdf/1705.06068#page=2).
* The claim here is for unrestricted simple undirected graphs, at all
  sufficiently large even orders. It does not impose a product form,
  planarity, prescribed degrees or an online service rule. It gives
  the least possible maximum degree with relative error tending
  to zero. For $`f(k)`$ the relative error statement is on its logarithm.
* This is a different quantifier from [routing almost every request in
  the directed binary cube](https://github.com/1337isnot1337/solved-conjectures/issues/1479).
  Here the graph may be designed, but all pairs must be served.

## Related constructions

The reserve uses the classical [Beneš rearrangeable network](https://doi.org/10.1002/j.1538-7305.1964.tb04103.x).
All costs and its coloring proof are included. The main network uses
only one pass over the coordinates. Its entrance and exit choices,
the bound uniform over cost functions and pairings, and the spare
capacity after rounding are central to getting constant one.

In [Frieze, Theorem 1](https://www.math.cmu.edu/~af1p/Texfiles/edp.pdf#page=1),
the number of pairs guaranteed in a sufficiently strong regular
expander is a constant times $`nd/\log n`$ for degree $`d`$. See also
[Draganić and Nenadov](https://arxiv.org/abs/2310.13082) for online
routing with removals. At the degree considered here this scale is
$`o(n)`$. Such guarantees for a restricted number of pairs would be
relevant to a reserve. They do not by themselves route the entire
pairing at this degree.

## Points checked in the proof

1. The order is prescribed before the factors are chosen. Rounding
   a single common radix could change its high power by a large factor.
   The mixed product overshoots by at most one rounding ratio. The
   relative overhead in the number of stages is
   $`(21+o(1))\log u/u`$. The radix allowance of
   $`100\log u/u`$ pays for it, the capacity margin and the port groups.
2. All physical edges are simple. Consecutive omitted positions differ,
   so two different words cannot index the same pair of groups between
   those stages. Coloring visits uses the preceding **vertex**, not
   just its group. The penultimate groups let the last coloring respect
   both the incoming vertices and the prescribed exit vertices.
3. The matching can depend on the entire list system. The first
   exception bound is for whole rows of the cost matrix averaged over
   an entrance list. A second bound removes biased exit lists. For
   what remains, a bad matching of size $`s`$ imposes $`s`$ tests on
   independent exit lists conditional on all entrance lists. The
   exponent per test has order $`\delta^3r^2`$, which dominates
   $`\log n`$. The log of the number of rounded price vectors is
   $`O(nD/u^{39})`$, smaller than $`\delta^3rn`$ by a factor tending
   to zero. No union bound with a single-list tail over all
   permutations is used.
4. The high-load ports are controlled by the number of terminals
   affected. A union bound demanding that no port has too many
   entries would cost too much. After trimming, all surviving
   terminals retain their full lists. Repetitions use one physical
   access edge, because any terminal uses just one choice.
5. The dual resource cost must be clipped at one before taking the
   list average. The untruncated mean is used only for the upper bound
   under independent uniform ports. Overload after rounding is
   estimated conditional on the pair's own choice. The resource
   capacities refer to edges, with no vertex-disjointness required.
6. The reserve has seven disjoint internal vertex sets. The modular
   access rule permits a common network even if the two terminals are
   internal vertices of two different networks. The absence of
   reciprocal access rules out using one undirected access edge twice.
   The balanced maps bound degrees deterministically. Their expansion
   estimate is needed only for sets of at most $`k_0`$ terminals.
7. The reserve is universal over those matchings, including after
   relabelling to avoid the first graph. This resolves the dependence
   of the exceptional set on all earlier routing choices.

## Lean proof

[`PathPair.PathPairable`](../../lean/Conjectures/PathPairDefs.lean)
requires the same graph to route every pairing of any subset of its
vertices. The paths may share vertices and must have disjoint edge sets.
At even order [`PathPair.complete_iff`](../../lean/Conjectures/PathPairExtend.lean)
proves equivalence with routing every pairing of the full vertex set.

In [the final theorems](../../lean/Conjectures/PathPairResult.lean),
`PathPair.degree_asymptotic` takes the limit along even orders.
`PathPair.order_asymptotic` proves $`\log f(k)\sim k\log k`$ for the
[largest even order](../../lean/Conjectures/PathPairMaximum.lean) at maximum
degree at most $`k`$. For all sufficiently large $`k`$,
`PathPair.realizes_degree` gives a graph at that order with maximum
degree exactly $`k`$.

Lean uses [finite price selection](https://github.com/1337isnot1337/solved-conjectures/commit/969e3ebdd0beb5ecb0a24141fc32a111cbd7be03)
to choose integral routes in place of the linear program and rounding
in point 5. The distance argument pairs vertices across two halves by
Hall's theorem.

The [verification report](https://github.com/1337isnot1337/solved-conjectures/issues/1541#issuecomment-7881173149)
records strict Lean elaboration with warnings as errors for the final
98 modules and matching sources for their 32 project dependencies.
The earlier commit records strict checks for the first 18 routing modules.

## Finite checks

[The script](verify.py) builds the edges of the simple layered graphs
separately from the routed paths. It tests that no two word indices
give the same edge, then checks path endpoints, membership and edge
disjointness. The bipartite coloring step uses alternating paths.

* The reserve test uses every permutation on four and six ports, then
  40 seeded permutations on eight ports. All 784 tests passed with
  19,584 edge uses. The seven access sets were tested for all ordered
  pairs of indices.
* The main test combines $`b^2`$ coordinatewise permutations to saturate
  every bundle and randomizes the port numbers subject to exact
  capacity. It also tests subsets. With radices $`(2,3)`$,
  $`(3,2,3)`$ and $`(2,3,2,2)`$, and group sizes 2, 3 and 4,
  all 72 tests passed with 64,200 edge uses.

These finite checks do not prove the list estimate, the linear program
bound or the asymptotic theorem. No computation is needed in the proof.

## Bounded prior-art search

Searches covered the authors, article titles, DOI and arXiv number,
path-pairable and terminal-pairable graphs, universal edge-disjoint
paths, expander routing, high-radix permutation and switching networks,
and variants of the degree question. I checked both permanent repository
branches and historical and current issues and PRs. The public search
included the Gyárfás paper archive, arXiv, journal and dissertation
records, and the Semantic Scholar citation lists for the grid paper
(12 records), the planar paper and the diameter note. The two
hypotheses of interest were a simultaneous guarantee for all pairs
and the leading degree constant.

Registry checks included DataCite with Valency, Hexagon, Palomar,
Omega Institute issues and tracker, Principia Math's source collection,
Lee Marshall's index and releases, Formal Conjectures, Mathlib,
personal repositories, Left to Solve, Justin Sun Prize submissions,
OpenAI's index, MathDiscoveries, aiXiv, Erdős problem resources and
graph theory problem and proof collections. Some checks were by title,
metadata, file tree or keyword. The Omega and Left to Solve trees
were truncated, some sites refused direct access and OpenAlex search
and citation requests were rate-limited. No prior result giving this
asymptotic was located. Absolute priority is not established by a search.
