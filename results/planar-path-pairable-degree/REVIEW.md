# Review of the planar degree bounds

Cinna Davis directed this project. Codex developed the proofs,
wrote the verifier and conducted the following author audit on
12 December 2026. There has been no independent review, external
refereeing or Lean verification. The [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
applies to this partial result.

## Statement and attribution

The [journal version](https://doi.org/10.37236/7291) of
Girão, Mészáros, Popielarz and Snyder, *On the Maximum Degree
of Path-Pairable Planar Graphs*, asks in [Problem 16, p. 13](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p18/pdf/#page=13)
for the minimum maximum degree for sufficiently large orders.
The [preprint, Problem 4.2](https://arxiv.org/pdf/1705.06068v1#page=13)
has the same question. The order is even and path-pairability
requires routing every prescribed partition into pairs by
undirected edge-disjoint paths, without requiring internal
vertices to avoid terminals of other paths.

Their Theorem 2 gives a linear lower bound. Their [Theorem 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p18/pdf/#page=4)
uses three hubs with independent sets of common neighbours to
obtain $`2n/3`$ at multiples of six. The [construction here](README.md)
uses four hubs, edges within pairs of common neighbours and an
assignment argument to obtain $`n/2+3`$ for every even
$`n\ge4`$. The [lower bound](LOWER.md) is $`2n/5-O(1)`$.
The leading coefficient and eventual exact value remain open.

For separators we apply [Joret, Lochet and Seweryn, Theorem 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p12/pdf/#page=2)
to the planar case, which also follows from earlier planar
separator results discussed in their introduction. In particular
their [Corollary 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p12/pdf/#page=3)
already implies linear maximum degree for path-pairable graphs
excluding any fixed clique minor. Take the order of the excluded
clique to be at least five, increasing it if necessary, and use
edge expansion at least one. This covers the adjacent Conjecture 15
of Girão and coauthors, which we exclude from the claim.

## Proof audit

* **Planarity and counts.** Repeated insertions can keep every
  face triangular until auxiliary edges are removed. No auxiliary
  edge is used by a route. A hub sees one edge per opposite pair
  of edges. In the case of three odd shares it sees at most two
  of the three upward roundings, giving the claimed bound.
* **Rounding.** Each open cell has two terminals and no demand
  within the cell. The remaining graph of choices has maximum
  degree two, allowing a double edge. Independence of the selected
  coordinates in that graph makes each cut mean affine when they
  vary together. Parity persists for every assignment because the
  number of assigned terminals at a hub stays fixed. The original
  draft missed the seven-cycle among components of independence
  number three. The [correction](https://github.com/1337isnot1337/solved-conjectures/commit/45c87cd0d79a8b9a818c9bb26ff8ce8cfd9a1557)
  uses seven shifts of a three-edge matching and gives
  $`49/12<33/8`$. The worst combined variance bound comes from
  independence numbers two and one. Only the three cuts into
  pairs need a probabilistic estimate.
* **Integral paths.** In the two-demand case the lower half-sum
  is integral by parity at the fourth hub, and the upper by parity
  at the third. The cut bounds guarantee enough remaining
  paths through the first two hubs. When the paths are expanded,
  using a vertex inside a reserved route does not consume its terminal
  edge. Removing cycles from individual walks preserves disjointness.
* **Separators and cuts.** The recursive separator costs sum by
  component size, with no multiplicative logarithmic loss.
  Before passing to finitely many hubs it matters that each
  discarded edge is charged at most four times to the small
  neighbourhood cuts. For the large ones there are at most three
  cuts, so their variance estimates can use the total discarded
  edge count. The grouping step bounds the number of cuts
  needed to discard light hubs independently of the order.
* **The octahedron.** The schedule gives every support exactly
  its available limiting mass, including the boundary cases
  $`q=p`$ or $`r=p`$. The argument uses actual hub incidences.
  A path may wander inside a piece. Its two terminal segments
  still need one hub edge each, and a transfer needs two.
  After exceptional paths are removed, saturation forces the
  two endpoint bounds separately for each support. Counting a
  path twice in the final cover can only weaken the contradiction.
* **Bounded error.** The first limit alone gives a sublinear
  exceptional set. The second use of the separator theorem must
  have cost sublinear in the number of exceptions. The chain
  decomposition isolates all but $`O(b+1)`$ vertices from the
  part needing separators, using a bounded number of interface
  edges. A clean end face can contain a diagonal but has only
  two good vertices and no other noncore vertices. The five
  final cuts are small because $`c`$ is fixed strictly below
  one half. The contradiction proves boundedness without a
  numerical bound on the additive constant.

## Reproducible checks

Run `python3 -I -B verify.py` from this directory. The program
uses exact arithmetic and the Python standard library.

1. It tests all prescriptions through 600 cells for the degree
   and cut estimates, and enumerates the possible residual
   component bounds for independence number at most three.
2. It tests all $`7^6=117649`$ signed supply surpluses between
   minus three and three. It finds integral routes by direct path
   search in all 2,958 cases satisfying cut feasibility and parity.
3. It constructs edge-disjoint walks for all 11,463 pairings
   combined at even orders four through twelve. It checks the
   endpoints and removes each traversed edge from a set of the
   actual graph edges, detecting any reuse.
4. It checks the labelled six-vertex complements and every
   transfer in the octahedron schedule, and verifies the mass
   and gap identities on the three basis directions
   $`p,q-p,r-p`$.

These checks are finite. The general arguments do not require
a computation.

## Bounded prior-resolution search

Checks before the claim and again before publication on 12 December
2026 used the authors, the DOI and arXiv number, both problem
numbers, path and terminal pairability, excluded minors, planar
routing and extremal degree. The [author bibliography](https://sites.google.com/view/antonio-girao/papers-and-preprints)
and preprint and journal sources were compared. Semantic Scholar
queries by both identifiers returned the [diameter paper](https://arxiv.org/abs/1707.04247)
as the one citing work. It treats a different parameter. Crossref
and OpenAlex also indicated one citation. The OpenAlex forward
query was throttled.

The search included DataCite covering Zenodo, figshare, ResearchGate
and Valency, arXiv, aiXiv, Hexagon, Palomar, Omega issues, PRs and
problem files, the Justin Sun Prize, personal repositories,
MathDiscoveries, OpenAI's manuscript index, and available copies
or indexes of Principia, Lee Marshall's results, Mathlib, formal-conjectures,
open-math-agents, graph-theory-AI, open-problems-catalog
and count-ex-machina. Some were metadata, file-name or index
searches. Access to social media, MathDB, Wikipedia and the
[Cambridge thesis record](https://doi.org/10.17863/CAM.32787)
was incomplete. The available thesis text differed from the
description on the relevant chapter. I found no prior resolution
or equivalent bounds in the material checked. This cannot exclude
unindexed work.

The catalogue comparison on main `d169ea9ce` and research
`7a166284c`, including open and closed issues and PRs, distinguishes
the [unrestricted degree problem](https://github.com/1337isnot1337/solved-conjectures/issues/1541)
from this [planar problem](https://github.com/1337isnot1337/solved-conjectures/issues/1655).
The [bounded-error argument and checks](https://github.com/1337isnot1337/solved-conjectures/commit/7a166284c9d71b62719aaee98cb1ede8513b4155)
are preserved in the research history.

## Further partial results on 12 December 2026

The [disjoint-support construction](exact-routing.md) works at the two-fifths
scale on its specified pairs. The proof checks the Euler orientation and the
one-unit correction to the integral table. The verification script expands
routes into the graph itself. The [rounded bound](exact-lower.md) applies
to **all** sufficiently large path-pairable planar graphs of even order. Its
last step uses the odd used degree at every terminal. A shortcut through
a guard incurs ten unused incidences, more than the four it can save.

The [subcubic obstruction](exact-cells.md) charges an odd cycle formed by
three two-vertex components. It uses a separate pairing for each cut. This
is allowed because an integral routing is required for every pairing.
A limiting construction attaining the lower coefficient needs a positive
proportion of vertices of degree at least four.

The [half-integral construction](exact-half.md) does route arbitrary
pairings of all vertices, including the hubs. It uses doubled edges.
The verifier is needed for the price inequalities and for rounding the
twelve variables for demands on disjoint types. I checked that the
enumeration uses exact integer arithmetic, includes pairs of equal types
in the price test, and excludes a rounding pattern only when no convex
combination of covers can realize its tight and fractional rows. The
contraction uses five distinct types, so it does not merge parallel
hub edges. There is no inference from this result to an integral routing.

Cinna Davis directed these extensions. Codex developed the arguments and
performed the author checks. They have had no independent mathematical
review or Lean verification. The [research record](https://github.com/1337isnot1337/solved-conjectures/tree/ef13f7271d7a8d35339a54087e94aded8c9e5c7c/research/planar-path-pairable-degree)
and [search update](https://github.com/1337isnot1337/solved-conjectures/issues/1655#issuecomment-7646795728)
give the context. A further search for fractional path-pairability,
planar terminal pairability and half-integral routings found related
multiflow theory, including [the five-terminal literature](https://www.math.nagoya-u.ac.jp/~hirai.hiroshi/papers/rev_packing.pdf#page=2).
Here the demands range over the entire vertex set. No exact determination
of the original minimum surfaced in the sources checked. The new results
narrow the integral question and settle the leading coefficient of a
relaxation. The original question remains open in this work.

## Integral separation

The [square argument](square.md) strengthens the earlier lower bound to
$4n/9-O(1)$ for every integral routing. It separates the leading coefficient
from that of the half-integral problem. The proof records a corrected sign
in an earlier sketch and the [checks](square.py) include all allowed price
comparisons and all 256 group subsets. The unrestricted upper bound
remains $n/2+3$. [Research receipt](https://github.com/1337isnot1337/solved-conjectures/issues/1655#issuecomment-7651370662).
Cinna Davis directed the work. Codex developed the argument and checks.
There has been no independent review or Lean verification.
