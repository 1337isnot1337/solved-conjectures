# Sources and checks for the two local transversal bounds

**Scope on 11 December 2026.** Written partial results on
[Erdős 616](https://www.erdosproblems.com/616), tracked in
[issue 1019](https://github.com/1337isnot1337/solved-conjectures/issues/1019).
There is no independent mathematical review or Lean verification. See the
[temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).
Neither result gives the optimal unrestricted transversal number.

## Statement and comparisons

* The problem concerns **every** collection of edges with small union.
  Its contrapositive says that edges with empty intersection span at least
  $`3r-2`$ vertices, for all nonempty collections. We use it only on
  collections of at most four edges for the upper bounds.
* P. Erdős, A. Hajnal and Zs. Tuza, [Local constraints ensuring small
  representing sets](https://doi.org/10.1016/0097-3165%2891%2990074-Q),
  J. Combin. Theory A **58** (1991), 78–84. See also the
  [1991 bibliography](https://www.maths.tcd.ie/EMIS/classics/Erdos/1991.htm)
  and the [account of Theorems 3 and 6](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0616/claims/1991_09_01_erdos_hajnal_tuza).
  The publisher PDF was inaccessible in this search. We checked the
  statement and leading constants against these records, the problem
  page and the explicit arguments in the repository. We rederive both
  the minimum-pair estimate and the construction threshold. The
  coefficient comparison does not require inferring integer rounding
  from the problem page.
* The [21-uniform SAT certificate](https://doi.org/10.5281/zenodo.23441106)
  treats one uniformity. [Projective subspace results](https://doi.org/10.5281/zenodo.24765926)
  require a structured family. A [finite reduction](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7656)
  addresses evaluation by search. None gives a strict reduction of the
  unrestricted leading coefficient.
* The starting points in this project include the
  [petal estimates](https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/erdos-hajnal-tuza-local-transversals/NEAR-THRESHOLD-PETALS.md),
  [two-wing comparison](https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/erdos-hajnal-tuza-local-transversals/TWO-WING-BALANCE.md),
  [larger cores](https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/erdos-hajnal-tuza-local-transversals/LARGER-CORE-PADDING.md)
  and [shared-padding barrier](https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/erdos-hajnal-tuza-local-transversal/DENSE-CORE-SHARED-PADDING-BARRIER.md).
  The [new splitting argument](MULTIPLICITY.md) and
  [maximum-escape proof](COVER.md) remove the core assumption for the
  asymptotic gap. The [finite argument](DISJOINT-OMISSIONS.md) instead
  propagates exterior overlap from prescribed intersecting omissions
  to disjoint ones, reaching the construction threshold with a density
  hypothesis.

The bounded search used both spellings of Erdős, the number, the
authors and the 1991 title and DOI, covering numbers, local transversal
and representing-set variants. It included the problem discussion,
author bibliographies, cited and citing papers, arXiv, the repository's
two catalogues, issue and pull-request history, Mathlib and the formal
conjectures project. We also checked the Omega tracker and problem
sources, Principia Math, the Justin Sun awards, open-math-agents,
personal proof repositories, the OpenAI collection, ai-math-results,
open-problems-catalog, count-ex-machina and graph-conjecture collections.
Discovery searches included DataCite (including Zenodo, ResearchGate
and Figshare records), Hexagon, Palomar, aiXiv, the problem-of-the-day
and mathematical discovery sites, Wikipedia and indexed social posts.
The direct ULAM address failed and one long-title query on Hexagon
was rejected. Shorter queries worked. The search found no prior proof
of either claim. It cannot exclude unindexed or inaccessible work.

## Checks on the reasoning

1. Tiny overlaps are useful for estimates, but an application of the
   local hypothesis requires an actually empty intersection. In the
   pivot argument we forbid the actual residue of the third edge. In
   the last step the three representatives share $`(2/3+o(1))t`$
   points. The fourth avoids every one of them, even if it has to
   leave $`o(t)`$ of the other requested points unforbidden.
2. The minimization over witnesses discards any fixed number of choices.
   Hence the comparison works with three lists growing sufficiently
   slowly. No positive fraction of the original witnesses is required.
3. The extremal choice takes a diagonal sequence before further splits.
   Every use of the disjointness paths is finite for the selected
   $`0\lt d\lt 1/2`$. At $`d=1/2`$ these paths need not exist, which
   explains the separate four-set averaging argument.
4. In the core proof a prescribed omission can be smaller than the
   set of all core points an edge misses. Only unions of **prescribed**
   omissions are used to bound triple intersections from above.
   If an edge cannot supply $`t`$ omitted points, its excess core mass
   enters the span estimate instead.

Run `python3 -I -B check_parameters.py` from this directory.
The [script](check_parameters.py) tracks all possible union and common
intersection sizes for four omissions on the standard core for
$`1\le t\le12`$. It checks numerical inequalities for 14,070 admissible
triples $`(t,r,n)`$ through $`t=50`$, using the weakest permitted $`k`$.
These are finite checks of the bookkeeping only. The proofs supply
the unbounded arguments.
