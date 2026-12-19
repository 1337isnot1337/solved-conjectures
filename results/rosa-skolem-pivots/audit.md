# Sources and checks for the Skolem pivot questions

**11 December 2026.** This is a written, AI-assisted result of the
solved-conjectures project. The source check and proof audit were
performed in the same research thread as the proofs. No independent
review or external refereeing has taken place. The [Lean formalization](FORMALIZATION.md) is partial.

## Source match

The primary target is the three questions at the end of
[D. Dyer, I. Payne, N. Shalaby and B. Wicks, *On the graceful conjecture
for triangular cacti*, Australasian Journal of Combinatorics 53 (2012),
151–170](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=19).
The project [claim and dated progress](https://github.com/1337isnot1337/solved-conjectures/issues/1558)
treat the three questions together.

* Pages 152–154 give the labelling rules, order and pendant convention.
  A pendant here is any triangle outside the largest windmill at one
  vertex, even if further triangles grow from it. For Question 3 the
  hub is unambiguous once the number of vanes is at least $`m+2`$.
* Definitions 2.8–2.10 and the proofs on pp. 158–161 use an index
  $`i`$ with $`b_i+i`$ an allowed position. They shift its triple by
  $`i`$. The two base forms on pp. 158–159 and 160 both appear in the
  [coverage proof](proof.md). Allowing the choice separately for every
  index, without requiring compatibility, only strengthens the upper
  bound. The positive results for both forms use this explicit choice
  at each index and achieve pairwise compatibility. The
  [exact criteria](construction.md) treat the standard form on its
  own separately. It has two high labels before translation.
* Question 2 attributes pivots to windmills. Definitions 2.5 and 2.8
  and Corollary 4.2 distinguish pendant triangles on the graph from
  the indices used to make them. At exactly $`n/4`$ pendants the
  example for $`n\ge20`$ misses every pivot construction, even when
  the sequence may have more pivots. This answers the coverage question for graphs
  without presupposing their realizability. If realizability is built
  into the set to be covered, the question changes as noted in the
  [statement](proof.md).
* [A. H. Alkasasbeh, D. Dyer and N. Shalaby, arXiv:2006.16396v2,
  pp. 10 and 23](https://arxiv.org/pdf/2006.16396v2#page=23) distinguish
  pivoting from translating by an arbitrary constant. Their Type (k)
  already shows the problem with the low vertex for three pendant
  triangles and uses more general translations. Their result covers
  all types through three pendants. Theorem 4.2 concerns a four-pendant
  subclass at sufficiently large orders. Their extension theorem starts
  from an existing labelling with zero at the specified vertex.
* Rosa's original paper is *Cyclic Steiner triple systems and labellings
  of triangular cacti*, Scientia, Series A 1 (1988), 87–95. I used the
  formulation on [p. 2 of the 2021 preprint](https://arxiv.org/pdf/2006.16396v2#page=2)
  and checked it against pp. 151–154 of the 2012 paper. I did not
  retrieve a complete scan of the 1988 original.
  [Alkasasbeh's thesis, Chapter 5, Problem 1](https://memorial.scholaris.ca/bitstreams/b9c9672c-a754-46e3-a18a-83d0f0d4c9ea/download#page=153)
  asks about four or more pendants. The [linear theorem](linear.md)
  is partial toward that question and Rosa's conjecture.
* [Q. Shirazi, expanded revision of 22 September 2026](https://doi.org/10.5281/zenodo.22905151)
  reports all orders with four pendants and gives the 38 configurations
  in Proposition 3.1. The four-pendant count and those labellings are
  prior work. Neither the linear construction nor the proof for
  arbitrary fixed configurations assumes that paper's correctness.
* Ordinary and hooked extensions use [J. E. Simpson, Discrete Mathematics
  44 (1983), 97–104](https://doi.org/10.1016/0012-365X(83)90008-0)
  in the precise form of [Dyer et al., Theorem 2.2](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=7).
  The ordinary Skolem existence criterion appears on p. 154 of that
  paper.
* Rooted triangular cactus enumeration is classical. See
  [P. Leroux, equation (51) and Propositions 3.8–3.9](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1r32/pdf#page=21),
  [OEIS A003080](https://oeis.org/A003080) and
  [A003081](https://oeis.org/A003081). The [classification](classification.md)
  specializes the rooted decomposition by recording nonempty vanes
  and deleting the empty ones. The first-form count also uses the
  classical rooted trees of [A000081](https://oeis.org/A000081).
  No novelty is claimed for these underlying enumerations.

## Bounded prior-resolution search

The search used the paper titles, author names, arXiv identifier,
triangular cactus and cacti, Dutch and triangular windmills, pendant
configurations, Skolem pivots, graceful and near-graceful labellings,
root degree and the first configuration counts. It included the
following sources.

* The original papers above, the thesis, the 2026
  [Gallian survey](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf#page=20),
  arXiv, Crossref, Semantic Scholar, OpenAlex and DataCite, including
  Zenodo, figshare and ResearchGate records. Semantic Scholar's citing
  titles for the 2012 paper led to the three-pendant work, variable
  windmills, a survey and rainbow edge colouring. The three available
  citation records for the 2021 preprint concerned tree edge sums,
  planar graph colouring and [variable windmills](https://doi.org/10.61091/ars159-11).
  That last subject includes several polygon lengths at one hub.
  It does not give arbitrary attachments away from it.
* The OEIS, graph enumeration papers, the Wikipedia open problem
  list, author and social searches, GitHub issues and pull requests
  including closed ones, personal proof repositories, the Omega
  tracker, Principia Math, Lee Marshall's result index, Hexagon,
  Palomar, formal-conjectures, Mathlib and other formal or AI-result
  indexes listed in the project's prior-art guide. Searches included
  the OpenAI manuscript collection, Justin Sun Prize, open-math-agents,
  graph-theory-AI, open-problems-catalog, count-ex-machina,
  mathdiscoveries.org, erdosproblemaday.com and aixiv.online.
* Both project catalogues and the research notes. The tree-labelling
  project [#407](https://github.com/1337isnot1337/solved-conjectures/issues/407)
  concerns a different problem. The matching conjecture here concerns
  triangular blocks and three differences per block. A search by
  object, source and question found no other matching target.

These checks found no earlier answer covering the pivot-density and
windmill questions or the uniform linear labelling bound. The stable
multiset formula is a direct use of the older rooted decomposition.
This was a bounded search, with incomplete coverage of unindexed
sources. OpenAlex citation endpoints and some additional Semantic
Scholar requests were rate-limited. Index and title searches cannot
rule out differently worded results.

## Proof audit

1. A pivoted triple of index $`i`$ uses the small label $`i`$. Even
   mixing the two permitted forms, the only additional occurrence
   is at $`i/2`$. This is why the obstruction uses incidence three.
   At a high label, the surviving position, the shifted endpoint
   and the possible doubled index must all be counted. The
   [hub proof](proof.md) treats the last case separately. The
   obstruction at $`n=20,m=5`$ uses an additional restriction. The
   small label cannot be shared with an unshifted vane.
2. In the marked series the correction for the root is a single
   monomial. Equal-sized descendant patterns cannot nest. The
   labelled convention weights rooted types by reciprocal
   automorphism order. For the radius comparison the implicit
   derivative is taken **before** adding the root correction.
   Fekete's lemma supplies an all-orders lower bound, which a
   limsup by itself would not give.
3. In the [linear construction](linear.md), the coordinates in the
   small Skolem segment are nonpositive. The freeable positions in
   the suffix are positive and smaller than any suffix difference.
   The two working offsets form a matching across all candidates.
   A previously assigned auxiliary index can block a low child,
   just as a previously assigned low child can block a new auxiliary
   index. Both are charged to the same set of used low labels.
4. In the [path construction](construction.md), if a triangle is
   joined by a small label to the next, the indices halve. There is
   at most one incoming arrow and the last small label is private.
   Conversely the construction handles an attachment at **any**
   triangle of such a path, including an interior one. The exceptional
   choice $`L=9`$ when $`s=1`$ ensures no other selected index uses
   the segment prescribing the old corner. Each other selected
   segment has a larger unused predecessor. Every required release
   there is a distinct left position of an unshifted pair. Old high
   labels come from positions of unshifted pairs or right positions
   of pivots. None uses a left position of a pivot, so later
   attachments also respect pivot compatibility.
5. The [recurrence for both forms](classification.md) counts each
   rooted type once. Being able to receive an arrow implies being
   able to stand alone, and the remaining cases are split according
   to whether an outgoing arrow to the parent is essential. The
   independent direct test may always stop at a private corner. If
   an orientation continued from there, deleting that outgoing
   arrow would preserve the conditions.

## Finite verification

The [first script](check.py) checks the digit permutations, the
coefficient tables and all 23,261 stable configurations with one
through nine pendants. It grows configurations by individual
attachments and searches for paths directly. It compares all three
counts with the generating functions. For every successful path test
it constructs the prescribed pairs, reconstructs the incidence
structure and tests the changed labelled triples against their
original differences. Through three pendants it also expands all
the unused pairs and verifies the entire labelling.

Only the [small-order supplement](proof.md) to Question 2 relies
on computation. The script decodes all 54 witnesses for $`m=1,2,3,4`$,
checks every edge difference and compares the resulting rooted types
with the complete sets grown above. For the reading requiring exactly
$`m`$ available pivots, it also checks $`m=1`$ and exhausts the possible
completions for the specified counterexamples at $`m=2,3,4`$. These
checks concern the two specified pivot forms, with the choice made
at each index. They do not rule out other ways to label the graphs.

The [linear checker](check_linear.py) tests the candidate sets for
every allowed coordinate at each tested size and verifies 6,767
full labellings. It uses the shortest permitted suffix at each of
the 6,719 configurations. For one, two and three pendants it also
tests the next three orders, covering every residue class. The
additional suffix data specify changes to left endpoints. The
script verifies every position, index and hook before using those
data.
