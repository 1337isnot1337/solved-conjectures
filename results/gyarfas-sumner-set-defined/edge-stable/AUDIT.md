# Edge stability, polynomial bounds and proof checks

[Proof](PROOF.md) · [Finite checker](check.py) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/320)

## Target and scope

Gyárfás, *On Ramsey covering-numbers* (1975), and Sumner, *Subtrees
of a graph and chromatic number* (1981), asked whether every fixed
induced tree exclusion bounds chromatic number in terms of clique
number. See [Scott and Seymour, Section 3](https://arxiv.org/abs/1812.07500)
and [Nguyen, Scott and Seymour, Conjecture 1.1 and the polynomial
question in Section 3](https://arxiv.org/abs/2302.08922). The latter
paper cites the original sources as references 2 and 14.

This result proves the polynomial assertion **for every edge-stable
class**. In the rank formulation there are no restrictions on the
excluded tree or forest, and no representation is needed. The new
condition for this case of the conjecture is an a priori bound on the
Littlestone dimension of neighborhoods. It concerns the test of
adjacency to a vertex. All finite graphs have finite rank, and the
polynomial here depends on the rank bound. Thus this is a partial
theorem toward unrestricted Gyárfás–Sumner.

For the standard half-graph formulation use Malliaris and Shelah,
[*Notes on the stable regularity lemma*, Definition 1.5 and Fact
1.7](https://doi.org/10.1017/bsl.2021.69) ([author copy, pp. 418–419](https://shelah.logic.at/files/217705/notes_on_the_stable_regularity_lemma.pdf#page=4)).
A special tree of height $`r`$ there is precisely a binary test tree
of height $`r`$ with all leaves realized. The labels on tests and
realizations may be reused when consistent. The strict and weak
half-graph inequalities give equivalent boundedness by dropping
an endpoint in one side. The rank proof uses no estimate on the
conversion factor. It uses no stable regularity partition.

A fixed-dimensional equality test has bounded half-graph length by
the Ramsey argument in the proof. This recovers polynomial boundedness
in the [set-defined case](https://github.com/1337isnot1337/solved-conjectures/tree/0a2201b0a88c6b3283af3e8dffdb96e91687de25/research/gyarfas-sumner/set-defined).
The earlier proof gives the direct exponent $`2^d-1`$ in the tuple
dimension. Edge stability also treats classes without a bounded
equality representation. For example, incidence graphs of all finite
projective planes contain no four-cycle, hence no half-graph of
length four, yet have unbounded degeneracy. A weakly sparse
set-defined class has bounded degeneracy, as recalled in
[Adenwalla et al., Section 2](https://arxiv.org/abs/2607.23754v2).
The example is bipartite and only illustrates the scope of the
hypotheses. Deleting arbitrary edges may destroy edge stability.

## Development and verification

Developed in the Cinna Davis repository on 12 December 2026. The
[first outline](https://github.com/1337isnot1337/solved-conjectures/issues/320#issuecomment-7650747553)
used an alternating ladder and gave a nonpolynomial recurrence.
The [strengthening](https://github.com/1337isnot1337/solved-conjectures/issues/320#issuecomment-7650812746)
uses finite witnesses to rank and a separate clique-index partition.
This is an author-side audit. There is no independent referee report
or Lean verification. The [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
is in force for this submission.

### Points checked in the proof

1. **Ambient tests.** Keep all vertices of the original graph as
   available tests through the induction. A full binary tree is
   witnessed by at most one vertex per leaf. Shrinking a subset
   preserves any upper bound on its rank, even with those ambient
   tests. In rank zero, equal neighborhood indicators imply independent
   twin classes in a loopless graph. The quotient degree bound uses
   the number of pieces covering a single vertex's neighborhood.
2. **Cover number versus rank.** Two lower-rank sets can have union
   of rank $`r`$. The incidence proof therefore demands intersections
   of cover number **greater than two**, rather than just rank $`r`$.
   If two different predictions were assigned to one piece, a test
   separating them would leave rank $`r`$ on both sides of the
   piece. This would increase its rank. Counting distinct predictions
   instead of pieces handles duplicates at many sources.
3. **Direction of the arc.** An arc from $`P`$ to $`Q`$ uses a
   witness inside $`Y\cap Q`$ for one piece predicting $`P`$.
   Every piece predicting $`Q`$ then has all but at most $`2^r`$
   small sets inside $`P`$. This bounds **indegree**, which suffices
   to give a proper coloring of the undirected interaction graph.
4. **The diagonal.** A prediction may meet its own piece in full
   rank, as in a large clique. Maximal clique indices are local to
   each prediction. For a fixed prediction, even though the positions
   of the indices in the sorted list may vary, each part uses at most
   $`b`$ of its indices. The exceptional sets of those clique members
   cover the entire diagonal intersection in the part. This is the
   only palette cost involving the clique number.
5. **Inducedness.** All indices and colors are fixed before forming
   layers. In a fixed large coordinate, exclude predictions of its
   color containing any earlier image. This forbids new membership
   in an old prediction as well as old membership in the new
   prediction. An earlier nonparent outside the parent's prediction
   removes only one further small set of candidates. Every chosen
   child is an actual neighbor of the parent. The proof maintains
   the two-way condition even for parents and children.
6. **Uniformity.** The layer partitions for different coordinates
   can be taken separately and intersected. Each of their bounds
   on the cover number survives restriction. The parameter update
   $`b\mapsto bK`$ depends only on the current rank, cover size
   and tree. The polynomial degree can therefore be read as the
   sum of the cover sizes at the successive positive ranks.

## Reproducible diagnostic

Run `python3 check.py` in the directory of the [checker](check.py),
with assertions enabled. The 12 December run enumerated all 1,099
labeled simple graphs on one through five vertices. For each it
computed ranks of all subsets by binary splits and minimum cover
numbers by subset dynamic programming.

It tested 10,484 piece instances of cover number greater than two,
28,938 ordered interactions satisfying the rank condition including
diagonal ones, and 42,326 nonempty choices of local clique indices.
The interaction bound was attained 5,244 times. The negative control
found 22,344 unordered instances with equal full intersection rank
but different predictions. These illustrate why the incidence
argument uses cover numbers. This diagnostic concerns intermediate
inequalities on small graphs. The result for all sizes uses the proof.

## Bounded search for previous results

The screen on 12 December expanded the
[set-defined search](https://github.com/1337isnot1337/solved-conjectures/blob/0a2201b0a88c6b3283af3e8dffdb96e91687de25/research/gyarfas-sumner/set-defined/AUDIT.md)
to edge stability, half-graphs, ladder index, bounded Littlestone
dimension, binary tree rank, thicket dimension, stable graphs,
chromatic bounds and induced forests, with accented and unaccented
names for the conjecture.

* The [stable regularity theorem](https://arxiv.org/abs/1102.3904)
  gives control of densities. [Halevi, Kaplan and Shelah I](https://arxiv.org/abs/2007.12139)
  and [II](https://arxiv.org/abs/2103.13931) work under large infinite
  chromatic cardinal assumptions. They are not uniform finite thresholds.
  Their [infinite-clique paper](https://arxiv.org/abs/2408.05605)
  likewise concerns infinite graphs. A [polynomial bound for bounded
  boxicity](https://doi.org/10.5802/igt.17) uses a different representation
  hypothesis.
* [Nguyen, Scott and Seymour](https://arxiv.org/abs/2302.08922)
  give a path-induced tree theorem that permits edges between
  branches. [Bierbaumer and Bucić](https://arxiv.org/abs/2611.06699)
  give a general polylogarithmic bound depending on graph order.
  The [Erdős 738 discussion](https://www.erdosproblems.com/forum/thread/738)
  and [working report](https://www.erdosproblemaday.com/report/738)
  concern the triangle-free case.
* Both permanent branches, issue and PR searches found the related
  shift and equality-test work in this same thread. Other hits
  concerned model-theoretic questions with infinite cardinals and
  Littlestone dimension in learning theory. The screen included
  arXiv, DataCite including Zenodo, Figshare and Valency, Crossref,
  available author and citation records, Mathlib, formal-conjectures,
  open-math-agents, Omega, Principia, ai-math-results, the Justin Sun
  prize, OpenAI's manuscript index, graph-theory-AI, count-ex-machina,
  open-problems-catalog, Hexagon, Palomar, mathdiscoveries, aixiv,
  Wikipedia and indexed social posts. Some checks were index-level.
  OpenAlex and several Semantic Scholar queries were rate-limited.
  Semantic Scholar returned three citations for the second
  Halevi–Kaplan–Shelah paper.

No matching finite theorem was identified in this search. It cannot
exclude missed or unpublished work.
