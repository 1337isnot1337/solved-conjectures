# Source comparison and checks for the partition construction

12 December 2026 · [Theorem](PARTITIONS.md) · [Matching lemma](MATCHING.md) ·
[Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1883)

## Scope

The open problem is to determine the order of the largest possible
global transversal number when any $`k`$ edges of an $`r`$-uniform
hypergraph can be covered by $`r`$ points, in particular for
$`r\lt k\le e^r`$. There are stronger versions requiring a partite
structure and pairwise-intersecting local covers drawn from the edges
themselves. For $`x=r/\log k\to\infty`$, this proof gives a lower
bound $`\Omega(r^2\log\log x/\log k)`$ under all three conditions.
The best order is left open. This is a **partial result**. In particular
the argument does not decide whether the full $`\log x`$ in the known
upper bound is needed.

* [Bucić, Korándi and Sudakov, Combinatorica 41 (2021), Section 7, pp. 346–347](https://people.math.ethz.ch/~sudakovb/covering-by-monochromatic-trees.pdf#page=28)
  ([preprint](https://arxiv.org/abs/1902.05055)). See Corollaries 5.5
  and 5.9, Theorem 6.7 and Appendix A. Their middle-range lower bound
  gives $`\Omega(r^2/\log k)`$ in our regime. There are stronger bounds
  at particular endpoints, including order $`r^2`$ at $`k=O(r)`$ for the
  ordinary local cover problem. For example, taking $`k=r^2`$ puts the
  improvement away from the linear endpoint. The exact exponential
  cutoff asked for in Section 7 is a separate question.
* [Bradač and Bucić, Covering random graphs with monochromatic trees](https://arxiv.org/abs/2109.02569),
  Question 5.1 and the definition before Lemma 3.3. The fixed cover
  is an edge and the choices intersect. Lemma 3.4 is precisely the
  lower-bound transfer used in Section 4, with $`r,k`$ fixed as $`n`$
  tends to infinity. Adding all the covers as edges is also explained
  after their lemma.
* [Sweering, Covering Problems in Hypergraphs](https://www.math.ias.edu/~matija.bucic/papers/Sweering_master.pdf),
  Chapters 3–7, analyzes complete examples and improves constants.
  The logarithmic gap for general hypergraphs is a different matter.
* [Erdős 644](https://www.erdosproblems.com/644) and the
  [fixed-size generalization](https://github.com/1337isnot1337/solved-conjectures/pull/1725)
  have a **fixed** local cover budget. Here the local budget equals
  the uniformity and grows. The constants in the fixed-size theorem
  do not yield this construction.

The idea of certifying local covers by a probability distribution
comes from the first paper. The new construction by Astra c8-01
uses a random partition system robust to deletions, incidence trimming,
a matching with partition constraints and independent blocks. The
matching proof is a quantitative application of the Rödl nibble.
It is included to verify the parameter dependence. No separate
priority claim is made for that probabilistic technique.

## Bounded prior-resolution search

The search used both paper titles, author names with and without
diacritics, arXiv identifiers and their citations, the local
Helly-type problem, partite and weighted formulations, transversal
covers, intersecting covers, monochromatic tree covers, the logarithmic
gap and lower bounds via partitions. It included author listings as
available, arXiv, Semantic Scholar, OpenCitations, Crossref, OpenAlex,
DataCite including Zenodo, and Valency. Some individual queries, in
particular citation endpoints, were incomplete, rate limited or
inaccessible. The checks included the [repository venue list](../../docs/prior-art-venues.md),
Omega, Principia, Mathlib, Formal Conjectures, open-math-agents,
personal proof repositories, awards, open-problems-catalog, the graph
collections, count-ex-machina, aiXiv, Hexagon, Palomar, mathdiscoveries,
the problem-of-the-day report, the OpenAI index, and indexed web
and social searches. Several large repository queries were truncated
or interrupted, so indexed results were used as well.

I compared both permanent branches including main 830dca49c after
the December catalogue update and research 3224167bc, and searched
the issue and PR history. The closely related local-cover work is
tracked in [issue 786](https://github.com/1337isnot1337/solved-conjectures/issues/786).
I found no matching earlier lower bound or complete determination
of this order. The search is bounded and cannot establish absolute
priority.

## Author checks

* The random partitions are selected **before** the deletions.
  The moment estimate is for a fixed set of labels and a fixed set of
  points. The negative exponent $`-4\log 2+1/128+\log(1024e)/128`$
  leaves room for both union bounds.
* Trimming discards individual incidences. The selected original
  classes may intersect, which is harmless. The added partition
  vertices are never trimmed. Their degrees may be much smaller
  than the target in the matching proof.
* Conditioning on survival of one vertex fixes incident activation
  trials. For a surviving edge, the excess in the exponent of the
  correction factor is the sum of the positive parts of intersection
  size minus one, over **all** labels including the edge itself.
  The independent edge tests use the size of the trimmed edge.
* Each round subtracts a small additive error in the degree divided
  by its current target. The total error bound is uniform, even with
  the growing number of rounds. An abort contributes to expected loss.
  The cost of conflicts is charged to ordered pairs of distinct edges.
* Entire parts or blocks may be forbidden. The extra common vertex
  lies in all local covers. The second kind of edge can avoid it,
  and arbitrary sets of at most $`t`$ fillers can be avoided too.
  Conditional on a fixed forbidden set, the selected edge is fixed
  before the random test points are drawn.
* For small $`d`$ the stated asymptotic choices need not work. The
  theorem uses only sufficiently large parameters along the stated
  limit.

Run the [finite diagnostics](check_partitions.py) in this directory.

~~~sh
python3 -I -B check_partitions.py
~~~

The program checks 14 conditional survival identities (including
repeated labels and short edges) and 816 exact moment inequalities.
On the affine plane of order three it also compares two enumerations
for all 1,586 deletion sets of size at most five. The worst numbers
of missed points, in increasing order of deletion size, were
$`0,0,0,2,2,2`$. These checks concern the formulas and the interpretation
of a small example. The asymptotic existence proof is written and
does not rely on computation. No independent mathematical review,
external refereeing or Lean verification.
