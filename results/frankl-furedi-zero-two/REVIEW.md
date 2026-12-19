# Source comparison and proof audit

This is an author audit dated 11 December 2026. It records the scope,
the checks and the limits of the literature search. There was no
independent review or external refereeing. The finite bound has a partial
[Lean formalization](FORMALIZATION.md).

## Which problem is this?

* [Frankl and Füredi, *An exact result for 3-graphs*, Discrete Mathematics 50 (1984), Problem 1, p. 328](https://users.renyi.hu/~furedi/PUBS3/furedi_028_frankl_exact-3-graphs.pdf#page=6)
  ask for the finite maximum. They give the sphere construction on
  the same page and solve the three-uniform case earlier in the paper.
  [Belkouche et al.](https://arxiv.org/abs/1802.07621)
  address uniformity four under a tournament hypothesis.
* [Jain, Luo and Mubayi, v1, 18 June 2026](https://arxiv.org/abs/2606.20367v1)
  obtain density at least $`1/(32r^3)`$ for $`n\ge4r^2`$ in
  Theorem 2. Their Theorem 4 gives a bound of order at least
  $`r^{-1-4/k}(\log r)^{1/k}`$ for fixed $`k\ge2`$ and the even
  counts through $`2k`$. Section 4 asks which allowed lists admit
  density at least of order $`r^{-2}`$. Our theorem reaches that
  scale for every list containing both zero and two. It does not
  classify other lists.
* The new proof borrows the two power sums of their Proposition 10.
  That proposition packs centers so that no parent can contain two.
  Their upper bound for such packings does not apply here. We take
  power sums on the occupied labels, record repeats separately and
  impose a parity test on the choices within repeated classes.
* In the problem forbidding three edges, one edge in a parent is
  allowed. The order $`1/r`$ for that problem, as in
  [Pikhurko, Yang and Zhu, v2](https://arxiv.org/abs/2610.11757v2),
  does not supply the zero-or-two construction. The [growing-facet
  theorem](https://github.com/1337isnot1337/solved-conjectures/issues/1365)
  also permits singleton parents. Neither result is an upper bound of
  order $`r^{-2}`$ for the current question.

For completeness, the upper bound cited here follows by writing
$`d(A)`$ for the number of edges through an $`(r-1)`$-set $`A`$.
If there are $`M`$ edges, then
$`\sum_A d(A)=rM`$ and
$`\sum_A d(A)(d(A)-1)\le(n-r)M`$. Indeed, given an edge and one
extra vertex there is at most one other edge in the parent.
Cauchy–Schwarz gives $`r^2 M^2\le \binom n{r-1}n M`$, hence density
at most $`n/(r(n-r+1))`$ when $`M>0`$. Take $`n\to\infty`$ first.
The extremal density is nonincreasing in $`n`$ by averaging induced
subgraphs, so its limit exists.

## Checks of the argument

1. All bits are fixed globally before any parents are counted. In a
   swapped singleton pair the occupied sets differ, but the doubled
   classes and their actual vertices agree. Indexing the bits by the
   whole occupied set instead would break the proof.
2. The first moment determines the witness once the occupied set is
   fixed. The second then determines the label losing a duplicate.
   The witness can equal this label. Both deletions still have the
   same bit test because the surviving singleton contributes no
   vertex to a choice.
3. In the general construction the parity of the total excess
   separates singleton and nonsingleton deletions. The field
   equations determine a nonsingleton label even when its count
   exceeds the characteristic. Each term across its candidate
   deletions occurs exactly twice. If more than one class is above
   the cap, no deletion can succeed.
4. The random choices establish an expectation on a fixed set.
   Distinct singleton witnesses prescribe disjoint field events.
   Conditional on the labels each parity test uses distinct bits, at
   least one even when there are no repeats. The argument needs no
   independence among different facets.
5. In the asymptotic calculation all tuples in a falling factorial
   moment have distinct members. An overlapping component thus uses
   strictly more than the size of one member. This gives a negative
   exponent for every overlap pattern. Only fixed moments are used
   before taking the inclusion-exclusion truncation to infinity. The
   cap parameter in the extension is fixed.

## Finite verification

[The checker](verify.py) enumerates label multisets, with different
vertices even when labels agree. For each choice of the parity and
two field targets it forms the incidence vector of each bit on the
possible facets. It enumerates the full binary span of those vectors,
so it checks all attainable outputs without sampling bit tables.
Presets for which no facet is eligible give the all-zero vector and
are omitted. The edge predicate is computed separately on each facet.

| Prime | Cap | Uniformities | Parents | Active presets | Outputs | Largest count |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| 5 | 2 | 2–8 | 1,981 | 1,715 | 4,470 | 2 |
| 5 | 4 | 2–7 | 1,266 | 4,015 | 14,630 | 4 |
| 3 | 6 | 2–8 | 210 | 279 | 2,430 | 6 |

For the zero-or-two case it also compares two exact counts of the
singleton expectation for primes 3, 5 and 7 and uniformities 2–7.
One weights label multisets by their multinomial coefficients. The
other specifies a singleton and distributes the remaining vertices
in classes of size at most two. The proof uses neither enumeration.

## Priority search

The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1421)
links the earlier chain-graph bound and the subsequent parity argument.
The latter supersedes the former. Only the stronger proof is proposed
for the catalogue.

The search used the authors, the 1984 title and DOI, Problem 1,
arXiv 2606.20367, the zero-or-two and even-count formulations,
upper shadows, switching and the at-most-two problem. It covered the
two repository branches, open and closed issues and PRs, arXiv,
the [Füredi](https://users.renyi.hu/~furedi/) and
[Mubayi](https://homepages.math.uic.edu/~mubayi/papers.html)
publication lists, citation records, DataCite including Valency,
Hexagon and Palomar. Semantic Scholar returned 129 citing records for
the 1984 paper and none for the June 2026 paper. OpenAlex also
reported zero citations for the latter. Relevant matches included
[the switching paper](https://arxiv.org/abs/2204.10775) and the
[near-optimal Turán bounds](https://arxiv.org/abs/2608.18924).
The former treats small uniformities and the latter allows odd counts.

Further checks included the Omega Institute tracker, Principia
Math's Lean and TeX sources at `a1b337195`, Lee Marshall's results
and releases, Formal Conjectures, Mathlib, personal repositories,
Left to Solve, the Justin Sun Prize submissions, the OpenAI index,
MathDiscoveries, the graph-theory-AI collections, open-problems-catalog,
count-ex-machina, Erdős problem resources, aixiv and web searches
including Wikipedia. Some were title, tree or keyword checks.
The recursive Omega tree was incomplete. OpenAlex search and some
GitHub calls were rate-limited, and direct access to some sites
including Wikipedia was blocked. The search found no earlier derivation
of these bounds. It cannot establish absolute priority.
