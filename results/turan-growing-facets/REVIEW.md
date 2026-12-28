# Source comparison and verification

**11 December 2026.** This is a self-audit of the written argument in
[the proof](PROOF.md), with exact tests on small instances. There was
no independent mathematical review or external refereeing. The density
theorem now has a [Lean proof](FORMALIZATION.md). The [research record](https://github.com/1337isnot1337/solved-conjectures/issues/1365)
tracks the result. The proof was developed by OpenAI Codex in Cinna
Davis's research project.

## What is new

The target is the asymptotic density of the unique $`r`$-graph on
$`r+1`$ vertices with $`k`$ edges, for every $`k=k(r)\to\infty`$.
Equivalently this is the daisy with petal size $`k-1`$ on $`k`$
points and a stem of size $`r-k+1`$. The new conclusion is a relative
error tending to zero even for $`k=O(\log r)`$ growing arbitrarily
slowly. We record it as a partial result on the general density
problem. It does not answer the separate fixed-triangle question or
Open Problem 6.1 on pentagons.

- [Sidorenko](https://arxiv.org/abs/2205.02006) gave the circular
  construction. [Yang and Zhu](https://arxiv.org/abs/2608.18924v2)
  analyzed growing $`k`$. [Pikhurko, Yang and Zhu, v2, 22 October
  2026](https://arxiv.org/abs/2610.11757v2) supersede that work.
  Their Theorem 1.2 handles the dense range used here. Their
  Corollaries 1.3–1.4 give the equivalent for
  $`k/\log r\to\infty`$ and a factor of two for general growing $`k`$.
- The random kernel, the bound using its zero coordinates, the
  exclusion of collapsed lines and unions of independent copies build
  on [§§3–4 of that paper](https://arxiv.org/pdf/2610.11757v2#page=6).
  [Pickhardt](https://paratelligent.com/research/papers/turn-density-of-h-r-t-is-t1r-nQHYqk7S)
  independently obtained the order for fixed edge counts using
  isotropic lines. The plane arc is
  [Denniston's 1969 construction](https://doi.org/10.1016/S0021-9800(69)80095-5).
- A direct substitution of the plane for three-space runs into a
  size conflict. The union bound per facet would require $`o(q^2)`$
  possible extra labels, while distinct random labels with negligible
  loss would require more than order $`r^2`$. Our use of successive
  slots for each color allows **both** a small extension set and
  many repeated labels. The price is an additive term in the number
  of successful deletions. The powers in the proof make that term
  negligible. We need no improvement to the size of a cap in
  projective three-space.
- [Pejić, v2, 8 December, pp. 3–4](https://arxiv.org/pdf/2611.25244v2#page=3)
  discusses the same daisy when the two petal parameters differ by
  one. His large-petal-set estimate fixes the smaller parameter.
  [Feng](https://arxiv.org/abs/2611.38695) considers the different
  four-point daisy. The other citing record in OpenAlex is a
  [flag-algebra bound for the complete 4-graph on five vertices](https://doi.org/10.5281/zenodo.24832679).
  None supplies the uniform estimate here.

## Arithmetic scope and priority

[The 1973 source, printed p. 124, display (4.5)](https://users.renyi.hu/~p_erdos/1973-21.pdf#page=8)
asks whether the bound can be improved. The
[problem statement](https://www.erdosproblems.com/538) and
[claim thread](https://www.erdosproblems.com/forum/thread/538/proof-claims)
must be read alongside later work.

Colin Snyder's July 2026 claim and
[William J. Blair's formalization](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-538/Research/FinalMatchingOrder.lean)
address the matching order. The [problem-a-day report](https://www.erdosproblemaday.com/report/538)
treats uniform order bounds. [Adam Henriksson, v1.1, 8 December](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/47a81628bd5b3e09309c3fa13199d28c908edf21/erdos-538/Erdos-538-reciprocal-mass.pdf)
gives a relative equivalent for every cap through finite polynomials
and encodes occurrences of primes as distinct points. See also his
[submission](https://github.com/TheJustinSunPrize/awards/pull/5729)
and the [formalization submission](https://github.com/TheJustinSunPrize/awards/pull/5743).
We excluded both the order problem and the general relative equivalent
as discovery targets. Our corollary removes the condition
$`s/\log\lambda\to\infty`$ from Henriksson's elementary formula (4).
It uses only $`s\to\infty`$ and $`\lambda\to\infty`$.

[Wijaya’s 14 December paper](https://zenodo.org/records/25177732/files/Erdos538_paper.pdf#page=1) also uses a Poisson average of finite densities for the ordinary prime set. In [Henriksson’s revision of 16 December](https://zenodo.org/records/25267794/files/Erdos538-v2.pdf#page=2), Theorem 2, equation (3) gives the relative equivalent for restricted prime sets. The extra growth assumption belongs to the elementary evaluation (4). The [end of Section 8](https://zenodo.org/records/25267794/files/Erdos538-v2.pdf#page=12) cites [the 13 December commit](https://github.com/1337isnot1337/solved-conjectures/commit/8665717c8f4ea2c19a1f4ca0f8054e251ef8dad4) for the weaker assumption. This citation documents the distinction between the results. It supplies no independent verification of the argument.

## Bounded search

The initial screen and pre-publication recheck used the titles,
author names, identifiers 2610.11757, 2608.18924, 2205.02006, the
notation for simplex facets and daisies, augmentation and suspension,
maximal arcs, reciprocal mass and bounded prime multiplicity.

- We checked arXiv revisions and recent preprints, [Pikhurko's
  bibliography](https://pikhurko.github.io/Papers.html), author and
  subject searches, Crossref, OpenAlex and Semantic Scholar citations,
  and DataCite including Valency, Zenodo, figshare and ResearchGate.
  OpenAlex initially rate-limited the citing list. The successful
  recheck returned the two records discussed above.
- We screened the Omega tracker and its problem index, Principia
  MathDB Lean and TeX sources at `a1b337195`, Mathlib, Formal
  Conjectures, personal proof repositories, Lee Marshall's releases
  and results, the OpenAI manuscript index, Left to Solve, the Justin
  Sun Prize tracker, Hexagon, Palomar, the graph-theory-AI indexes,
  the open-problems catalogue, count-ex-machina and MathDiscoveries.
  These included index, tree and keyword checks. The
  [aiXiv problem record](https://aixiv.online/problems/turan-density-of-r-graph-with-r-1-vertices-and-k-edges)
  lists the PYZ bounds. The Ulam 538 PDF returned 404. Some repeat
  repository searches were rate-limited. Web-indexed social results
  and the Wikipedia solved-problems list provide only limited coverage.
- The repository screen covered both permanent branches and open
  and closed issues and pull requests. The same-source
  [pentagon project](https://github.com/1337isnot1337/solved-conjectures/issues/1356)
  requires a five-cycle in a graph link. Here it is the number of
  facets in one parent that is constrained.

No earlier proof of this growing-parameter statement surfaced in
these checks. This is a bounded search and does not certify priority.

## Checks on the argument

1. **Repeated deletions.** Two deletions of the same color induce
   exactly the same remaining slot set, even when the deleted vertices
   occupy different positions in an ordering. There is no fixed
   assignment of slots to vertices. In a parent the extra deletions
   over the number of successful colors are at most the total count
   minus the number of occupied colors. The extra one in $`th+d+1`$
   covers adding a vertex of an existing color.
2. **Dimension and probability.** A selected facet spans the matrix
   codomain. Each next slot therefore supplies a kernel vector with
   that coordinate one and all other new coordinates zero. This
   proves both the parent rank statement and the conditional
   independence used for the projection factor. Conditioning on
   full rank makes the kernel generator uniform up to scaling.
   Conditioning that generator to be nonzero improves the zero-count
   test.
3. **Uniformity.** The field size can be twice the desired real
   parameter. The same actual field size enters both the density and
   the capacity, so no factor of two survives. Rounding the number of
   copies loses less than one capacity. Pairwise overlap only uses
   independence between copies. No approximation depends on the
   number of vertices.
4. **Arithmetic.** Distinct removed primes give distinct slots even
   if higher prime powers occur. An allowed prime greater than the
   ground-set cutoff forces uniqueness by divisibility. The
   same-prime terms in the harmonic second moment are counted by
   maximum exponent. Only an upper tail on the slot count is needed,
   so the exceptional mass incurs a relative loss even in the sparse
   range.

### Reproduction

Run `python3 -I -B verify.py` in this directory. The
[standard-library script](verify.py) tested 6,630 arc-line incidences
in fields of orders 2 through 32, enumerated the 65,536 matrix and
projection choices for two colors over the binary field, and obtained
4,608 and 13,824 successes for the two zero-count bounds. It checked
177,280 abstract parent patterns, including patterns that need not
be realizable. The maximum deletion counts were 2, 4, 5 and 4.
It also evaluated rational lower bounds at five scales. At the last
scale, $`v=65536`$, the ratio to $`k/r`$ was at least 0.999914.
These are finite consistency checks. The asymptotic conclusion uses
the written estimates.
