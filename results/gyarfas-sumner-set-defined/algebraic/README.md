# Polynomial Gyárfás–Sumner for lines and orthogonal spheres

**Lean status:** none

[Proof](PROOF.md) · [Finite checks](check.py) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/320#issuecomment-7651217869)

For fixed dimension and a fixed finite forest, forbidding the induced
forest bounds chromatic number polynomially in clique number for

* intersection graphs of affine lines, and
* orthogonality graphs of spheres.

These are applications of the [edge-stable theorem](https://github.com/1337isnot1337/solved-conjectures/blob/6ddfcbc0c7c52cbbe60182e9388d9bc445906313/research/gyarfas-sumner/edge-stable/PROOF.md).
The proof supplies a uniform rank bound even for Boolean combinations
of a fixed number of bounded-size zero pairings. Its arguments about
rank and linear algebra are included to make the deductions explicit.

## Source and scope

James Davies and Yelena Yuditsky, [*Polynomial Gyárfás–Sumner
conjecture for graphs of bounded boxicity*](https://doi.org/10.5802/igt.17),
*Innovations in Graph Theory* 3 (2026), 37–48,
[p. 45, Problems 4.1 and 4.2](https://igt.centre-mersenne.org/item/10.5802/igt.17.pdf#page=9)
([arXiv v1, Problems 8 and 9](https://arxiv.org/pdf/2407.16882v1#page=7)).
The first problem asks two questions. The corollary answers the one
about lines. The [general qualitative theorem](https://github.com/RaphaelSteiner21/gyarfas-sumner/blob/403d60e417e1c7c0c7c25b18bb2e7962ab4c2104/Solution.lean#L9-L14) also covers segments and the
questions about Hasse diagrams and disjointness graphs of plane strings in Problem 4.3.
The second problem, about orthogonal spheres, is answered in full.

The authors give box intersection graphs as a positive case. They
explain the significance of the additional classes by citing examples
with arbitrarily large girth and chromatic number in three dimensions
for lines and in two dimensions for orthogonal circles. In particular,
the geometric hypotheses alone give no χ-bound. The induced forest
exclusion is material.

## Checks and attribution

The applications were recorded in the Cinna Davis repository on
12 December 2026. The audit checked the change of numbering, affine
versus projective intersection, parallel and coincident lines, the
existence of a common point for spheres satisfying the pairing,
and the removal of loops. The path encoding uses error locations for
each individual test. A wrong Boolean answer need not identify which
individual test was wrong. Recording those locations directly avoids
any assumption of such feedback.

Run `python3 check.py` with assertions enabled in this directory.
The standard-library [checker](check.py) passed the following tests.

* For 61,425 pairs of distinct point-direction descriptions in three
  dimensions, the rank criterion agreed with intersection on an exact
  rational grid. There were 13,410 crossings, 207 coincident pairs,
  4,356 disjoint parallel pairs and 43,452 skew pairs. With these
  data the nonsingular two-row determinants have absolute value at
  most two and the Cramer numerators at most four, so half-integers
  between minus four and four suffice.
* The sphere pairing agreed with the squared-distance condition on
  69,825 inputs in ambient dimensions two through four. The checker
  verified the common-point distance and normal identities for all
  1,736 positive cases by clearing denominators.
* All sixteen Boolean combinations of two binary-field zero tests
  with two coordinates per factor were checked by recursive splitting.
  The resulting dimensions were zero, two, three, four with respective
  frequencies two, four, six, four. These are test systems, so no
  graph diagonal correction is made in this diagnostic.

These are finite diagnostics. The geometric conclusions use the
written proof. There is no independent mathematical review or Lean
verification. The [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
applies.

## Bounded prior-answer screen

I extended the [edge-stable search and venue list](https://github.com/1337isnot1337/solved-conjectures/blob/6ddfcbc0c7c52cbbe60182e9388d9bc445906313/research/gyarfas-sumner/edge-stable/AUDIT.md)
using both statement numberings, authors, DOI and preprint identifier,
line and segment intersection graphs, orthogonality of spheres and
circles, algebraic and semialgebraic graphs, induced forests and
polynomial bounds. Both permanent branches and the GitHub issues and
PRs yielded this campaign. The rank theorem itself is already in the
same package. These consequences receive no separate catalogue rows.

The check included arXiv, DataCite, Crossref, available citation
indices, Hexagon, Palomar, GitHub problem and proof collections,
theorem libraries and indexed searches. The earlier screen includes
additional general-conjecture venues. [Tomon, Section 1.4 and Theorem
1.7](https://arxiv.org/abs/2610.03517) provides examples with high
chromatic number and large girth. [Nguyen and Oum](https://arxiv.org/abs/2605.08848)
obtain bounds assuming exclusion of a second graph. Neither settles
these questions. Semantic Scholar gave the latter paper as a citation
of the preprint and did not resolve the journal DOI. Crossref returned
a zero count for the journal record and OpenCitations an empty list.
OpenAlex reported two citations but rate-limited the citing-work query.
I found no earlier resolution in the accessible sources. This search
may have missed relevant work.
