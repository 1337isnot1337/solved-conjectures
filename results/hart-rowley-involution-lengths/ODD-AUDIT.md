# Checking the odd profiles

[Counterexample and classification](ODD.md) · [Executable check](check_odd.py) ·
[Search and claim](https://github.com/1337isnot1337/solved-conjectures/issues/1683)

## Source and scope

The target is **Conjecture 6.2(ii)** of S. B. Hart and P. J. Rowley,
[Lengths of involutions in finite Coxeter groups](https://doi.org/10.1016/j.jpaa.2022.107190),
Journal of Pure and Applied Algebra 227 (2023), 107190.
The [published statement on p. 18](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=18)
and the [2014 version on p. 20](https://arxiv.org/pdf/1403.7506v1#page=20)
both quantify over finite Coxeter groups without an irreducibility
hypothesis. The adjacent discussion of failures mentions irreducible
groups explicitly. Hart’s [2013 slides](https://mathshistory.st-andrews.ac.uk/Groups/2013/slides/hart.pdf#page=38)
also ask about the odd counts.

Three distinctions matter for checking the answer.

* Under the [profile definition on p. 15](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=15),
  one reads every other coefficient. Thus the dip at length 5
  between lengths 3 and 7 is in the specified subsequence. Including
  the identity in the full polynomial takes care of factors that are
  trivial in one coordinate.
* The [published Lemma 2.2](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=5)
  factors the full polynomial. The [preprint lemma](https://arxiv.org/pdf/1403.7506v1#page=5)
  also claims a Cartesian-product decomposition for arbitrary unions
  of involution classes. This extra statement fails already for the
  two odd elements of $`A_1\times A_1`$. Each projection hits both
  elements of its factor, but the union has size two. The proof uses
  only the full polynomial, then extracts the two ways an odd total
  can arise.
* The odd set can mix classes with different length profiles. Part (i)
  asks about individual classes in types A and B. The disproof of (ii)
  uses neither the argument for those classes nor a failure of any
  irreducible odd profile. It leaves the restriction to irreducible
  systems unsettled.

## Hand and machine checks

For $`J_6\times A_1^3`$, extracting odd coefficients by the two
parity choices gives

```math
 (1+q^3)(3+q)+2(1+q+q^2)(1+3q)
 =5+9q+8q^2+9q^3+q^4.
```

This calculation alone answers the question. A second example
uses the source tables for $`F_4`$ directly. Adding the odd counts
to the even counts in the corresponding positions gives a dip after
adjoining one $`A_1`$. We also checked the complete small-rank list.

Run from the directory containing this file using Python 3.12 with
assertions enabled. Only the standard library is required.

```sh
python3 check_odd.py
```

The checker enumerates group elements without the length recurrences
in the paper. In the geometric representation normalize each simple
root to squared norm 2. Use as coordinates the pairings with those
roots. The starting point has every pairing 1. Reflection in root
$`i`$ negates pairing $`i`$ and adds $`2\cos(\pi/m_{ij})`$ times the
old pairing $`i`$ to pairing $`j`$. Labels 2 and 3 give 0 and 1.
The only additional constants needed are $`\sqrt{2}`$, the golden
ratio, and $`\sqrt{3}`$ for labels 4, 5, 6 respectively. Each diagram
uses at most one of these, and the program uses integer pairs with
the exact quadratic relation.

The starting point is interior to a chamber, so its stabilizer is
trivial. Equivalently, for every diagram the traversal also checks
that the number of points equals the order of the group. Breadth-first
distance equals simple-generator length. Following predecessor
labels backwards and applying them in that order to the starting
point gives the image under the inverse group element. Equality with
the point being tested is therefore exactly the condition $`w^2=1`$.
For the geometric representation, chambers and standard parabolics
see J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Chapters
1, 2 and 5, and [Gobet, Sections 2.1.2–4](https://gobet.perso.math.cnrs.fr/hdr.pdf#page=29).

The Python 3.12.3 run on 12 December 2026 UTC passed the following
checks.

* All 96 elements of the smallest example and all eleven irreducible
  diagrams of ranks 3, 4 and 5. The assertions compare every array
  used in the proof, including the even arrays through rank four.
* The classification after adjoining a single vertex, the signs for
  disjoint first-difference arrays and all 32 overlapping index pairs.
* Direct multiplication for both rank-six cases and for the 820
  unordered pairs $`2\le m\le n\le41`$ with and without a final
  rank-one factor. For five vertices this also checks the expanded
  polynomial term by term. The proof for unbounded parameters uses
  the coefficient formula in [the argument](ODD.md).

The last two lines are

```text
Orbit checks passed
Product checks passed 820
```

During exploration a single-state type D recurrence omitted the
odd-sign auxiliary polynomial, and a scratch test for the last odd
count in $`F_4\times A_1`$ expected 5. The corrected two-state
recurrence agrees with the orbit counts. The last count is 1 since
only the longest element contributes. Neither preliminary value is
used here.

## Related work and limits of the search

The earlier questions of [Dukes](https://arxiv.org/abs/math/0412222)
include classical parity aggregates, recorded for instance at
[MathDB 378780](https://mathdb.com/p/378780/conjecture-on-log-concavity-and-unimodality-of-involution-st).
Hart–Rowley’s $`B_6`$ obstruction on p. 18 concerns the even subsequence.
[Schubr](https://doi.org/10.5281/zenodo.25030971) studies individual
type A classes. [De Man](https://arxiv.org/abs/2609.08000) concerns
rationality. [Hart and Rowley’s later question](https://arxiv.org/abs/2502.00777)
about prefixes has a different conclusion. The statistic counting
inversions of odd positional separation is also different from
taking the odd part of ordinary Coxeter length.

The [search log](https://github.com/1337isnot1337/solved-conjectures/issues/1683)
records a bounded search through 12 December 2026 using the identifiers,
author names, statement fragments, Coxeter types, counterexamples,
reducible groups, unimodality, odd profiles and related terms. It
covers the two source versions, citations, author material, public
repositories and the [listed venues](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md).
Several checks used indexed text, file paths or titles. OpenAlex
rate-limited the refresh and some endpoints timed out. I found no
earlier resolution of this exact question. An unindexed result remains
possible.

OpenAI Codex developed the disproof, refinements and checks for Cinna
Davis’s project. These are author checks. There has been no independent
mathematical review or Lean verification.
