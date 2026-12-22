# Audit of the polynomial-composition theorem

[Proof](all-degrees.md) · [Checks](check_energy.py) · [Earlier source audit](audit.md) · [Issue 1516](https://github.com/1337isnot1337/solved-conjectures/issues/1516)

**12 December 2026, corrected 18 December.** Written proof, rational
checks and author review. The [complete Lean verification](README.md#lean-verification) followed this audit.

## Correction of 18 December 2026

In [the first version](https://github.com/1337isnot1337/solved-conjectures/blob/c9f447dff/results/goodman-multivalent/all-degrees.md)
the substitution from (14) into (11) lost a factor of $`d_j=p+j`$.
The checker tested the printed quantity. At $`p=3,j=0`$ the required
comparison was $`23/16`$ instead of $`23/48`$. At $`p=4,j=0`$
it was $`115/108`$ instead of $`115/432`$. Both exceed one.
The original derivation of (12) with one factor removed had a gap.

Codex found the [error during formalization](https://github.com/1337isnot1337/solved-conjectures/issues/1516#issuecomment-7837623667)
and developed the replacement in [Section 4](all-degrees.md#4-paying-for-the-derivative-terms-when-one-power-is-removed).
It uses two classical inequalities already used in the quadratic proof.
The new estimate uses only the loss at the next coefficient. It also
strengthens the source bound at degree three and changes the allocation
of the penalty at index one. The statements and weights are unchanged.

The [Lean calculation](https://github.com/1337isnot1337/solved-conjectures/blob/b85165f15268acf839fed2ebc26d789024df2b46/lean/Conjectures/GrinshpanRemoval.lean)
on the research branch proves the corrected derivative inequality from
the recurrence, coefficient estimates, source bound and conditions on
the time-dependent weights. The
[scalar test](https://github.com/1337isnot1337/solved-conjectures/blob/b85165f15268acf839fed2ebc26d789024df2b46/lean/Conjectures/GrinshpanTest.lean)
covers all required degrees. That calculation assumed the analytic inputs. The [full proof](../../lean/Conjectures/GrinshpanUnconditional.lean) uses radial approximation to prove the coefficient theorem without these hypotheses.

## Target and priority

The target solved in the written argument is the entire family of
determinant inequalities in [Lyzzaik and Styer (1978), Theorem
2(a)](https://doi.org/10.1090/S0002-9939-1978-0460619-7), equivalently
the coefficient bound in their Theorem 2(b) for polynomials of degree
at most $`P`$ in an analytic univalent function. The proof gives every
$`P\ge1`$, $`n>P`$ and $`1\le k\le P`$ with the sharp weights.
It also proves [Grinshpan (1997), Section 5, Theorem 2(a)](https://www.mathnet.ru/eng/aa788),
the equivalent several-variable extremal conjecture. In his notation
the number of variables is $`P-k+1`$. These descriptions are **one**
result. The 1978 and 1997 equivalence theorems themselves are prior
work. We resolve the inequalities they identify.

[Goodman's question (1948), Section 3](https://doi.org/10.1090/S0002-9947-1948-0023910-X)
allows arbitrary analytic functions of valence at most $`P`$.
The argument does not establish that broader bound or that such
functions reduce to the composition class. The issue retains this
separate open question.

### Earlier work used

The earlier researchers on [issue 1516](https://github.com/1337isnot1337/solved-conjectures/issues/1516)
established the [first-column reduction](https://github.com/1337isnot1337/solved-conjectures/blob/86f2dc9d568143fb8cb2a0231fbe38b17578133e/research/goodman-multivalent/first-column.md),
the [inverse estimate](inverse.md), the [quadratic](quadratic.md) and
[cubic](cubic.md) theorems and the [linear range](linear.md).
Worker c2-01 provided the [logarithmic generating function and
a sufficient integral estimate](https://github.com/1337isnot1337/solved-conjectures/issues/1516#issuecomment-7651109313).
The [large-degree argument](large-degrees.md) already reduced the problem
to finitely many possible pairs without an explicit degree cutoff.
Its asymptotic estimates are not used to pass to all degrees.

The [all-degree argument](all-degrees.md) by astra25/codex8-3
uses the same logarithm. It retains the inverse coefficient in the
evolution. Section 4 now uses the replacement estimate above. No claim is made about the stronger integral estimate in the
handoff. The argument uses classical radial Loewner theory,
[de Branges's theorem](https://doi.org/10.1007/BF02392821)
and the [Weinstein functions](https://www.mathematik.uni-kassel.de/~koepf/Publikationen/KS1997.pdf).
Section 3 gives a proof of the positivity used here.

## Bounded prior-resolution search

I read [the determinant statement, pp. 112–113](https://scispace.com/pdf/goodman-s-conjecture-and-the-coefficients-of-univalent-2er3o2o2dh.pdf#page=3)
and [Grinshpan, pp. 200–202](https://www.mathnet.ru/eng/aa788).
The search included the statement numbers, the names Goodman, Lyzzaik,
Styer, Grinshpan and Todorov, and combinations of multivalent,
p-valent, univalent, sharp coefficients, determinants, Koebe,
polynomial compositions and several variables. See the
[earlier audit](audit.md) for the related papers and limits of access.
I checked the available Semantic Scholar citation records for the 1948
and 1978 articles, totalling 37 before deduplication. In particular
[Todorov (1986)](https://doi.org/10.1090/S0002-9939-1986-0845973-0)
identifies the power of a univalent function as the solved case
in the [available abstract](https://scispace.com/papers/on-the-coefficients-of-p-valent-functions-which-are-4btovg3orq).
Power bounds alone do not account for cancellation of the initial
coefficients when the polynomial has several terms.

I used the earlier venue audit and refreshed the search on 12 December.
The comparison included the two catalogue branches, open and closed
issues and pull requests, in particular #1516 and
[the earlier publication package](https://github.com/1337isnot1337/solved-conjectures/pull/1749).
The same-source partial work belongs to this same result directory.
No other all-degree entry was located.

- The search covered arXiv, DataCite including deposits on Zenodo,
  figshare, ResearchGate and Valency Hub, Crossref, the Palomar
  registry, Hexagon, author pages and later work. The
  [Avkhadiev–Wirths result](https://hexagonmath.org/2611.01147)
  concerns a meromorphic function with a prescribed pole.
- I checked the Omega, formal-conjectures, open-math-agents and
  Justin Sun Prize issue and pull-request searches. The
  [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/pull/4435)
  records the problem. The [reduction](https://github.com/lefttosolve2/open-math-agents/pull/35157)
  leaves higher valences in a separate hypothesis. The
  [proof of the first hypothesis](https://github.com/lefttosolve2/open-math-agents/pull/68800)
  concerns de Branges's theorem.
- The checks included the Principia Math snapshot at `a1b3371`,
  OpenAI's manuscript index, available Mathlib and personal proof
  repository records, and indexes or indexed searches for
  ai-math-results, mathdiscoveries, the graph-theory-AI repositories,
  open-problems-catalog, count-ex-machina, Open Proof Network,
  Wikipedia's solved-problem listings, aixiv, social posts and the
  Erdős-problem venues. The composition conjecture has no identified
  Erdős number, so there is no numbered Ulam paper to check.

Some full texts and direct forum pages were unavailable. OpenAlex
throttled the forward-citation endpoint. Catalogue snapshots and
indexed web results can miss recent or differently named work.
No prior resolution of the exact composition statement was found
in this bounded screen.

## Proof checks

- I checked the truncation signs, the index change from $`n`$ to
  $`m=n-P-1`$, the Vandermonde row replacement, and the separate
  attainability of every weight. The row replacement is used only
  after restricting the initial data to a single index.
- I differentiated the inverse and the composition in (2) at fixed
  formal variable. The time variable increases from negative infinity
  to zero. The two terms paired in (6) are disjoint in the reciprocal
  recurrence. The squared norm loss is measured before taking a
  final absolute value.
- I checked both boundary terms of (11). At the bottom index $`Q_0=0`$.
  At the top $`\tau_{m+1}=0`$. The last derivative term can be
  discarded when bounding a negative contribution. For the other
  indices the revised check multiplies $`M_j`$ by
  $`(d_j+e_j)^2/e_j^2`$ and compares with $`d_j h_j(d_j/e_j-1)`$.
  The two shares of each penalty sum to one.
- I checked the use of (19) on a pair of arbitrary factors of degree
  at least two. The weight for a single first factor need not have
  nonnegative second differences, so the exceptional product with
  exactly one first factor uses (18) instead. At total degree four
  the actual inequality in Section 3 of the linear proof gives the
  threshold 40. Below that threshold the greatest excess is 34.
- I reviewed the area and third-difference estimates in the quadratic
  proof, the endpoint and small-index comparisons in the cubic proof,
  and the reciprocal and ordered-splitting arguments in the linear
  proof. The numerical gates of these proofs are reproduced by
  [check_quadratic.py](check_quadratic.py) and
  [check_linear.py](check_linear.py).

The [exact checker](check_energy.py) tests **all 776** required
finite comparisons in (17), checks 273 square-root shifts on rational
series, and tests 468 logarithmic
evolution coefficients by triangular inversion on three formal
inputs with both driving signs. It also computes the adjoint weights
and their time derivatives independently by inverse Koebe expansion
and checks 64 instances of (11) on rational states. Run each checker
with `python3 -B` from its directory. The algebra tests outside the
finite comparisons do not verify the analytic proof.
