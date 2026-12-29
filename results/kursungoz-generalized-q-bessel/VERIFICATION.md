# Verification and scope

[Proof](PROOF.md) · [Moments](MOMENTS.md) · [Intervals](INTERVALS.md) ·
[Small excess](SMALL.md) · [Tracking issue #166](https://github.com/1337isnot1337/solved-conjectures/issues/166)

## Claim and evidence

**Later comparison.** [Scott Schubr, edition 12, 12 December](https://research.luminaryoddities.org/LO-2026-0395/v/12) reports all multiplicity vectors for cycle lengths at most six, including all involution classes in type A. He credits the method of Davis and contributors and gives separate certificates. The length cutoff matters for the unbounded conjecture.

The claim is an affirmative answer to Kurşungöz's entire conjecture.
The proof concerns the coefficients of one polynomial at a time, for
every permitted vector. The analytic estimates and computations are
both essential. This is a **proposed computer-assisted proof**, developed
and checked by Codex in this repository. It has no independent mathematical
review and no Lean verification. Running the scripts tests the indicated
claims in the proof. It does not check the mathematical reductions to
those claims.

The main induction parameter is the total weight $`N`$. The split into
proof methods uses the excess $`p=N-\sum_i n_i`$. The number of fixed
points is $`s=n_1`$. The [coverage table](PROOF.md) describes all
thresholds. In particular, the two Fourier certificates overlap at
small excess **for the auxiliary error estimate**. The uniform one
must also handle the smaller descendants of large profiles. Neither
uses a conjectural cutoff on $`N`$.

## Reproduction

From the directory containing this file, in a Python 3.12 environment
with [python-flint](https://pypi.org/project/python-flint/0.9.0/) and a
C++20 compiler, run the following. Keep assertions enabled.

```bash
python3 -m pip install python-flint==0.9.0
python3 check_algebra.py
python3 check_small.py
out=$(mktemp -d)
g++ -std=c++20 -O3 -ffp-contract=off -fno-fast-math -Wall -Wextra -pedantic fourier.cpp -o "$out/kursungoz-fourier"
"$out/kursungoz-fourier"
```

Substituting `clang++-17` for `g++` with the same options gives a
second build. The
interval calculation assumes the floating-point model in
[Section 4 of the interval proof](INTERVALS.md). Use a target with
IEEE 754 binary64 operations and square roots rounded to nearest, ties
to even, with gradual underflow and the stated compiler restrictions.
The tested system was x86-64 Linux with Python 3.12.3, python-flint
0.9.0, GCC 13.3 and Clang 17.0.6. No network access, precomputed data
or optimization solver is needed by the verifiers.

The essential programs and results are as follows.

- [check_algebra.py](check_algebra.py) verifies cleared polynomial
  identities and signs for the moment bounds, the uniform branch slope
  estimate and rational comparisons for the numerical margins. It
  prints a single success line after the five groups of checks.
- [check_small.py](check_small.py) uses exact rational or integer
  arithmetic throughout the sign tests. It checked 191 nonsingleton
  shapes for **all** $`s\ge96`$, then 67,816 finite profiles with
  29,031,184 coefficients, including 764 comparisons between (S2)
  and the direct recurrence.
- [fourier.cpp](fourier.cpp) checks inequalities on closed intervals.
  A failed test causes subdivision or a nonzero exit. Successful U
  leaves include regions excluded by necessary conditions. Both
  compilers gave the same output.

```text
U passed all 16 cases, 182931 leaves, maximum depth 40, 2176036 evaluations
F checked 35470 shapes, 603144 range calls, maximum depth 8, 584444 sign and 1535232 local tests
Both certificates passed.
```

For an [optional cross-check](check_moments.py), run
`python3 check_moments.py` with just the standard library. It recovered the first three moments from exact arrays for all
1,596 nonempty profiles of weight at most 18, enumerating the trees in
the four-index formula directly. It checked the branch formulas and
bounds on 4,564 distinct first-length choices with positive excess.

### Points checked in the author audit

1. The reversal counts a branch once per **length**. The distribution
   on labelled cycles used for moment and characteristic function
   estimates counts one branch per **occurrence**, with probability
   $`a/N`$. In the high-frequency integral the expectation of a product
   of lengths is instead under uniform labelled orders, before the
   change of measure. Confusing these conventions changes the bound.
2. The conditional mean shift changes the two first-difference
   midpoints. Both signs are needed for each branch, using one common
   width. The second-difference comparison is for the sum. A proof
   of central concavity alone would leave both tails uncontrolled.
3. In (7) the auxiliary variance increases by the full variance of a
   deleted block. This makes the child inequality admissible even
   when the child's excess falls below the sign range. In (10) the
   box remainder uses precision $`Q-D`$. The cubic phase term uses
   $`Q`$ and consecutive real and imaginary powers. The bound for
   $`1/(Q-D)`$ uses monotonicity, including for negative $`D`$.
4. In U the estimates $`M`$ and $`s\beta\ell`$ of (M6) are **both
   upper bounds**. The enclosure for $`\mathop{\mathrm{Var}}x/\beta`$
   starts at zero, with the smaller available upper bound. This
   corrects a preliminary test that intersected the ranges of two
   upper bounds and could wrongly exclude cells. The corrected
   runs above supersede the preliminary count of 68,641 leaves.
5. In F the payment can be bounded below at the two endpoints of
   the auxiliary parameter by concavity. The cost must be bounded
   throughout the interval. Normalizing by $`n/N`$ permits arbitrarily
   many singletons. Integer thresholds on $`N`$ in the table are covered
   with overlap at the cut points. For small excess we checked the
   polynomial parts as well as all root orders. At an integer break
   of $`k/s`$ the new terms in (S4) must be included.

## Sources and attribution

[Sarvesh Kapre, 15 December 2026](https://github.com/sarveshkapre/discoveries/blob/768865e0ca1cf5c34e5e90e7a36a10cc64680325/solves/kursungoz-profiles/paper.pdf) reports coefficient log-concavity for every two-part profile and for one part of size three or four with any number of singletons, with strict inequalities in the size-four case. These stronger inequalities apply to particular families. The 12 December argument here addresses unimodality for all profiles. The paper cites this project in reference [2]. The [companion archive](https://zenodo.org/records/25268778) supplies code. See the scope discussion on page 7 for the hypotheses of the Lean checks.

- Kağan Kurşungöz, *An Alternative Generating Function for k-Regular
  Partitions*, [arXiv:2502.17117v1, Theorem 3 and Conjecture 4,
  pp. 8–9](https://arxiv.org/pdf/2502.17117v1#page=8).
  I also checked the [journal version, Palestine Journal of Mathematics
  15, Special Issue III (2026), Theorem 1.3 on p. 23 and conjecture
  on p. 24](https://pjm.ppu.edu/sites/default/files/papers/PJM_15%28Special%20Issue%20III%29_2026_17_to_24.pdf#page=7).
  The journal uses $`(k+1)`$-regular for the partition convention that
  bounds multiplicities by $`k`$. The same recurrence and the same
  vectors occur in the two conjecture statements.
- The [first repository reduction](https://github.com/1337isnot1337/solved-conjectures/blob/9ac3038ffc92bdd330197c39b0eddcbdff610623/research/2026-11-21-combinatorics-kursungoz/notes.md)
  and [subsequent structure note](https://github.com/1337isnot1337/solved-conjectures/blob/4b72d43475ab0b817fd1012efcb2a94a83cb11be/research/kursungoz-generalized-q-bessel/STRUCTURE.md)
  give the reversal, cycle statistic and profile formula, building on
  [Gessel's exponential formula](https://doi.org/10.1016/0012-365X(82)90189-3).
  We reuse the reduction. Unimodality of a sum over cycle types by
  itself gives no answer for each type.
- The [notes on tournamented major index](https://github.com/Caleshu/math-conjectures/blob/b456eb4c6b7936312a09bbf984d5b333b891315d/ResearchNotes/BressoudGoulden/CentralUnimodality.md)
  suggested studying exponential clocks and central Fourier estimates.
  The [earlier uniform eventual theorem in this project](https://github.com/1337isnot1337/solved-conjectures/blob/45f5e6b75edbf899432bf2c359b6e8fa20fe0ee1/research/kursungoz-generalized-q-bessel/COEFFICIENTS.md)
  left an unspecified finite range. The present proof supplies its
  own estimates with explicit constants and requires no asymptotic
  result from that note.
- [Scott Schubr, edition 1](https://doi.org/10.5281/zenodo.24761638)
  and [edition 2, Theorems 1.1–1.5, Corollary 1.3 and (1.4)](https://doi.org/10.5281/zenodo.25030971),
  with DataCite creation dates 2 and 10 December 2026 respectively,
  concern the two-length specialization. I found this work in the
  forward-citation check after developing the estimates and checked
  the second edition. It proves unimodality for fixed transposition
  count and sufficiently many fixed points, and for at most five
  transpositions with any number of fixed points. It also gives
  log-concavity results beyond the scope of the present theorem and
  expressly leaves general unimodality open.
- Schubr explains the connection to [Hart and Rowley, *Lengths of
  involutions in finite Coxeter groups*, Theorem 1.1 and Conjecture
  6.2(i)](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=18).
  I checked the [preprint](https://arxiv.org/abs/1403.7506v1) and
  [published paper](https://doi.org/10.1016/j.jpaa.2022.107190).
  The type A statement follows as in the proof. Type B and part (ii)
  do not follow from this specialization.

## Bounded prior-resolution search, 11–12 December 2026

I checked the source versions above, the [author's site](https://people.sabanciuniv.edu/~kursungoz/),
[seminar slides](https://pages.mtu.edu/~wjkeith/PartitionsSpecialtySeminar/Kagan-Kursungoz-Apr2025.pdf#page=21),
[MathDB](https://mathdb.com/p/367260/unimodality-conjecture-for-the-coefficients-b-n-k-ldots-n-1)
and the [Emergent Mind listing](https://www.emergentmind.com/open-problems/unimodality-generalized-k-regular-partition-polynomials).
For the arXiv source Semantic Scholar returned no forward citations.
OpenAlex returned Schubr, discussed above. The Hart–Rowley search
also returned [de Man on twisted involutions](https://arxiv.org/abs/2609.08000),
which concerns rationality and recurrences. I found no implication
for unimodality in that paper.

I searched by author with spelling variants, title and arXiv number,
including the formulations via restricted multiplicities, generalized
Bessel polynomials, flattened permutations, Gessel's statistic,
fixed cycle types, normalized inversion polynomials of involutions
and length profiles. Nearby work on big descents of flattened words,
classical Bessel numbers, analytic Bessel ratios and Hart–Rowley
prefixes and suffixes concerns other statistics or other questions.

The [repository venue list](https://github.com/1337isnot1337/solved-conjectures/blob/research/docs/prior-art-venues.md)
screen included the following.

- Recent arXiv papers, DataCite including Zenodo, figshare,
  ResearchGate and Valency, Hexagon, Palomar, personal repositories,
  indexed social posts and the authors' pages.
- Omega issues and PRs, trureturing.org and the
  [Omega problem records](https://github.com/the-omega-institute/trureturing/tree/7ce0b56dbe4a1d320481dca9a85031aece04c65d/Problems),
  the [Principia proof collection](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9),
  Lee Marshall's results, Justin Sun Prize submissions, Mathlib,
  formal-conjectures and open-math-agents.
- OpenAI's manuscript index, mathdiscoveries.org, graph-theory-AI,
  the open problems catalogue, count-ex-machina, aiXiv, Erdős Problem
  a Day and Wikipedia's solved list. This is a partition conjecture
  without a specific numbered Erdős or OEIS target.

I compared both permanent branches and the issue and PR records,
including the earlier work in #166. I found no previous solution to
the full statement in this search. Some checks used only catalogue
entries, release or path lists, or titles. Search services can omit
records and some queries were rate-limited. This is a bounded search
and a statement of the overlap I located, with no guarantee of
priority.
