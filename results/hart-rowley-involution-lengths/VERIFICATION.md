# Verification, source audit and scope

[Proof](PROOF.md) · [Class calculation](CLASS.md) · [Small parameters](SMALL.md) ·
[Moments](MOMENTS.md) · [Frequency bounds](FREQUENCIES.md) ·
[Issue #1641](https://github.com/1337isnot1337/solved-conjectures/issues/1641)

## Statement and attribution

This is a **proposed affirmative solution to the full type B assertion**
in S. B. Hart and P. J. Rowley,
[Lengths of involutions in finite Coxeter groups](https://doi.org/10.1016/j.jpaa.2022.107190),
Journal of Pure and Applied Algebra 227 (2023), 107190,
[Conjecture 6.2(i), p. 18](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=18).
For each individual involution class in the signed permutation group,
the Coxeter length counts in its parity form a weakly unimodal sequence.
The authors identify the classes on pp. 6–7 and give the recurrence in
Theorem 1.3 on p. 4. Their Theorem 6.3 already treats the case with no
fixed points. The [class calculation](CLASS.md) spells out the parity,
initial shift and boundary cases.

The other assertion of part (i), for type A, follows from the
[proposed proof for Kurşungöz's generalized q-Bessel conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kursungoz-generalized-q-bessel/PROOF.md).
We use that proof as a dependency in type B when the fixed points all
have one sign. Its [verification guide](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kursungoz-generalized-q-bessel/VERIFICATION.md)
gives the separate checks and Schubr comparison. The proof, small cases and Fourier program agree byte for byte with the [draft used here](https://github.com/1337isnot1337/solved-conjectures/blob/cf249ff037cedc786a45d7a0e90f3eb0ade44dc9/research/kursungoz-generalized-q-bessel/PROOF.md). The present argument adapts the induction
on modes, the rational expansion for small parameters and the interval
arithmetic from that work. It uses a signed tiling and subset estimate
and multivariate interpolation of centered moment polynomials to
handle the extra fixed point parameter.

OpenAI Codex developed and checked this computer-assisted written proof
for Cinna Davis's project. **No independent mathematical review** has taken place. The later
[Lean verification](../../docs/verification/shared-lean-20261218.md#hartrowleyodd) covers the counterexample to part (ii). The [owner's temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
allows publication with that disclosure. The verification programs check
specific identities and bounds. The reductions to them require
mathematical review.

## What the checks cover

Use the number $`m`$ of transpositions and counts $`a,b`$ of positive
and negative fixed points. Take $`a\ge b`$ by reversal and write
$`p=m+b,\ n=2m+a+b`$.

| Range or step | Evidence |
| --- | --- |
| $`m=0`$ or $`b=0`$ | Gaussian binomials or the type A reduction in [CLASS.md](CLASS.md) |
| $`m=b=1`$ | Direct first differences in [SMALL.md](SMALL.md) |
| $`n\lt 112`$, and also $`p\le14,\ a\lt 224`$ | Exact integer arrays in [check_finite.py](check_finite.py) |
| $`3\le p\le14,\ m,b\ge1,\ a\ge224`$ | Rational signs for 90 pairs, all larger $`a`$, in [check_small.py](check_small.py) |
| $`n\ge112,\ p\ge15,\ m,b\ge1`$ | The two sign claims in [PROOF.md](PROOF.md) |
| Auxiliary estimates for parents and children | [moments.cpp](moments.cpp), [check_low.py](check_low.py), [fourier.cpp](fourier.cpp) and [check_constants.py](check_constants.py) |

The two independent ways of computing **finite arrays** in
[check_profiles.py](check_profiles.py) are direct word enumeration
and the recurrence. The script also checks the moment identities and
reversal. [check_samples.py](check_samples.py) computes a further set of
profiles without using reversal, then checks the moment bounds directly
on their coefficients. These comparisons help catch errors in the
implementations. The unbounded ranges are proved using the reductions
and exhaustive bounds described in the notes.

## How to reproduce

Use this directory on an x86-64 system with 64-bit `long`, a C++20
compiler, the GMP development package with C++ bindings, and a Python
3.12 environment. Keep assertions enabled. The tested versions were
GCC 13.3, GMP 6.3, Python 3.12.3 and the two packages below.
The full moment calculation stores 223,181 vectors of big integers.
Allow several GiB of RAM. Run in order to keep peak memory down.

```bash
set -eu
python3 -m pip install python-flint==0.9.0 sympy==1.14.0
python3 check_profiles.py
python3 check_finite.py
python3 check_small.py
python3 check_constants.py
out=$(mktemp -d)
g++ -std=c++20 -Wall -Wextra -pedantic -O3 -fno-fast-math -ffp-contract=off \
    fourier.cpp -o "$out/fourier"
"$out/fourier"
g++ -std=c++20 -Wall -Wextra -pedantic -O3 moments.cpp -lgmpxx -lgmp -o "$out/moments"
"$out/moments" > "$out/moments.txt"
sha256sum "$out/moments.txt"
python3 check_low.py "$out/moments.txt"
python3 check_samples.py "$out/moments.txt"
```

The interval calculation assumes standard binary64 behavior including
correctly rounded square root and gradual underflow as specified in
[FREQUENCIES.md](FREQUENCIES.md). All moment bounds and the integration
of the low-frequency estimate use exact integer or rational arithmetic.
The timings from `moments.cpp` go to standard error. Its standard output
has 3,116 lines with SHA-256 digest
`a372bbc6031ae01004c8517bb45e10815dec6c5a1e9ff5a9fc95fb779f5f9bc9`.

### Author checks on 12 December 2026 UTC

* Direct signed lengths agreed for 209,705 involutions through rank 9.
  Symbolic identities passed, with exact moment comparisons at 294
  triples and reversal and unimodality checked on 46,781 profiles
  through rank 80. These totals include rank zero.
* The larger exact scan passed for 76,832 arrays containing 185,590,594
  coefficients, covering 152,068 classes with reversals included.
  All 90 unbounded families passed the rational sign test. The 360
  extra comparisons with the expanded polynomials also passed.
* The contraction check gave 16 positive coefficients in degree 15.
  The rational scalar comparisons passed. The slope check visited 199
  cells and accepted 88 nonempty cells, with maximum depth 12.
  The tail check covered 45,045 pairs in 45,069 accepted cells and
  visited 1,267,371 frequency bins, with maximum depth three. The largest
  accepted bound printed as 0.0779108604, below 0.078. GCC and
  Clang 17 gave identical output for `fourier.cpp`.
* The corrected moment calculation passed the class-size and low-order
  identities on the grid, exact divisions and interpolation checks.
  The integrated upper bounds for powers one and two were at most
  0.0441709 and 0.0957809, respectively. All 18 additional direct
  sums passed through order 78, including the change of method at
  $`p=48`$.

## Points checked in the argument

1. Reversal is needed when deleting a positive fixed point from a
   profile with $`a=b`$. It changes the sign of each **odd** centered
   coefficient. The two choices on each transposition are already
   accounted for by the width $`2n-2`$ of its interval.
2. The interpolation works on the entire nonnegative lattice before
   the restriction $`a=b+d`$. The extra grid beyond total degree 104
   supplies all necessary univariate evaluations through order 78.
   The checks in `cross` include a point outside the interpolation
   simplex.
3. A preliminary estimate for odd orders used
   $`W_3\ge75pn^2`$. This fails already at $`m=0,\ a=b\gt 0`$, where the
   two sides are $`150b^3`$ and $`300b^3`$. All reported bounds use the
   corrected coefficientwise comparison
   $`48W_3\succeq(m+b)(138m+84b+60d)^2`$ in [MOMENTS.md](MOMENTS.md).
   The weaker $`W_3\ge(75/2)pn^2`$ used for (F1) also holds there.
4. The tiling law for the domino estimate weights each tiling by
   its product of interval widths. Conditional on that tiling the
   singleton signs are uniform among subsets of size $`b`$. The
   optimization in (F8) follows the integral comparison with the
   chosen upper bound for the mean phase.
5. The first-difference argument tests each **child** on the full
   width of its branch. It needs the smaller cutoffs $`n\ge110,\ p\ge14`$.
   The curvature inequality tests the **parent**, with $`p\ge15`$.
   The two inequalities on the edge slopes control the directions of
   the outer tails even when the modes differ.

## Bounded check for an earlier resolution

Hart asked the class question in [2013 slides](https://mathshistory.st-andrews.ac.uk/Groups/2013/slides/hart.pdf#page=38).
The [2014 preprint](https://arxiv.org/abs/1403.7506v1) and the
published version identify the same class problem. The conjectures
about profiles summed over classes have different quantifiers.
In particular, the $`B_6`$ counterexample on p. 18 to the even aggregate
in Conjecture 6.1(b) does not decide 6.2(i). Here we make no claim
about the odd aggregate in 6.2(ii), type D, or log-concavity.

The [search record](https://github.com/1337isnot1337/solved-conjectures/issues/1641)
covers the primary sources and authors, citations, catalogue and issue
checks and the repository's [prior-art venues](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md).
Searches combined the identifiers and authors with signed involutions,
hyperoctahedral groups, Coxeter length polynomials, class profiles,
unimodality and log-concavity. [Dukes](https://arxiv.org/abs/math/0412222)
treats related statistics and aggregate questions. [Schubr](https://doi.org/10.5281/zenodo.25030971)
concerns type A, and [de Man](https://arxiv.org/abs/2609.08000)
studies rationality of generating functions. The more recent
Hart–Rowley question about greedy prefixes concerns a different
property of involution lengths.

I found no previous resolution of the type B class assertion in this
search through 12 December 2026. Some checks were limited to titles,
paths or indexed text. OpenAlex rate limits affected broader searches
and the citation refresh. The search cannot exclude an unindexed proof.
