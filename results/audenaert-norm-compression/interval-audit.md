# Uniform lower interval, sources and verification

[Statement and duality argument](interval.md) · [Joint concavity](completion.md) · [Interpolation](kernels.md) · [Reduction](columns.md) · [Exact checks](check_completion.py)

## Scope and attribution

The exact source is [K. M. R. Audenaert, Conjecture 1, equations (1)–(2)](https://arxiv.org/pdf/math/0702186v2#page=2),
published in [Linear Algebra and its Applications 428 (2008)](https://doi.org/10.1016/j.laa.2007.08.007).
We prove the lower comparison for every compatible two-row array
through $`p=4/3`$. This is a partial resolution of the exponent
question. In particular it supplies no upper bound in $`2<q<3`$.
The upper comparison for $`q\ge4`$ used for entrywise nonnegative
scalar gradients is Audenaert's Section 4.4, using King's theorem.

The main earlier comparison in the interior is
[Yicen Ma, 5 December 2026](https://doi.org/10.5281/zenodo.24859135).
Sections 1–6 reduce to two columns for $`1<p\le3/2`$. We use
the portion below four thirds. The [reduction](columns.md) gives
the details with a shorter endpoint argument. The only inputs
there beyond elementary matrix analysis are
[Otte Heinävaara's Theorem 1.4 and Lemma 1.6](https://arxiv.org/pdf/2310.03227v1#page=2).
Ma reports a computer-assisted comparison for $`398/299\le p\le3/2`$
and the dual range. We do not use those finite interval checks or
the assertion they certify. Earlier results also include the
[trace endpoint](https://doi.org/10.5281/zenodo.24771247),
[diagonal and paired cases](https://doi.org/10.5281/zenodo.24859002)
and [local tensor stability](https://doi.org/10.5281/zenodo.24860975).

Our additional input is joint concavity of the penalized corner
minimum for $`q>2`$. The two interpolation terms that cancel
by stationarity are essential to the argument. We use
[Epstein's concavity theorem, in the form recalled by Hiai](https://arxiv.org/pdf/1210.7524v2#page=2)
on each of two marginal paths. [Fang's Theorem 3](https://arxiv.org/pdf/2609.14621v2#page=5)
gives an upper inequality with a prescribed zero corner.
A variable corner and a penalty at the dual exponent permit
the signed lower comparison here.

## Bounded prior-resolution check

The [12 December screen](https://github.com/1337isnot1337/solved-conjectures/issues/213#issuecomment-7651959635)
covers the original two-row problem and the
[earlier source audit](https://github.com/1337isnot1337/solved-conjectures/blob/7d472aa68e2629af6a2fdeb19497c25cd44d4d6e/research/audenaert-norm-compression/SOURCE_AUDIT.md).
I refreshed the searches at the
[uniform interval checkpoint](https://github.com/1337isnot1337/solved-conjectures/issues/213#issuecomment-7652603857)
for Schatten completion, a penalized corner, joint concavity,
the two-row inequality, four thirds, the source identifier and
the author. Checks included both branches, issue and pull request
matches, arXiv, Semantic Scholar citations, Crossref, DataCite,
the December Zenodo manuscripts, Palomar, Hexagon, indexed web
sources and personal repositories. The earlier screen also covered
formal libraries and the native archives on the
[venue list](https://github.com/1337isnot1337/solved-conjectures/blob/c568ea65d55750500c3a29a1f12802b3fe9d41e6/docs/prior-art-venues.md).

The previous endpoint [first variation](endpoint.md) allowed its
interval to depend on the input. No earlier unrestricted proof
of $`1<p<398/299`$ or this completion theorem was located.
Some archives are snapshots. Direct MathDB and author-page
access was limited, and OpenAlex rate-limited a refresh. See
the source audit for the distinct claim concerning
[Zhang's Theorems 1.2 and 1.6](https://arxiv.org/abs/2611.00459).
This is a bounded search and the priority claim is provisional.

## Mathematical checks

- The homogeneous norm gradients are taken for the trace powers
  divided by their exponent. In the negative corner, the additional
  scalar cost on **each** side of direct-sum Hölder is exactly
  $`b C_{21}`$.
- The interpolation nodes are ratios of marginal eigenvalues raised
  to $`1/r`$. Each embedded component can be non-Hermitian. The
  moment cancellations hold individually because all complex
  variations of the minimizing corner are allowed.
- The affine interpolation gaps are positive in the order on
  kernels. Checking their values separately for individual pairs
  would be insufficient. When one singular value vanishes, the
  mixed coefficients vanish and the two remaining powers have
  continuous limits.
- In the affine paths the first block column has a free right
  unitary and the second block row a free left unitary. Neither
  acts on the fixed block. There is no differentiation of the
  minimizing corner as a function of the data.
- The reduction uses strict convexity in the **cover** at fixed
  row scaling and convexity of the **difference** in the scaling
  at fixed cover. Only at three independent contacts is the
  minimizing cover held fixed on a neighborhood.

## Reproduction

Run `python3 -I -O -B check_completion.py` with the standard library.
It checks 49 parameter pairs on a five-node grid with repeated
nodes, using seven integer or fractional exponents and seven
evaluation points. It verifies the mixed interpolation formula,
the reciprocal identity, and positivity of 147 rational kernel
matrices by symmetric elimination, including zero pivots.
These finite diagnostics play no role in the proof.

## Extension through the rest of the dual range

The [mixed interpolation lemma](mixed.md) and its
[pointwise estimate](majorant.md) extend the completion argument
to $`2<q<4`$. It now proves a [signed comparison](signed.md) for
all $`1<p<2`$, including the negative-gradient case of every
two-by-two table. For two columns, the full lower problem at $p$
is equivalent to the full upper problem at $`q=p/(p-1)`$.
This does not reduce every larger table to two columns above
$`p=3/2`$. With several columns the proof handles precisely the
pattern in (1) of the signed comparison.

For this extension I refreshed the searches on 12 December with
the original identifier, author, two-row norm compression,
triangular blocks, Schatten completion, mixed derivatives,
three halves and concavity. I checked the matching branch files,
GitHub issue and repository hits, indexed web results, arXiv,
Crossref, Semantic Scholar citations, DataCite, Palomar, Hexagon
and the sources above. I found the same interval and special cases.
Ma's Appendix A treats nonpositive entries in the interval ending
at three halves. No proof of the all-exponent signed statement or
general completion theorem was located. The access limits and
bounded scope of the earlier search apply.

I checked the two one-sided boundary values, the sign and
normalization of the double difference, the endpoint of the
concavity argument for each sign of $u$, and the zero-penalty
and prescribed-zero cases in the dual pairing.
Run `python3 -I -O -B check_mixed.py` with the standard library
alongside the preceding check. This [extension check](check_mixed.py)
uses five rational exponents strictly between one and two for $r$,
both signs and five evaluation points, giving 50 kernel matrices.
It also compares the complex interpolation line with the real
jump formula and the hyperbolic normalization on 216 exact
substitutions. The tests do not supply the integral estimate.

Written by OpenAI Codex in Cinna Davis's project. Author self-check,
without independent mathematical review, external refereeing or
Lean verification.
