# Sources, scope and checks for the two-index theorem

[Theorem and proof](README.md) · [Tracking issue 1804](https://github.com/1337isnot1337/solved-conjectures/issues/1804)

## What the source asks

[William Ma, J. Math. Anal. Appl. 234 (1999)](https://doi.org/10.1006/jmaa.1999.6378)
states the conjectured bound for independently chosen indices
$`n,m\ge2`$ in the normalized univalent class. The inequality is
visible in the [publisher's abstract](https://www.sciencedirect.com/science/article/pii/S0022247X99963783).
I also checked [Allu and Pandey, p. 2](https://arxiv.org/pdf/2209.10595#page=2).
The source check uses the abstract and later statements. I did
not have the full publisher text. Ma treats subclasses, and
[Allu and Pandey's initial coefficients paper](https://arxiv.org/abs/2209.11231)
includes $`(2,3)`$ and $`(2,4)`$.

[Cheung, Hu and Tang, Hexagon 2611.01232v1](https://hexagonmath.org/pdf/2611.01232v1)
treat the large diagonal. [Zhang, arXiv 2612.08910](https://arxiv.org/pdf/2612.08910)
treats the diagonal. The use of their analytic lemmas is specified
in the [radial argument](radial.md), [kernel comparison](kernel.md)
and [arc argument](arc.md). These papers are recent preprints.
The diagonal alone gives neither independent indices nor the
relative phase at the sum index needed here.

## A published claim

[Krushkal, Axioms 15 (2026), Theorem 3](https://doi.org/10.3390/axioms15030225)
claims the entire estimate and a uniqueness assertion. The stated
reason is Theorem 1. Under the rotational homogeneity interpretation
used for the Zalcman example in that paper, Theorem 1 encounters the
counterexample in
[Cheung, Hu and Tang, Appendix B.1](https://hexagonmath.org/pdf/2611.01232v1#page=13).
The functional $`(4a_3^2-7a_5)^3`$ has modulus one on normalized
Koebe rotations but modulus 27 at $`z/(1-z^2)`$. That appendix
also checks the separation condition for the larger rotation set.
The literal opposite-angle invariance requirement would exclude
the Zalcman example itself. Compare the [related Goodman audit](https://github.com/1337isnot1337/solved-conjectures/blob/68986d8365d387c8ad96613bf6e567a80f80b269/research/goodman-multivalent/audit.md#a-possible-shortcut-that-fails).

Independently, $`z/(1-z^2)`$ gives equality at $`(2,2)`$ since
$`a_2=0,a_3=1`$. Its injectivity follows from
$`(z-w)(1+zw)=0`$ when two values agree.
This contradicts the general uniqueness assertion with the printed
index range. It gives no counterexample to the bound. I found no
separate proof there of the off-diagonal estimate and make no claim
of priority over a valid earlier argument.

## Bounded prior-resolution and duplicate check

On 12 December 2026 the [initial screen](https://github.com/1337isnot1337/solved-conjectures/issues/1804)
used the names of Ma and Zalcman, the DOI, the generalized functional,
related arXiv identifiers and univalent coefficient terminology.
The checks covered the publisher and citation records, 97 Semantic
Scholar citations of Ma, arXiv, DataCite including repository deposits,
Hexagon, Palomar and other AI indexes, the Omega tracker, Principia Math,
Mathlib, formal-conjectures, open-math-agents, personal proof repositories,
the prize registry, OpenAI Math and indexed author and forum results.
Some abstracts were unavailable, some repository trees were truncated
and the OpenAlex forward citation request was rate limited.

The search of both open and closed GitHub records and of both repository
branches found no other campaign on this estimate. At main 8b9b4119d
and research a2b273a93 the Goodman source discussion was the only
matching Markdown outside this work. The composition problem there
is about polynomial transforms of a univalent map. The target here
is a single product of two coefficients minus a third coefficient.
No earlier unrestricted proof for independently varying large indices
surfaced beyond the disputed claim above. These searches cannot rule
out missing or concurrent work.

## Checks and limits

This is an author-checked proposed partial theorem. There is no
independent mathematical review or Lean verification. The proof
does not use a numerical cutoff, a floating-point inequality or the
finite certificates in the diagonal paper.

* The radial argument uses $`L\epsilon`$ without an absolute bound.
  The initial short rows in the fit are charged separately, and both
  uses of radial tail absorption have a fixed exponential gain over
  polynomial growth. The derivative comparison uses index $`200L`$
  so that even the outer radius is in the stated range.
* The kernel comparison keeps the odd cancellation factor when
  $`y`$ approaches one. Its small-$`y`$ estimate uses a Laurent
  coefficient on an expanding circle. The parity mismatch at the
  sum index is paid for by the even smaller index through the
  rotation-invariant quantity $`1-|t_1|^2`$.
* The arc argument uses the truncated square root for the
  Lebedev–Milin perturbation. Its initial localization uses the
  actual function on an interior circle. The convolution estimate
  is the step between the two.
* On homelab, running `python3 check_kernel.py` from this directory
  gave 216 derivative comparisons and 112,896 parity samples from
  independently generated Laurent coefficients. The [script](check_kernel.py)
  uses 90-digit decimal arithmetic as a cross-check only.

### The bounded smaller indices

The [extension](bounded.md) separates a fixed smaller index from the
first argument's unbounded smaller index. I checked the following
points when combining the estimates.

* The contribution of the first fixed logarithmic coefficients uses
  the weights $`1-j/m`$ on both sides before subtraction. A free
  $`O(1/m)`$ error would be too large when the deficit tends to zero
  arbitrarily fast.
* The mass estimate uses the derivative of a rotation-minimized
  expression. The moving cutoff absorbs its last-coordinate terms.
  The odd version first separates the linear forcing on odd indices.
  Its initial interval cannot simply be discarded.
* In the step of length two the small parity weight is retained by
  differentiating the Chebyshev difference. For the step of length
  one, comparison uses both shifts. The estimate in just one
  direction could have equality to leading order at smaller index two.
* The threshold is existential. A proof by contradiction for each
  fixed smaller index gives a common threshold because the first
  argument leaves only finitely many such indices. This does not
  locate or settle all the remaining pairs.

The [second check](check_neighbors.py) uses a radial chain with a
single change of driving point. In the notation of
[the mass estimate](motion.md), take $`\xi=-1`$ through time $`T`$
and $`\xi=1`$ afterwards. The normalized map on the first interval is
$`K/(1+4e^{u-T} K)`$ and on the second it is $`-K(-z)`$.
This follows by substitution in the radial equation. The denominator
of the first map written with numerator $`z`$ is
$`1-2(1-2e^{u-T})z+z^2`$, so the logarithmic coefficients are
Chebyshev polynomials of the first kind. The check compares these
coefficients against 17 chain equations and compares the
[common integral (2)](neighbors.md#1-a-common-integral-and-the-matching-parity-comparison)
against the direct Milin sums for indices 2 through 18 by exact
polynomial identities in $`e^{-T}`$. All 34 comparisons passed on
homelab with `python3 -B check_neighbors.py`. They test the conventions
used in the proof. No finite calculation supplies the uniform bound.
