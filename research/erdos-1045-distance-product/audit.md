# Scope and source screen

Checked 11 December 2026 for [issue 1363](https://github.com/1337isnot1337/solved-conjectures/issues/1363).
The target is all odd orders, including uniqueness. The problem originates
on p. 143 of Erdős, Herzog and Piranian, *Metric properties of polynomials*
(1958). [Bloom's problem record](https://www.erdosproblems.com/1045)
uses ordered pairs. [Cambie, Decadt, Dong, Hu and Tang](https://arxiv.org/abs/2603.07088v1)
state the odd-order question as Conjecture 4(i) and supply the diameter-endpoint
fact in Lemma 6. Their even counterexamples rule out an all-parities
regular-polygon answer.

## Earlier results

- [Boyang Hu's manuscript](https://github.com/Rogerhu12/Erdos1045/blob/278303faeaad3d74b9e6eac8a82e2fe51e390a28/paper/Erdos1045.pdf)
  and [JSP submission 5580](https://github.com/TheJustinSunPrize/awards/pull/5580)
  report the eventual perimeter and diameter theorems. The stated odd
  threshold is $`2^{100000000}`$. I did not replay that Lean development.
- [Efe Eren](https://doi.org/10.5281/zenodo.23730135) treats odd orders
  through 15 by a window argument. The [order 17 paper](https://doi.org/10.5281/zenodo.24664002)
  relies on that reduction. Other deposits concern [orders 6–9](https://doi.org/10.5281/zenodo.23433568)
  or [local maximality](https://doi.org/10.5281/zenodo.24797805).
  [He’s Theorem 1](https://worldresearchstate.com/research/papers/WRS-P002293/v/1/paper.pdf#page=2) gives quadratic stability near the regular polygon for every
  odd $`n\ge5`$. Global maximality requires control outside that neighborhood.
  The [Open Math Agents estimate](https://github.com/lefttosolve2/open-math-agents/pull/9568)
  gives Pommerenke's exponential factor, which is insufficient for the exact answer.
- Classical mean-chord inequalities impose other normalizations.
  [Lükő's paper](https://ems.press/content/serial-article-files/45469)
  includes fixed sums of squared side lengths. Our comparison assumes
  radial and angular hypotheses and uses the ordinary perimeter.

## Search limits

I looked for the problem number, the source identifiers, author combinations,
products of distances, extremal discriminants, Fekete points and diameter-
or perimeter-constrained polygons. The checks covered the
[discussion](https://www.erdosproblems.com/forum/thread/1045) and
[claims](https://www.erdosproblems.com/forum/thread/1045/proof-claims),
the two project branches and issue and PR searches, arXiv, DataCite,
Hexagon, Palomar, the [formal-conjectures proposal](https://github.com/google-deepmind/formal-conjectures/pull/8425),
Mathlib and Open Math Agents paths, and the Justin Sun Prize, Omega and
Principia records. I also screened the OpenAI index, mathdiscoveries,
the graph-theory AI repositories, open-problems-catalog, count-ex-machina,
aiXiv and Erdős Problem a Day. Some of these checks used cached indices and
file paths, with no guarantee that the underlying text was indexed.
The numbered Ulam and formal-conjectures direct file URLs returned 404.
Semantic Scholar returned no citing papers for arXiv:2603.07088 and
only that paper for [Sothanaphan's earlier lower bound](https://arxiv.org/abs/2512.14251).
OpenAlex metadata agreed with these counts but the citation-list requests
were rate-limited. I found no all-odd solution. Priority is unverified.

## Checks on the argument

The chain cost is homogeneous of degree one in the radii. The clipping
step uses the mixed derivative with both arguments positive, including
when two adjacent values agree. The factor $`k\tan(\pi/n)/\tan(k\pi/n)`$
is strictly below one for $`1\lt k\lt n/2`$. At a half-turn the excess vanishes.
The numerical cross-check tests the stronger inequality retaining this
factor, along with random chains, including intermediate radii above and
below the straight interpolation. It is a floating-point diagnostic.

## Effective bound and additional checks

The [large-order argument](large-orders.md) builds on Hu's Lemmas 2.1–2.3
and the associated use of the square root of the exterior derivative.
The estimate on the missing area uses a weighted coefficient norm of the
square of that series. We use the logarithmic capacity identity from
[Saff's survey, Theorem 3.5](https://www.math.vanderbilt.edu/saffeb/texts/230.pdf)
and prove the needed constant-width and support identities in the note.
The [angular transport estimate](transport.md) compares continuous Fourier
energy with the discrete regular-polygon deficit. It controls an average
over the angular mesh without a lower bound on the smallest gap.

I repeated the search for effective cutoffs, including Hu's theorem,
the product of distances for odd polygons, and the problem number,
and checked [this numerical project](https://github.com/epistemologist/erdos1045).
I found no comparable reported cutoff in the bounded screen. This is a
quantitative improvement on the previously proved eventual theorem.

The [rational checks](check_constants.py) cover the numerical margins
in the area, centering, interpolation, pair and final quadratic estimates.
They do not check the analytic steps. I also tested the transport bounds
on 836 sample meshes of sizes 3 through 213, including very unequal gaps.
These floating-point tests used the first $`12n`$ positive frequencies
and can only give a diagnostic. The proof treats all frequencies.

In the proof audit I checked the orientation of the translated intervals
in the sine product, the zero-length outcome when rounding, the
Jacobian of the support-to-polar change of variables at corners and the
normalization of the short and long pair sums. The bound on the second
harmonic uses the diameter inequality for each almost opposite pair.
Only this last part needs the odd indexing. No exhaustive check of the
remaining orders is claimed. There is no independent review or Lean
formalization of this argument.

## Cutoff of 1,000

The [new estimate](thousand.md) uses the geometry of the same
constant-width completion. The Lagrange interpolation argument uses
maximality on that completion for every vertex. The [radial difference
estimate](radial-pairs.md) is a finite-mesh argument. Its use of
harmonic extension is related to the methods surveyed in
[Estimates for commutators of fractional differential operators via harmonic extension](https://publications.rwth-aachen.de/record/809342/files/809342.pdf).
The proof here derives the specific weighted inequalities directly.
I searched again for solutions and improved effective bounds under
the problem number, product formulation, Hu's name and the odd
diameter restriction. The priority limits above still apply.

I checked the normalization of the Poisson kernel against its
periodized line expression, cancellation of the boundary penalties,
the deletion of the first harmonic in the convolution estimate and
the diagonal convention for atomic measures. For very small derivative energy the additive
angular discretization error would be too large, so the proof uses
a separate estimate from the almost opposite pairs. The [exact
arithmetic script](check_thousand.py) checks scalar margins.
It does not verify the analytic proof. This result has no independent
review or formal verification.

## Uniform separation and covering, 12 December 2026

[Eren's paper, page 16, Problem 9.6](https://doi.org/10.5281/zenodo.23730135)
asks for a lower bound on side lengths to help with short-side windows.
The [order 17 preprint](https://doi.org/10.5281/zenodo.24664002)
reports a window verification conditional on the earlier reduction.
Its abstract describes a constraint involving a short side and its two
corners. [Hu's eventual regularity argument](https://github.com/Rogerhu12/Erdos1045/blob/278303faeaad3d74b9e6eac8a82e2fe51e390a28/paper/Erdos1045.pdf)
already supplies stronger spacing information for sufficiently large
orders. In particular no new asymptotic regularity is claimed here.
Our bounds have explicit constants for every order, including the
orders where a maximizing shape is unknown.

I repeated the problem-page, claim, repository, bibliographic and result
index searches for the odd-order problem and searched for Eren's
question, short sides, corner exponents and separation of Fekete points.
The literature on [spacing of Fekete points](https://www.math.auckland.ac.nz/~waldron/Preprints/Spacing/INDAG161.pdf)
includes bounds for fixed sets and other metrics. The use of Lagrange
polynomials and exterior conformal maps for such bounds is classical.
Here an inscribed lens and the shrinking slope bound control the changing
set with explicit constants. I found no prior statement of the same
finite-order bounds. This search gives no assurance of priority and some
API requests were rate-limited.

In the [spacing proof](separation.md) I checked the sign of the
sector inequality, the inverse fractional linear map, the pole at one,
the total angle factor in the circular mean and the direction of
Jensen's bound when some zeros are outside the averaging circle.
The improvement in the slope uses only the comparison with the roots
of unity, so there is no dependence on an odd-order extremality
conclusion. The [exact arithmetic check](check_separation.py)
bounds the constants including the transition between the two choices
of lens. It does not verify the analytic argument. I have not run a
window certificate with these bounds. The general odd-order problem
is still unsettled here. The argument has had no independent review
or Lean verification.

## Arclength localization, 12 December 2026

The [weighted chord estimate](weighted-circle.md) uses the Poisson
extension of atomic data divided by the Poisson extension of the measure.
The idea of relating a double integral of squared differences to a
Dirichlet integral goes back to Douglas. For discussion of weighted
variants see [A characterization of Douglas weights](https://borowiecki.dev/pdf/2611.34221).
For related results on average chord lengths with uniform arclength
measure see [Abrams, Cantarella, Fu, Ghomi and Howard](https://ralph-howard.com/Papers/Reprints/knotenergy.pdf).
Here the sampling is a nonuniform finite set. The comparison uses
the argument of a planar extension and a weight constant on each gap.
We prove the requisite identities directly, including the force at
each atom. The formula for the first angular moment also follows
from the more general power-sum calculation using the derivative
of the polynomial with the circular nodes as roots.

I checked the problem under its numbered and polygon formulations
and looked for inequalities using chord distortion, Dirichlet integrals,
critical points of polynomials with unimodular roots and logarithmic
energy. The prior eventual theorem of Hu and the earlier bounds
in this project remain relevant. I found no corresponding set of
explicit finite-order constants. This was a bounded search. No claim
of first priority for the individual identities is intended.

In the [application](localization.md) I checked the degree-one change
from normal angle to arclength including its flat intervals, the sign
and factor of two in the boundary term, the contribution of the
diagonal in the Fourier comparison, and the factors $`1-1/n`$ from
using the divisor $`n^2`$. The latter calculation only uses the
odd-order comparison in passing from the product to the chord
inequality. Both signs of frequency are included in the norm estimates.
The [exact computation](check_localization.py) checks a degree-17
polynomial on nine subintervals by its Bernstein coefficients, the
numerical margins and the four final implications on 6,250 rational
subintervals. This is a self-audited written argument with a finite
arithmetic check, without independent review or Lean verification.
It controls the area of any completion, which can exceed the area
of the polygon itself.

## Cutoff of 100

[The bound above 100](hundred.md) uses the same primary question
and prior-work screen as the preceding estimates, in particular
Hu's eventual theorem. The conclusion is partial. The 42 odd orders
17 through 99 remain outside this proof. The proof uses two meshes.
I checked separately the transfer of the largest gap and its third
moment from arclength to polar angle. In the estimate for the polar
mesh I checked the extra gap term from rounding, its coefficient
after including the perimeter cost, the normalizations of the radial
sums and the role of odd parity in the second harmonic estimate.
In particular the second case removes the additive error that would
otherwise remain for arbitrarily small changes in the radii.

[The arithmetic script](check_hundred.py) reuses elementary bounds
from the localization check. It tests 490 additional rational
subintervals and the margins in the rest of the argument. These are
self-checks of a written proof. There is no independent review or
Lean verification of this reduction.
