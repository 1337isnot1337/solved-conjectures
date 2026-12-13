# All-rank Gaussian minima on the primal type-A lattice

Self-review, 11 December 2026. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/967)
· [Scope and prior work](ALL-RANK-SCREEN.md)
· [Positive contour](CONTOUR.md)
· [Complementary range](UNIVERSAL.md)

## What the proof establishes

In the normalization $`\sum x_i=0`$ with roots of squared length two,
there is one minimizing class for even coordinate count and there are
two for odd coordinate count. These are exactly the deep holes, at
every positive Gaussian scale. The assertion is for all translations
in the real span of the primal lattice. The dual lattice is a separate
problem. Questions about other stable cold spots in `1.6 of
[Bachoc, Moustrou, Vallentin and Zimmermann](https://arxiv.org/pdf/2502.08819#page=8)
remain separate as well.

Codex derived and checked these arguments for Cinna Davis's Solved
Conjectures project. This record describes the author's own checks.
There has been no independent review, external refereeing or Lean
verification of the all-rank proof. Earlier reviews of the high-rank
theorem and special loci apply to those results alone. The
[owner's temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
permits publication with this disclosure.

## Proof audit

1. **Contour.** The coefficient is taken in the product over individual
   coordinates before any change of radius. The inner and outer radii
   can be bounded by $`e^{-2\alpha}`$ and $`e^{2\alpha}`$, since the
   lift fixes integers and is increasing. In particular neither end
   involves a contour through the singularity at zero. The imaginary
   contribution of a radial segment is bounded by its log length times
   the supremum of the imaginary part of the product there. It vanishes
   in the limit even if a factor has a zero on the negative real axis.
   On the chosen curve the product is positive. Its multiplier is
   $`e^{+\alpha Nq^2}`$ after the term linear in $`\sum x_i`$ cancels.

2. **Phase and parity.** The Gaussian Fourier transform at
   $`2\pi m-\theta`$ gives the linear exponent $`as m`$. The first
   product factor has phase $`+j_{a(1-s)}`$. The phase expression in
   the proof is an equality of continuous lifts because it holds at
   $`y=1/2`$. Integer shifts of the coordinates therefore matter.
   For odd coordinate count the signed sum of $`G`$ is an odd
   multiple of $`\pi`$. Replacing a boundary angle by the other
   representative changes this sum by $`2\pi`$ and leaves $`L,H`$
   unchanged. The cost of the radius is $`N\overline H^2/(4a)`$.

3. **Supporting line.** The lower bound comes from linearizing a
   square, so the slope of $`H`$ is weighted by $`+c`$. Substitution
   of $`H=G-z`$ leaves the two nonnegative terms displayed in `3.
   The sign of $`\ell`$ follows from the trapezoid estimate for
   $`u\ge4/3`$ and the single leading kernel for smaller $`u`$.
   The mass of the kernel on the initial fraction of each interval
   bounds $`T_u(t)`$ from above, which is needed even in the
   large $`u`$ tangent argument. No convexity on the whole circle
   is assumed.

4. **Small $`u`$.** The tail pairs start at $`2a-u`$.
   In $`sG'`$ the leading term is $`S/D`$ and both corrections have
   negative signs. The estimate for $`c+\ell`$ uses
   $`1-1/G'(t)`$ as well as $`t\ge\rho sb`$. Dropping either gain
   would make the endpoint check weaker. The second derivative of
   $`\mathcal D`$ is taken in $`v=\cos z`$, which reverses order.
   Its strictly negative slope at $`\cos t`$ gives a minimum at
   $`t`$ in the angle variable. A possible later stationary point
   cannot improve on both endpoints. The comparison at $`\pi`$
   rules out the second endpoint.

5. **Large $`\alpha`$.** The averaging proof gives a lower bound on
   each permutation orbit with its exact original weight. The ratio
   $`R_k`$ retains the infinite tails. It is minimized at a middle
   level by symmetrized convexity. The Bernoulli probability at its
   integer mean is bounded below by separately increasing its numbers
   of expected successes and failures to $`k`$ and $`N-k`$ in the
   constant-parameter comparison. Together these two estimates are
   equalities at a scalar point. In the needed range
   $`N\ge5`$, $`\alpha\ge16/5`$, the entropy tangent is strictly
   supporting even at the endpoints. The middle level is forced by
   equality. No estimate for unknown high-rank thresholds enters.

6. **Coverage and strictness.** Even counts use the positive integral
   alone. Count three uses the triangular lattice with rectangular
   periods one and $`\sqrt3`$, for which the half-period derivative
   ratio decreases strictly. For odd counts at least five, the two
   cases overlap because $`16/5\lt\pi^2/3`$. A central class realizes
   the same pointwise comparison for the whole contour. If equality
   holds at even one interior angle then reversing the common shift
   gives one of the listed classes, so no strictness is lost under
   integration.

## Checks

The [rational verifier](check_universal.py) encloses exponentials by
Taylor sums and a geometric remainder, uses the exact pentagon angle
and classical rational bounds for $`\pi`$, and checks the stated
scalar margins for both arguments. Run
`python3 -I -O -B check_universal.py` in this directory. The checks
are independent of floating-point arithmetic. The analytic reductions
and calculus are justified in the proofs.

In separate floating-point tests I compared direct coefficient
convolution with the positive contour on 70 inputs. I used
$`\alpha=0.5,1.7,3.2,4,8`$ and $`N=2,3,4,5,7,10,17`$, with one
central and one random zero-sum vector per pair. The largest observed
relative discrepancy was below $`4\cdot10^{-15}`$. For 495 choices
of $`a,s,N`$ including both sides of $`u=4/3`$ I also evaluated the
supporting gap at 62,865 points, with no violation above a tolerance
of $`10^{-10}`$. These are diagnostics only. Neither test certifies
an interval or enters the proof.
