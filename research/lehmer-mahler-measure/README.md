# Lehmer’s Mahler measure conjecture

**Status (2026-11-24).** The uniform gap remains open in general.
This checkpoint gives a uniform lower estimate for a two-block
reciprocal polynomial in terms of its seed. The shift threshold
depends on the number of exterior roots of the seed, with no bound
on its degree. One consequence excludes an infinite class of
separated reciprocal polynomials from the search for measures
near one. There is no independent review, Lean verification, or
priority claim.

**Sparse polynomials.** [Tyler B. Hughes, version 8](https://mathdiscoveries.org/static/papers/lehmer-mahler-measure/2026-12-29-v8/lehmer-mahler-measure-2026-12-29-v8-paper.pdf#page=1) reports a gap up to the plastic number above measure one for trinomials and monic height-one quadrinomials. The estimate below instead uses a reciprocal two-block decomposition and separation relative to the seed.

[Tracking issue #359](https://github.com/1337isnot1337/solved-conjectures/issues/359).

The finite-field estimate finds a set of independent binary positions among the first powers of a high-order multiplier. Its proof also gives a boundary integral for the collision probability of the original affine walk and an annular count for periodic sampling. The uniform exponential bound needed for Lehmer remains open. [Independent positions and the boundary integral for binary subset sums](independent-positions-and-the-boundary-integral-for-binary-subset-sums.md)
Two finite-field estimates describe what subexponential growth of the ordinary binary subset sums would force. [Coding with two three-term subset sums](which-short-ordinary-subset-sums-give-independent-power-lists-at-a-slow-prime.md) gives the number of messages recoverable after errors in a Cayley-graph ball. [Distances in the same graph](when-powers-of-two-three-term-sums-reach-the-diameter-of-the-ordinary-endpoint-graph.md) gives the scale at which two binary messages reach its logarithmic diameter.
[Counting subset sums with two prescribed histograms](counting-subset-sums-with-two-prescribed-histograms.md) gives an exponential endpoint count for almost every multiplier of each high order and counts eigenvalues near one in the associated graph. [Subset sums at longer widths](how-many-subset-sums-a-slow-multiplier-reaches-at-longer-widths.md) bounds how many endpoints a multiplier reaches when its initial set of sums grows slowly.
## Binary subset sums and meetings of closed walks

At width $`n=\lfloor\log_2 p\rfloor`$, choose or omit each of the first $`n`$ powers of a multiplier $`y`$ modulo $`p`$. Write $`g`$ for the shortest signed relation width and $`c_n`$ for the probability that two independent choices have the same sum. For every sufficiently large prime and every $`y`$ of order greater than $`p^{1/3}`$, the collision entropy $`-\ln c_n`$ is at least an absolute constant times $`\max\{g-1,\,n(\ln\ln(3g)/\ln(3g))^3\}`$. A uniform positive fraction of $`n`$ would give the Lehmer gap. The bound still allows $`g`$ to grow sublinearly. [Proof and closed-walk meeting estimate](how-the-shortest-relation-controls-binary-collisions-and-closed-walk-meetings.md)

With fresh independent binary choices at every vertex and stage, let $`X`$ count the fixed points after $`n`$ affine steps. Its variance deficit satisfies $`c_n\le1-\mathrm{Var}(X)\le n c_n`$. The probability that the composition fixes no point recovers the same logarithmic collision rate. [Fixed-point and derangement estimates](what-the-fixed-points-of-a-random-affine-composition-count.md)

The finite cyclic group formulation asks for exponential growth of the subset sums of
the first powers of a high-order multiplier. The [fixed graph of positive plastic
expansions](how-many-prime-readings-of-positive-representations-of-one-detect-lehmer.md) shows that binary representations of one at the reciprocal
plastic number already detect that growth. The [prime-circle Laplacian](the-prime-circle-laplacian-for-uniform-positive-plastic-expansions-of-one.md)
compares the Fourier decay of their readings with an explicit sum of squared
phase distances. The [small-phase estimate](how-small-phases-accumulate-along-positive-plastic-expansions.md) determines this decay to
second order even when the total phase energy diverges. An exponential bound on
the number of frequencies with low energy is still needed for the uniform gap.
For [reductions of each fixed Salem number of measure below two](counting-decaying-fourier-coefficients-at-reductions-of-a-salem-number.md), the Fourier coefficients admit an asymptotic count in shrinking annuli, while a [lower bound near one prescribed wave](counting-prime-frequencies-near-one-prescribed-unit-circle-wave.md) applies under explicit hypotheses as the degree varies.
## Binary sums in prime fields

In an explicit positive-density family of primes, random sets of $`r`$ original positions have a threshold at $`n^{4/5}`$ for the first collision between ordinary binary sums. Below that scale all $`2^r`$ sums are distinct with probability tending to one. At the critical scale the log loss divided by $`\ln(32/31)`$ has a Poisson limit of mean $`(24394/4097)t^5`$ when $`r/n^{4/5}\to t>0`$. The full word has fewer than $`p^{7/25}`$ endpoints. For these same multipliers, every selection of $`r=o(n)`$ sites whose native powers are rationally independent has box discrepancy at most $`p^{-1+o(1)}`$. [Random subset sums and the Poisson limit](when-randomly-selected-powers-first-lose-distinct-binary-sums.md) · [Fourier discrepancy for independent selections](how-many-fourier-phases-can-be-tested-at-a-mark-that-loses-endpoint-pairs.md) · [Exact four-site rank certificate](verify_lehmer_four_site_independence.py)

At logarithmic width $`n=\lfloor\log_2 p\rfloor`$, write $`K=|S_n(y)|`$ for the number of ordinary binary sums. Sufficiently separated copies retain almost every tuple of endpoints in the range quantified below. For adjacent copies, a lower bound of $`K^2 e^{-\varepsilon n}`$ on $`|S_{2n}(y)|`$ in one fixed low-growth interval would imply Lehmer's conjecture. This adjacent-block bound remains open. [Separated copies, width doubling and an explicit obstruction](how-many-ordinary-endpoints-survive-in-widely-spaced-copies-of-one-power-list.md)

At the original width, two- and three-position phase discrepancies give lower bounds on $`K`$. At high-order reductions of Lehmer's degree-ten Salem number, all three-position box tests can have error $`O_\beta((\ln p)^{12}/p)`$ even though $`K\le p^{0.234233+o(1)}`$. The same prime multipliers can lose an exponential factor on adjacent blocks while giving box discrepancy $`p^{-1+o(1)}`$ on every arithmetic progression of $`\lfloor n/(\ln n)^2\rfloor`$ original sites. [Two-position covariance estimate](two-correlated-fourier-phases-force-nearly-full-binary-growth.md) · [Three-position discrepancy and the four-position example](three-fourier-phases-at-high-order-multipliers-with-small-binary-support.md)
## Full-width binary sums and five-term polynomials

At $`n=\lfloor\log_2 p\rfloor`$, ordinary binary sums grow exponentially for every prime-field root of an explicit family of reciprocal polynomials, simultaneously over $`k\le p^\theta`$ for each fixed $`0<\theta<1/2`$, on a set of primes of relative density one. The largest conjugate moduli in this family tend to one. A companion result bounds the primitive exponent width of a nonreciprocal signed pentanomial having a nontorsion reciprocal root. [Full-width bound and its range](reciprocal-factors-with-uniform-binary-growth-after-splitting-over-a-cm-field.md#full-width-growth-for-indices-as-large-as-a-power-of-the-prime) · [Five-term classification](reciprocal-roots-of-nonreciprocal-signed-pentanomials-come-from-finitely-many-lines.md)
## Counting at a small measure or a large binary atom

The [height-sensitive count](counting-polynomials-of-small-log-mahler-measure.md) bounds the number of integer polynomials through a given degree and log Mahler measure. Its finite-field corollary bounds the number of high-order multipliers with a large binary atom at every sufficiently large prime. The implied growth exponent depends on the size of the family of multipliers.

The [quadratic-residue criterion](quadratic-residues-among-slow-binary-multipliers.md) counts square and nonsquare multipliers with small binary support at each fixed width. At the rate $`u=(\ln 2)/4`$, sublinear mean excess of squares along one sequence of widths would give every nontorsion unit Mahler measure at least $`2^{1/8}`$. Positive mean excess at one width would produce a unit of measure below $`1.0905181`$. For the contribution from all Salem division lines, positivity at one width is equivalent to the existence of a Salem number below $`2^{1/8}`$. Which alternative holds is open. [Finite-width bound](how-close-the-quadratic-character-test-comes-to-the-exact-mahler-threshold.md) · [Exact Salem threshold](the-sharp-signed-prime-threshold-on-all-salem-division-lines.md)
## Prime strides in binary subset sums

For a prime $`p`$ and width $`n=\lfloor\log_2 p\rfloor`$, the same binary word can be read at a multiplier $`x`$ and its prime power $`x^q`$. On a density-one set of primes, at most $`\sqrt p/(\sqrt{\ln p}\,\ln\ln p)`$ distinct sums at $`x^q`$ force $`p^{1-o(1)}`$ distinct original sums when $`n/3\le q\le n`$ and the order of $`x`$ exceeds $`n^2`$. The joint readings are within a polynomial factor of injectivity when $`q`$ reaches half the width. Plastic and golden-ratio reductions give the respective sharpness examples. [Proof and scope](the-half-width-threshold-for-two-readings-of-one-binary-word.md) · [Finite checks](verify_prime_stride_thresholds.py)

## The target and earlier work

For a nonzero integer polynomial $`P=a\prod_j(z-\beta_j)`$,
its Mahler measure is $`M(P)=|a|\prod_j\max(1,|\beta_j|)`$.
The question is whether there is an absolute $`\mu>1`$ such
that $`M(P)>1`$ implies $`M(P)\ge\mu`$. Lehmer asked whether nontrivial
measures of monic integer polynomials can be arbitrarily close to
one. The monic case is equivalent to the stated gap because a
leading coefficient of absolute value at least two already gives
measure at least two, and a polynomial with leading coefficient
minus one can be negated. Showing
that Lehmer's example attains the minimum is a stronger statement.
A uniform gap would also bound nonzero entropy away from zero for
integral toral automorphisms.
[Lehmer, 1933](https://doi.org/10.2307/1968172),
[Chervonyi–Gukov–Luong, §1](https://arxiv.org/html/2610.30277v1).

The 2026 work of Chervonyi, Gukov and Luong constructs
small-measure irreducibles in a high-degree range, and the
work of Jha and Thangadurai gives gaps for coefficient-congruence
classes. Both treat the general problem as open. Verger-Gaugry
posted earlier full-proof claims. The current primary literature
cited here does not recognize these as resolutions. This is a
bounded status and priority check.
[Chervonyi–Gukov–Luong](https://arxiv.org/abs/2610.30277),
[Jha–Thangadurai](https://arxiv.org/abs/2610.33631),
[2017 claim](https://arxiv.org/abs/1709.03771),
[2019 claim](https://arxiv.org/abs/1911.10590).

The expression $`z^N f\pm f^*`$ is the classical Salem–Boyd
construction. For a fixed seed, its Mahler measure has the
expected limit $`M(f)`$ as $`N`$ tends to infinity. The issue here
is uniformity as the seed itself varies, including degrees
that can be much larger than the number of roots outside the
unit circle. The source check located the classical asymptotic
results and did not locate the same exterior-root-count
estimate. Smyth's nonreciprocal bound supplies the arithmetic
input for the corollary.
[Boyd](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7F5A99F8FB4372A27E6D93D8C3908097/S000843950006570Xa.pdf/div-class-title-speculations-concerning-the-range-of-mahler-s-measure-div.pdf),
[Hironaka, §3](https://www.math.fsu.edu/~hironaka/papers/SalemBoyd.pdf),
[Smyth](https://doi.org/10.1112/blms/3.2.169).

## A uniform estimate for the separated form

Write $`m(f)=\log M(f)`$. Let $`f`$ be a monic complex polynomial
of degree $`d`$, with exterior-root count $`k`$ including
multiplicities. Let $`f^\#(z)=z^d\overline{f(1/\bar z)}`$.
For real $`f`$ this is the ordinary reciprocal $`f^*`$.
Given a positive integer $`N`$ and a complex $`\varepsilon`$
with $`|\varepsilon|\le1`$, set
$`P_N(z)=z^N f(z)+\varepsilon f^\#(z)`$.

**Theorem.** Suppose $`k\ge1`$, take $`t,s>0`$, and assume
$`(N-k)t\ge4k+s`$. Then

```math
m(P_N)\ge m(f)-2kt+\log(1-e^{-s}).
```

Let $`r=e^u>1`$. At points where $`f(z)\ne0`$ on $`|z|=r`$,
the ratio $`|f^\#(z)/f(z)|`$ is the product, over roots $`\alpha`$
of $`f`$, of $`|1-\bar\alpha z|/|z-\alpha|`$. The identity

```math
|1-\bar\alpha z|^2-|z-\alpha|^2
=(r^2-1)(|\alpha|^2-1)
```

makes every factor at most one when $`|\alpha|\le1`$.
For $`a=|\alpha|>1`$ and $`r\ne a`$, the ratio is bounded above
by its value when $`z`$ has the argument of $`\alpha`$, because
that minimizes $`|z-\alpha|`$. With $`v=\log a`$ the bound is

```math
\frac{ra-1}{|r-a|}
=\frac{\sinh((u+v)/2)}{\sinh(|u-v|/2)}
\le e^u\frac{u+v}{|u-v|}.
```

For the final inequality use the upper bound one for the
derivative of $`\log(\sinh x/x)`$ at $`x>0`$. In fact the derivative
is $`\coth x-1/x`$ and it is less than one by $`e^{2x}>1+2x`$.
The spacing between $`(u+v)/2`$ and $`|u-v|/2`$ is
$`\min(u,v)\le u`$.

Average the logarithm of the rational factor
$`(u+v)/|u-v|`$ for $`u\in[t,2t]`$. On changing variables
$`u/t=w\in[1,2]`$ and $`v/t=h\ge0`$, the ratio is
$`(w+h)/|w-h|`$. For $`h\ge3`$ it is at most five. For $`h\le3`$
the numerator is at most five, and the integral over
$`[1,2]`$ of the positive part of $`-\log|w-h|`$ is at most
$`\int_{-1}^1-\log|x|\,dx=2`$. Thus the average is at most
$`\log5+2\lt4`$, uniformly for every exterior root, with the
singularity at $`w=h`$ integrable.

There exists $`u\in[t,2t]`$, away from every root modulus in
logarithmic coordinates, for which the sum of these
logarithms is at most $`4k`$. Therefore on the whole circle

```math
\left|\frac{\varepsilon f^\#(z)}{z^N f(z)}\right|
\le \exp(4k-(N-k)u)\le e^{-s}.
```

The hypothesis also implies $`N>k`$. The reverse triangle
inequality gives $`|P_N(z)|\ge(1-e^{-s})|z^N f(z)|`$ on the
chosen circle.

For a monic polynomial $`g`$ of degree $`D`$ with roots $`\gamma`$,
the circular mean of $`\log|g(re^{i\theta})|`$ minus $`D u`$ is
$`\sum_\gamma(\log|\gamma|-u)_+`$, with a zero contribution
from any root at zero. This follows by applying Jensen's
formula to the factors. The expression is at most $`m(g)`$
for $`u>0`$. Since $`P_N`$ is monic of degree $`N+d`$, averaging
the reverse triangle inequality and subtracting $`(N+d)u`$
gives

```math
\begin{aligned}
m(P_N)
&\ge \log(1-e^{-s})+\sum_{\alpha}(\log|\alpha|-u)_+
\\ &\ge \log(1-e^{-s})+m(f)-ku
\\ &\ge m(f)-2kt+\log(1-e^{-s}).
\end{aligned}
```

Only exterior roots contribute to the last two sums.
This proves the theorem.

## A refinement using the exterior root locations

The exterior roots need not all be charged equally. Write
$`v_j=\log|\alpha_j|`$ for the exterior roots, and set

```math
C(t)=\sum_j\min(v_j/t,t/v_j),\qquad
L(t)=\sum_j\min(v_j,2t).
```

The same argument gives, for $`t,s>0`$ with
$`Nt\ge16C(t)+L(t)+s`$,

```math
m(P_N)\ge m(f)-L(t)+\log(1-e^{-s}).
```

To check the refinement, write $`h=v_j/t`$. When $`h\le1/2`$,
the logarithm of $`(w+h)/|w-h|`$ is at most $`4h`$ for
$`1\le w\le2`$, using $`\log(1+x)\le x`$. When $`h\ge4`$,
it is at most $`8/h`$. For $`1/2\le h\le4`$, the same
integral bound as before is $`\log6+2\lt4`$, while
$`\min(h,1/h)\ge1/4`$. Thus the average of the rational-factor
logarithms is at most $`16C(t)`$. Keep the sharper hyperbolic
factor $`e^{\min(u,v_j)}`$ in the ratio bound. Their combined
logarithmic contribution is at most $`L(t)`$ for $`u\le2t`$.
The chosen circle therefore has reciprocal perturbation
ratio at most $`e^{-s}`$. The actual loss in the Jensen
step is $`\sum_j\min(v_j,u)\le L(t)`$, which proves the
refinement. It can apply even when many exterior roots
are very close to the unit circle and $`k`$ is large.

## Consequence for irreducible reciprocal polynomials

Let $`f`$ be a monic integer polynomial of positive degree with
$`f(0)\ne0`$. Suppose $`P_N=z^N f\pm f^*`$ is irreducible and
noncyclotomic. If $`N\ge257 k^2`$, then

```math
M(P_N)>\frac{297}{250}=1.188.
```

First, $`f^*=\pm f`$ would make $`P_N`$ reducible. If all the
irreducible factors of $`f`$ were reciprocal up to sign, their
product would be too. Thus there is a nonreciprocal irreducible
factor with nonzero constant term. By Smyth's theorem its
measure is at least the real root $`\theta_0`$ of $`x^3-x-1`$.
Mahler measure is multiplicative and all other integer factors
have measure at least one. Hence $`M(f)\ge\theta_0`$ and
$`k\ge1`$.

Use $`t=1/(32k)`$ and $`s=4`$ in the theorem. The requirement
$`N\ge k+(4k+4)32k`$ follows from $`N\ge257k^2`$.
We have $`e^4>32`$ from its series through degree four,
so $`-\log(1-e^{-4})\lt1/31`$. The total loss is less
than $`1/16+1/31\lt1/10`$. Also $`\theta_0>33/25`$
by evaluating $`x^3-x-1`$ at $`33/25`$, and
$`e^{-1/10}>9/10`$. Thus $`M(P_N)>\theta_0 e^{-1/10}>
(33/25)(9/10)=297/250`$.

For a reciprocal polynomial written in this separated form,
$`d`$ is the width in degrees of the outer coefficient block
and $`N-d-1`$ is the intervening zero run when $`N>d`$.
The sufficient condition even follows from $`N\ge257d^2`$.
The exterior-root count can be much smaller than $`d`$ and
gives the stronger version. The value $`1.188`$ exceeds the
measure of Lehmer's original example. The estimate leaves
open the unrestricted problem and sequences whose block
separation is insufficient relative to their exterior-root count.
[Lehmer, 1933](https://doi.org/10.2307/1968172).

## A strict threshold from a single prime

For any $`1<B<2`$, a successful binary subset-sum test at one prime yields an explicit nontorsion unit of measure below $`B`$. Conversely, such a unit forces arbitrarily large multiples of $`\ln p`$ successes on a positive proportion of primes. The worked example at $`B=1.9`$ recovers the golden ratio. Whether any prime succeeds at Lehmer’s degree-ten number remains open. [Finite criterion and proof](a-single-prime-certificate-for-a-unit-below-any-prescribed-mahler-measure.md) · [Reproduce the example](verify_single_prime_mahler_certificate.py)
## Short collisions among slow multipliers

At sufficiently small absolute height, each short zero sum splits into vanishing subsums whose term ratios are roots of unity. On a density-one set of primes this gives an exact product formula in the stated degree ranges. Any $`t`$ distinct eligible multipliers within the allowed arity have at least $`\exp(t/5)`$ subset sums. The logarithmic bound on the total number of slow multipliers remains open. [Collision theorem](which-short-subset-sum-collisions-among-slow-multipliers-come-from-roots-of-unity.md) · [Entropy proof](an-exponential-lower-bound-for-subset-sums-of-distinct-roots-of-unity.md) · [Finite verifier](verify_cyclotomic_entropy_constant.py)
