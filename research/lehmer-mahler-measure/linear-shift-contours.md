# A linear shift bound from the geometry of the exterior roots

**Scope, November 29, 2026.** Under explicit spacing and modulus conditions
on the exterior roots of the seed, this note replaces the earlier
quadratic shift threshold by a linear one. For the corresponding integer
Salem–Boyd polynomials it proves a Mahler measure greater than $`6/5`$.
The hypotheses concern the full exterior root set; no Galois orbit is
discarded. They are additional restrictions, not consequences established
here for arbitrary small-measure polynomials.

The new step in this argument is to replace a circle by a contour with
small radial bumps, and then use its equilibrium measure in Jensen's
formula. Classical fixed-seed convergence for Salem–Boyd sequences is a
dependency, not a new claim; see
[Hironaka, §3](https://www.math.fsu.edu/~hironaka/papers/SalemBoyd.pdf).
The potential-theory normalization used below is standard; see
[Saff, *Logarithmic Potential Theory with Applications to Approximation Theory*](https://arxiv.org/abs/1010.3760).
No priority claim is made for this quantitative refinement.

A further extension below removes the modulus restriction entirely.
Angular spacing alone suffices at shift
$`N\ge k(200+10H_{k-1})`$, where $`H_0=0`$ and
$`H_j=\sum_{i=1}^j1/i`$. This is $`O(k\log(k+1))`$, with the same
measure lower bound and no dependence on the seed degree.

The later [arithmetic energy estimate](arithmetic-energy-shifts.md)
removes angular separation for monic integer seeds with a nonreciprocal
irreducible factor. It gives $`M(z^Nf+\varepsilon f^*)>6/5`$ at
$`N\ge480k\sqrt d\,\log(28d)`$, allowing arbitrary root clustering,
multiplicities and seed Mahler measure. That estimate uses the degree
$`d`$ as well as $`k`$; the geometric estimates in this note retain
their sharper thresholds when their spacing hypotheses hold.

## The analytic estimate

Let $`f`$ be a monic complex polynomial of degree $`d`$, and let
$`f^\#(z)=z^d\overline{f(1/\bar z)}`$. Count its exterior roots with
multiplicity as $`\alpha_j=e^{v_j+i\phi_j}`$, $`1\le j\le k`$.
Circular distances between arguments are measured in radians, in $`[0,\pi]`$.

**Theorem.** Suppose $`k\ge1`$ and

```math
0\lt v_j\le\frac1k,
\qquad
\mathop{\rm dist}(\phi_i,\phi_j)\ge\frac1k\quad(i\ne j).
```

The spacing condition is vacuous for $`k=1`$; since roots were counted
with multiplicity, it otherwise forces the exterior roots to be simple.
For every integer
$`N\ge500k`$ and every complex $`\varepsilon`$ with $`|\varepsilon|\le1`$,
the monic polynomial $`P_N=z^Nf+\varepsilon f^\#`$ satisfies

```math
m(P_N)>m(f)-\frac{139}{1524},
\qquad m(h)=\log M(h).
```

There is no condition on the number or multiplicity of roots in the
closed unit disk, or on the total degree $`d`$.

### 1. A contour avoiding every exterior root

Put $`t=1/(24k)`$ and $`\delta=1/k=24t`$. Mark each root whose radial
coordinate lies in $`[t/2,3t/2]`$. Around the argument of each marked root
put a bump: the logarithmic radius $`u(\theta)`$ is $`2t`$ within angular
distance $`t/2`$, decreases linearly to $`t`$ between distances $`t/2`$
and $`t`$, and equals $`t`$ elsewhere. The bump supports are disjoint,
because $`\delta>2t`$.

The curve $`\Gamma=\{e^{u(\theta)+i\theta}:0\le\theta\le2\pi\}`$ is
a piecewise smooth Jordan curve. Let $`D`$ be its filled interior. Then

```math
\{|z|\le e^t\}\subseteq D\subseteq\{|z|\le e^{2t}\}.
```

For a point of $`\Gamma`$ and any exterior root, write
$`\Delta_j=\mathop{\rm dist}(\theta,\phi_j)`$. We have

```math
(u-v_j)^2+\Delta_j^2\ge\frac{t^2}{4}.
```

Indeed, this follows from the angular term if $`\Delta_j\ge t/2`$.
Otherwise every other root angle is at distance greater than
$`\delta-t/2>t`$, so no other bump meets that point. If root $`j`$ is marked then
$`u=2t`$ and $`u-v_j\ge t/2`$. If it is unmarked, then $`u=t`$ and
$`|u-v_j|>t/2`$. In particular $`f`$ has no zero on $`\Gamma`$.

### 2. A uniform bound for the reciprocal perturbation

For an exterior root $`\alpha=e^{v+i\phi}`$ and
$`z=e^{u+i\theta}`$, its contribution to the logarithm of
$`|f^\#(z)/f(z)|`$ is

```math
\ell(u,v,\Delta)
=\frac12\log\left(
1+\frac{2\sinh u\sinh v}{\cosh(u-v)-\cos\Delta}\right).
```

Use $`\sinh x\le2x`$ for $`0\le x\le1`$ and

```math
\cosh(u-v)-\cos\Delta
\ge\frac2{\pi^2}\big((u-v)^2+\Delta^2\big).
```

The second bound follows from $`\cosh x-1\ge x^2/2`$ and
$`1-\cos\Delta\ge2\Delta^2/\pi^2`$ for $`0\le\Delta\le\pi`$.
Here $`u\le2t\le1`$ and $`v\le1/k\le1`$, so both apply.

Choose a root nearest to $`\theta`$ in angle. The clearance estimate
gives for this root

```math
\ell\le\frac12\log(1+768\pi^2).
```

For the other roots, order their angular distances as
$`\Delta_{(2)},\ldots,\Delta_{(k)}`$. Spacing gives
$`\Delta_{(j)}\ge(j-1)\delta/2`$: an arc of length
$`2\Delta_{(j)}`$ containing $`j`$ roots must have length at least
$`(j-1)\delta`$. The bound $`\log(1+x)\le x`$ therefore gives

```math
\begin{aligned}
\sum_{j=2}^k\ell_j
&\le\frac{4\pi^2t}{k}\sum_{j=2}^k\Delta_{(j)}^{-2}
\\ &\le\frac{16\pi^2t}{k\delta^2}\sum_{j=1}^{\infty}\frac1{j^2}
\\ &=\frac{\pi^4}{9}.
\end{aligned}
```

The sum is empty when $`k=1`$, when the same upper bound remains valid.
Thus the total exterior contribution is at most

```math
K=\frac12\log(1+768\pi^2)+\frac{\pi^4}{9}
\lt\frac92+\frac{100}{9}=\frac{281}{18}.
```

For the strict numerical bound use $`\pi^2\lt10`$ and
$`e^9>7681`$, the latter following from the exponential-series partial
sum through degree 14, which equals $`2786504767303/358758400`$.

Every root with $`|\alpha|\le1`$ contributes a factor at most one,
since on this contour $`|z|>1`$ and

```math
|1-\bar\alpha z|^2-|z-\alpha|^2
=(|z|^2-1)(|\alpha|^2-1)\le0.
```

Consequently, uniformly on $`\Gamma`$,

```math
\left|\frac{\varepsilon f^\#(z)}{z^Nf(z)}\right|
\le e^{K-Nu}\le e^{K-Nt}\lt e^{-5},
```

because $`Nt\ge125/6>281/18+5=371/18`$. It follows that
$`|P_N(z)|\ge(1-e^{-5})|z^Nf(z)|`$ on $`\Gamma`$.

### 3. Exterior Jensen with the capacity term included

Let $`\mu_D`$ be the equilibrium probability measure on $`\Gamma`$,
let $`c=\mathop{\rm cap}(D)`$, and let $`g_D`$ be the Green function
of the exterior of $`D`$ with pole at infinity, extended by zero on $`D`$.
With this sign convention,

```math
\int_\Gamma\log|z-\beta|\,d\mu_D(z)
=\log c+g_D(\beta).
```

For a Jordan domain with this piecewise smooth boundary the identity
holds for every $`\beta`$. Summing it over roots gives, for every monic
polynomial $`h`$,

```math
\int_\Gamma\log|h(z)|\,d\mu_D(z)-\deg(h)\log c
=\sum_{h(\beta)=0}g_D(\beta).
```

Domain monotonicity for the exterior Green function and the disk bounds
on $`D`$ give

```math
\max(0,\log|\beta|-2t)
\le g_D(\beta)\le\log^+|\beta|.
```

In particular, $`\int_\Gamma\log|z|\,d\mu_D(z)=\log c`$,
since zero belongs to $`D`$. This is the capacity normalization needed
for the factor $`z^N`$; ordinary angular averaging on the varying contour
would not supply it.

Average the boundary comparison against $`\mu_D`$ and subtract
$`(N+d)\log c`$. The $`N\log c`$ contribution from $`z^N`$ cancels,
and the Green-function bounds yield

```math
\begin{aligned}
m(P_N)
&\ge\sum_{P_N(\beta)=0}g_D(\beta)
\\ &\ge\sum_{f(\alpha)=0}g_D(\alpha)+\log(1-e^{-5})
\\ &\ge m(f)-2kt+\log(1-e^{-5}).
\end{aligned}
```

Only the $`k`$ exterior roots incur loss; all other roots have zero
Green function and zero logarithmic Mahler contribution. Finally
$`2kt=1/12`$ and $`e^5>128`$ (the partial sum through degree seven
already equals $`2701/21`$), so

```math
-\log(1-e^{-5})
\le\frac{e^{-5}}{1-e^{-5}}\lt\frac1{127}.
```

The total loss is strictly below $`1/12+1/127=139/1524`$, proving
the theorem.

## Removing the modulus restriction

The preceding contour construction only used the spacing of the exterior
arguments, not an upper bound on their moduli. The latter entered through
the estimate for each root's contribution. Maximizing that contribution
over the radial coordinate removes the restriction.

**Radial maximization lemma.** For $`u,v>0`$ and
$`0\lt\Delta\le\pi`$, the function $`\ell`$ defined above satisfies

```math
\ell(u,v,\Delta)\le
\begin{cases}
\mathop{\rm arsinh}(\sinh u/\sin\Delta),
&0\lt\Delta\le\pi/2,
\\u,&\pi/2\le\Delta\le\pi.
\end{cases}
```

**Proof.** Write $`c=\cos\Delta`$. The same logarithmic ratio is

```math
\ell=\mathop{\rm artanh} a(v),
\qquad
a(v)=\frac{\sinh u\sinh v}{\cosh u\cosh v-c}.
```

Here $`0\lt a(v)\lt1`$. The sign of its derivative is the sign of
$`\cosh u-c\cosh v`$. When $`c\le0`$, it increases to
$`\tanh u`$, proving the second bound. When $`c>0`$, its maximum
occurs at $`\cosh v=\cosh u/c`$ and equals

```math
\frac{\sinh u}{\sqrt{\sinh^2u+\sin^2\Delta}}.
```

Applying $`\mathop{\rm artanh}`$ gives the first bound. At
$`\Delta=\pi/2`$ the two expressions agree.

**Angular-spacing theorem.** Let $`f`$ be monic, with $`k\ge1`$
exterior roots counted with multiplicity and pairwise circular argument
distances at least $`1/k`$. No upper bound is imposed on their moduli.
For $`|\varepsilon|\le1`$ and an integer

```math
N\ge k(200+10H_{k-1}),
```

we have

```math
m(z^Nf+\varepsilon f^\#)>m(f)-\frac{139}{1524}.
```

In particular, $`N\ge k(210+10\log k)`$ is sufficient.

**Proof.** Keep $`t=1/(24k)`$, $`\delta=1/k`$, and exactly the same
bumps. We first show that a root nearest in angle contributes less than
three, uniformly in its radial coordinate $`v`$.

If its angular distance is below $`t/2`$, no other bump is present.
For a marked root $`u=2t`$ and $`v\in[t/2,3t/2]`$, so the radial
bound already proved in the [initial estimate](README.md) gives

```math
e^\ell\le e^u\frac{u+v}{|u-v|}\le7e^{2t}
\le7e^{1/12}\lt\frac{84}{11}\lt8\lt e^3.
```

For an unmarked root $`u=t`$ and
$`v\notin[t/2,3t/2]`$, the same rational factor is at most five,
which gives an even smaller bound. If the angular distance is at least
$`t/2`$ but at most $`\pi/2`$, use $`\sinh u\le3u/2\le3t`$ and
$`\sin\Delta\ge2\Delta/\pi\ge t/\pi`$ in the radial maximization
lemma. This gives

```math
\ell\le\mathop{\rm arsinh}(3\pi)\lt3.
```

Indeed $`\sinh3>3\pi`$. If the angle is at least $`\pi/2`$,
the bound $`\ell\le u\le2t\lt3`$ suffices.

All numerical inequalities here have elementary strict bounds:
$`e^{1/12}\lt12/11`$ follows by comparing its series with a geometric
series; it also implies $`\cosh u\lt3/2`$ for $`u\le1/12`$ and
hence $`\sinh u\le3u/2`$. The series for $`\sinh3`$ through degree
seven exceeds $`66/7>3\pi`$, using $`\pi\lt22/7`$.

For every other root the radial maximization lemma gives

```math
\ell(u,v,\Delta)\le 2t+\frac{3\pi t}{2\Delta}.
```

For angles below $`\pi/2`$, this follows from
$`\mathop{\rm arsinh} x\le x`$ and the sine bound; for larger
angles the first term already suffices. Ordered angular distances obey
the same bound $`\Delta_{(j)}\ge(j-1)\delta/2`$ as before. Therefore

```math
\sum_{j=1}^k\ell_j
\lt3+2(k-1)t+\frac{3\pi t}{\delta}H_{k-1}
\le\frac{37}{12}+\frac\pi8H_{k-1}.
```

The shift hypothesis makes this strictly less than $`Nt-5`$, because

```math
\frac{200+10H}{24}
-\left(5+\frac{37}{12}+\frac\pi8H\right)
=\frac14+\frac{10-3\pi}{24}H>0
\qquad(H\ge0).
```

Thus the reciprocal perturbation again has modulus less than $`e^{-5}`$
on the entire contour. The equilibrium-measure argument is unchanged
and gives the same loss $`139/1524`$. Finally,
$`H_{k-1}\le1+\log k`$ gives the simpler sufficient shift.

## An arithmetic consequence

**Corollary.** Suppose $`f\in\mathbb Z[z]`$ is monic, $`f(0)\ne0`$,
its exterior roots satisfy the theorem's two geometric hypotheses, and
$`f`$ has a nonreciprocal irreducible factor. For $`N\ge500k`$,

```math
M(z^Nf\pm f^*)>\frac65.
```

The same conclusion holds without a modulus bound if the exterior
arguments have separation at least $`1/k`$ and
$`N\ge k(200+10H_{k-1})`$.

Indeed, Smyth's theorem gives $`M(f)\ge\theta_0`$, where
$`\theta_0`$ is the real root greater than one of $`x^3-x-1`$.
All remaining integer factors have Mahler measure at least one.
[Smyth, 1971](https://doi.org/10.1112/blms/3.2.169).
Evaluating this cubic at $`331/250`$ gives a negative value, so
$`\theta_0>331/250`$. The analytic theorem and $`e^{-x}>1-x`$ imply

```math
M(P_N)
>\frac{331}{250}\left(1-\frac{139}{1524}\right)
=\frac{458435}{381000}>\frac65.
```

The factor hypothesis follows whenever $`f^*\ne\pm f`$. It also follows
if $`P_N`$ itself is irreducible: if every irreducible factor of $`f`$
were reciprocal up to sign, then $`f^*=\pm f`$ and $`P_N`$ would factor
as $`f`$ times $`z^N+1`$ or $`z^N-1`$. The direct seed hypothesis is useful
even when $`P_N`$ has cyclotomic factors; irreducibility of $`P_N`$ is
not needed for the displayed bound.

The earlier theorem applies without the geometric hypotheses at shift
$`N\ge257k^2`$ and gives $`M(P_N)>1.188`$. The present result gives a
stronger numerical gap with a smaller shift threshold for $`k\ge2`$,
under the stated additional hypotheses. It does not provide those
hypotheses, or any substitute for them, in the unrestricted problem.

## An explicit infinite seed family

The hypotheses can be proved uniformly for the trinomials
$`f_d(z)=z^d-z-1`$, $`d\ge3`$. Their exterior-root count is

```math
k_d=1+2\left\lfloor\frac{2d-1}{6}\right\rfloor.
```

**Lemma.** Every exterior root of $`f_d`$ has
$`\log|\alpha|\lt1/k_d`$, and the arguments of distinct exterior
roots have circular distance greater than $`1/k_d`$.

**Proof.** Write $`\alpha=re^{i\phi}`$ with $`r\ge1`$ and
$`0\le\phi\le\pi`$. The modulus equation is

```math
\cos\phi=\frac{r^{2d-1}-r-r^{-1}}2.
```

The right-hand side is strictly increasing for $`r\ge1`$, starting
at $`-1/2`$. Thus the possible exterior roots have
$`0\le\phi\lt2\pi/3`$. For every $`\phi\in[0,2\pi/3]`$ the
modulus equation determines exactly one $`r=r(\phi)\ge1`$, decreasing
from the positive real root of $`r^d=r+1`$ to one. It satisfies
$`r\lt3/2`$, since $`(3/2)^d>1+3/2`$ for $`d\ge3`$.

Let $`\psi(\phi)=\arg(1+r(\phi)e^{i\phi})`$, continuously chosen
with $`\psi(0)=0`$. Differentiation of the modulus equation gives

```math
D=d r^{2d-1}-r-\cos\phi>0,
\qquad
\psi'(\phi)=\frac{(d-1)r+d\cos\phi}{D}.
```

The numerator is positive, because it is at least $`d/2-1>0`$.
Using $`r^{2d}=r^2+2r\cos\phi+1`$, the difference between the
denominator and numerator is

```math
\frac d r+(d-1)\cos\phi
>\frac{2d}3-\frac{d-1}2>0.
```

Therefore $`0\lt\psi'\lt1`$. The root equation is exactly
$`h(\phi):=d\phi-\psi(\phi)\in2\pi\mathbb Z`$, and

```math
d-1\lt h'(\phi)\lt d,
\qquad h(0)=0,
\qquad h(2\pi/3)=\frac{(2d-1)\pi}{3}.
```

The last value is not a multiple of $`2\pi`$. This also excludes unit
roots, since a unit root could only have argument $`\pm2\pi/3`$.
There is one positive real exterior root and exactly
$`\lfloor(2d-1)/6\rfloor`$ in the upper half-plane, with their
conjugates below. All roots found are simple, as $`h'>0`$; a multiple
root would also contradict $`d\alpha^{d-1}=1`$ when $`|\alpha|>1`$.
This proves the formula for $`k_d`$.

Successive exterior arguments in $`(-2\pi/3,2\pi/3)`$ differ by
more than $`2\pi/d`$, by $`h'\lt d`$. The remaining circular gap is
greater than $`2\pi/3\ge2\pi/d`$. Since $`k_d\ge d/3`$, these
gaps are greater than $`1/k_d`$.

Finally $`r^d=|1+\alpha|\le1+r`$ gives
$`\log r\lt\log2/(d-1)`$. The product of the root moduli is one,
so the existence of an exterior root implies $`k_d\le d-1`$.
Hence $`\log r\lt1/(d-1)\le1/k_d`$, as required.

These trinomials are not reciprocal up to sign. The corollary therefore
gives, for every $`d\ge3`$ and $`N\ge500k_d`$,

```math
M\bigl(z^N(z^d-z-1)\pm(1-z^{d-1}-z^d)\bigr)>\frac65.
```

In particular $`N\ge500d`$ suffices. The conclusion is uniform while
both the seed degree and the resulting polynomial degree vary. No
irreducibility assertion about these resulting polynomials is needed.

## Reproduction and review scope

**Independent agent review, November 29, 2026.** The angular-spacing
extension was independently checked for the derivative and maximum in
the radial lemma, both nearest-root cases including arbitrarily large
moduli, the ordered angular-distance bound, the strict shift margin,
and the unchanged equilibrium-measure normalization and loss. The
review found no mathematical correction to make, and its separate run
of the exact checker passed. This is an independent mathematical review
of the stated restricted theorem, not formal verification or a resolution
of the unrestricted conjecture.

The [exact checker](verify_linear_shift_contours.py) verifies all rational
constants, including those in the angular-spacing extension, and the
strict exponential-series certificates. It also checks
the displayed exterior-root count for $`3\le d\le40`$ independently by
exact inertia of the Schur–Cohn form; the general family proof above is
analytic and does not rely on those finite checks.
[Dym–Young, introduction and Theorem 1.1](https://doi.org/10.1017/S0013091500004806).

```sh
python3 research/lehmer-mahler-measure/verify_linear_shift_contours.py
```

The finite checker does not certify the potential-theory theorem or the
continuum of contour inequalities by enumeration. Their proofs and
normalizations are given above. The unrestricted Mahler gap remains open
in this work.
