# Removing root separation by arithmetic logarithmic energy

**Scope, November 29, 2026.** This is a partial result toward the Mahler
measure gap, for Salem–Boyd polynomials with a sufficiently large shift.
The theorem below removes the angular-spacing and modulus assumptions
from the [contour estimate](linear-shift-contours.md). It also permits
repeated roots and places no upper bound on the seed's Mahler measure.
Its shift depends on the degree as well as the exterior-root count.
It does not establish that arbitrary reciprocal polynomials have such
a separated representation, and does not resolve Lehmer's conjecture.

The arithmetic input is the nonvanishing of integer discriminants and
resultants. Circle regularization and logarithmic-energy estimates are
standard tools in quantitative equidistribution; see
[Pritsker, *Distribution of Algebraic Numbers*, Theorem 4.2 and its proof](https://math.okstate.edu/people/igor/DistrAlgNum.pdf).
The use here is a one-sided test by the two logarithmic poles exchanged
by inversion in the unit circle. It bounds the entire reciprocal
quotient, including all conjugates, without selecting separated roots.
[Smyth's nonreciprocal bound](https://doi.org/10.1112/blms/3.2.169)
supplies the uniform arithmetic gap and controls repeated factors.
These dependencies are not new claims. No priority claim is made for
the quantitative consequence proved here.

## Statement

For a monic polynomial $`f`$ of degree $`d`$, write
$`f^\#(z)=z^d\overline{f(1/\bar z)}`$ and $`m(f)=\log M(f)`$.
For real coefficients, $`f^\#=f^*`$ is the ordinary reciprocal.
An irreducible integer factor is called reciprocal when its reciprocal
is a scalar multiple of itself.

**Theorem.** Let $`f\in\mathbb Z[z]`$ be monic, with
$`f(0)\ne0`$, degree $`d`$, and $`k`$ roots outside the closed
unit disk, counted with multiplicity. Suppose $`f`$ has a
nonreciprocal irreducible factor. For every integer

```math
N\ge480k\sqrt d\,\log(28d)
```

and every $`\varepsilon\in\mathbb C`$ with
$`|\varepsilon|\le1`$, the monic polynomial
$`P_N=z^Nf+\varepsilon f^\#`$ satisfies

```math
m(P_N)>\frac{11}{12}m(f)-\frac1{127}>\frac15,
\qquad M(P_N)>\frac65.
```

There is no hypothesis about the arguments, simplicity, or moduli of
the exterior roots. In particular, the conclusion applies if
$`P_N=z^Nf\pm f^*`$ is irreducible and noncyclotomic: irreducibility
excludes a reciprocal seed, and hence ensures the required factor.

When $`d`$ and $`k`$ are comparable, the threshold is
$`O(k^{3/2}\log k)`$, improving the earlier unrestricted
$`O(k^2)`$ threshold. The earlier estimate can be better when the
seed degree is large relative to $`k`$. This is a change of hypothesis
and asymptotic range, rather than a claim that one estimate dominates
the other for every seed.

## 1. Weighted root energy

Let $`f=\prod_i q_i^{a_i}`$, where the $`q_i`$ are distinct monic
irreducible integer polynomials. Write $`b_\alpha=a_i`$ for the
multiplicity of a root $`\alpha`$ of $`q_i`$, and put

```math
B=\sum_{\alpha\ {m distinct}}b_\alpha^2
  =\sum_i a_i^2\deg q_i,
\qquad q=\max_i a_i.
```

Thus $`B\le qd`$. For $`0\lt\rho\lt1`$, let $`\sigma_{a,\rho}`$
be uniform probability measure on the circle of radius $`\rho`$
centered at $`a`$, and define

```math
\nu_\rho=\frac1d\sum_\alpha b_\alpha\sigma_{\alpha,\rho},
\qquad \mu=\sigma_{0,1},\qquad \tau=\nu_\rho-\mu.
```

Use the logarithmic-energy convention

```math
I(\lambda)=\iint\log\frac1{|z-w|}\,d\lambda(z)d\lambda(w).
```

The signed measure $`\tau`$ has total mass zero and finite energy.
The standard energy–Dirichlet identity makes its energy nonnegative.
We claim the following upper bound:

```math
I(\tau)\le
\frac{B}{d^2}\log\frac1\rho+\frac{2m(f)}d+2\rho
\le\frac{q\log(1/\rho)+2m(f)}d+2\rho.
```

For completeness, the arithmetic part does not require the whole
polynomial to be squarefree. The distinct-root sum satisfies

```math
\begin{aligned}
\sum_{\alpha\ne\beta}b_\alpha b_\beta\log|\alpha-\beta|
&=\sum_i a_i^2\log|\mathop{\rm disc}(q_i)|
\\ &\quad+2\sum_{i\lt j}a_i a_j\log|\mathop{\rm Res}(q_i,q_j)|
\ge0.
\end{aligned}
```

Every discriminant and resultant here is a nonzero integer. Averaging
$`\log|z-w|`$ over the two root circles can only increase it, by
subharmonicity, while a circle's self-energy is $`\log(1/\rho)`$.
Consequently $`I(\nu_\rho)\le B\log(1/\rho)/d^2`$.
Also $`I(\mu)=0`$ and

```math
-I(\nu_\rho,\mu)
=\int\log^+|w|\,d\nu_\rho(w)
\le\frac{m(f)}d+\rho.
```

The last inequality follows from
$`\log^+|\alpha+\rho e^{i\theta}|
\le\log^+|\alpha|+\log(1+\rho)
\le\log^+|\alpha|+\rho`$.
Expanding $`I(\nu_\rho-\mu)`$ proves the claim.

## 2. A regularized inversion pair

Fix $`z`$ with $`r=|z|>1`$ and put $`z^\dagger=1/\bar z`$.
The contribution of a root $`\alpha`$ to the reciprocal quotient is

```math
\psi_z(\alpha)
=\log r+\log|\alpha-z^\dagger|-\log|\alpha-z|
=\log\frac{|1-\bar\alpha z|}{|z-\alpha|}.
```

For exterior roots this is the positive Green kernel of the exterior
unit disk. Equivalently it is minus the logarithm of the
pseudohyperbolic distance obtained by mapping that disk to the unit
disk by inversion. Interior roots give nonpositive contributions.
We keep all of them in the argument.

Replace each logarithm by its circle-regularized version:

```math
\psi_{z,\rho}(w)
=\log r+\log\max(|w-z^\dagger|,\rho)
              -\log\max(|w-z|,\rho).
```

Assume that the two pole circles are disjoint, that neither meets
the unit circle, and that
$`|z-\alpha|\ge2\rho`$ for every root of $`f`$.
Then $`\psi_{z,\rho}=0`$ on the unit circle. The negative logarithm
has an unchanged mean on each root circle: its pole lies outside
that circle and its truncation is inactive there. The positive
logarithm is subharmonic, so truncating and averaging it can only
increase its value at the center. Therefore

```math
\log\left|\frac{f^\#(z)}{f(z)}\right|
\le d\int\psi_{z,\rho}\,d\nu_\rho
=d\int\psi_{z,\rho}\,d\tau.
```

If $`f^\#(z)=0`$, the left side is $`-\infty`$ and the inequality
is immediate. The point of this one-sided comparison is that no
Lipschitz approximation error proportional to $`1/\rho`$ is needed.

Up to its constant term, $`\psi_{z,\rho}`$ is the logarithmic
potential of the zero-mass measure
$`\eta=\sigma_{z,\rho}-\sigma_{z^\dagger,\rho}`$.
Writing $`D=|z-z^\dagger|=r-r^{-1}`$, its energy is exactly

```math
I(\eta)=2\log(D/\rho).
```

Indeed, its two self-energies are $`\log(1/\rho)`$, and the
cross-energy of the disjoint circles is $`-\log D`$. The
energy–Dirichlet identity and Cauchy–Schwarz give

```math
\left|\int\psi_{z,\rho}\,d\tau\right|
\le\sqrt{I(\eta)I(\tau)}.
```

These identities apply directly to the finite sums of circle measures
used here. Their potentials are continuous with square-integrable
gradients; the zero total masses remove the logarithmic term at
infinity. Green's identity gives
$`I(\lambda)=(2\pi)^{-1}\int_{\mathbb C}|\nabla U^\lambda|^2`$
and its bilinear version, with no boundary term at infinity.

Combining the preceding inequalities yields the uniform local estimate

```math
\log\left|\frac{f^\#(z)}{f(z)}\right|
\le
\sqrt{2d\left(q\log(1/\rho)+2m(f)+2d\rho\right)
               \log(D/\rho)}.
```

## 3. A circle that avoids every root

First suppose that every irreducible factor of $`f`$ is
nonreciprocal, and abbreviate $`m=m(f)`$.
Smyth's theorem gives $`M(q_i)\ge\theta_0`$, where
$`\theta_0`$ is the positive root of $`x^3-x-1`$. We will use

```math
\log\theta_0>\frac14,
\qquad m>\frac14,
\qquad q<4m.
```

The last inequality follows from $`a_i\log\theta_0\le m`$.
For the elementary numerical bound, $`\theta_0>13/10`$ and
$`(13/10)^4>11/4>e`$ suffice.

Consider first $`m\le k`$. Set

```math
t=\frac{m}{24k},\qquad
Q=\max(k^2,md),\qquad
\rho=\frac{m}{192Q},\qquad
L=\log(28d).
```

Then $`t\le1/24`$,
$`\rho\le t/(8k)`$, and $`\rho\le1/(192d)`$.
The interval $`[e^t,e^{2t}]`$ has length greater than $`t`$.
Exclude from it the open interval of radius $`2\rho`$ around
the modulus of every exterior root, counting repetitions if necessary.
Their combined length is at most $`4k\rho\le t/2`$.
There is consequently a radius $`r=e^u`$, $`t\le u\le2t`$,
for which every exterior root has distance at least $`2\rho`$
from the entire circle $`|z|=r`$. Interior and unit-modulus roots
are still farther away, since $`r-1>t`$.

The pole circles in the previous section are disjoint and avoid
the unit circle: $`D=2\sinh u\ge2t>2\rho`$, and
$`1-r^{-1}\ge t/(1+t)>\rho`$.
Also, using $`\sinh u\le3u/2`$ for $`u\le1/12`$,

```math
D\le3u\le6t=\frac{m}{4k}.
```

The following bounds now hold uniformly on this whole circle:

```math
\begin{gathered}
Q\le d^2,\qquad
\log(1/\rho)\le\log(768d^2)\lt2L,
\qquad 2d\rho\le\frac1{96}\lt\frac{m}{24},
\\ \frac{D}{\rho}\le\frac{48Q}{k}\le48d,
\qquad \log(D/\rho)\lt2L,
\qquad L>3.
\end{gathered}
```

Here $`Q/k=\max(k,md/k)\le d`$ uses $`m\le k\le d`$.
The energy estimate therefore gives

```math
\begin{aligned}
\log|f^\#(z)/f(z)|
&\le\sqrt{2d\left(q\log(1/\rho)+2m+2d\rho\right)
                        \log(D/\rho)}
\\ &\lt6\sqrt{dm}\,L=:K.
\end{aligned}
```

To check the constant, the first parenthesis is less than
$`m(8L+2+1/24)\lt9mL`$, and the second logarithm is less
than $`2L`$.

If $`N\ge480k\sqrt d\,L`$, then

```math
Nt\ge20m\sqrt d\,L>K+5.
```

Indeed, for $`x=\sqrt m>1/2`$,

```math
20m-6\sqrt m-2=(2x-1)(10x+2)>0,
```

so $`Nt-K>2\sqrt d\,L>6`$. In particular,

```math
\left|\frac{\varepsilon f^\#(z)}{z^Nf(z)}\right|\lt e^{-5}
\qquad(|z|=r).
```

Jensen's formula on this circle, with the leading-degree contribution
subtracted, now gives

```math
\begin{aligned}
m(P_N)
&\ge m(f)-ku+\log(1-e^{-5})
\\ &>m-2kt-\frac1{127}
=\frac{11}{12}m-\frac1{127}.
\end{aligned}
```

The error bound follows from $`e^5>128`$ and
$`-\log(1-x)\le x/(1-x)`$ for $`0\lt x\lt1`$.

If instead $`m>k`$, no energy estimate is needed. Apply the
[earlier circle theorem](README.md) with $`t=1/24`$ and
$`s=5`$. Its hypothesis is $`N\ge97k+120`$, which follows
from the present threshold because $`k\ge1`$ and $`L>3`$.
It gives

```math
m(P_N)>m-\frac{k}{12}-\frac1{127}
>\frac{11}{12}m-\frac1{127}.
```

This proves the desired relative estimate whenever all irreducible
factors of the seed are nonreciprocal.

## 4. Removing reciprocal factors and concluding

Factor the original seed as $`f=hg`$, where $`h`$ is the product
of its reciprocal irreducible factors, with their full multiplicities.
A monic integer reciprocal polynomial has constant term $`\pm1`$,
as comparison of its leading and constant coefficients shows. Thus
$`h^*=\sigma h`$, $`\sigma\in\{1,-1\}`$. Every irreducible
factor of $`g`$ is nonreciprocal, and the theorem's hypothesis ensures
that $`g`$ is nonconstant. There is no need to remove pairs of
nonreciprocal factors whose product happens to be reciprocal.

The factorization is compatible with the construction:

```math
P_N=h\big(z^Ng+\varepsilon\sigma g^*\big).
```

The degree and exterior-root count of $`g`$ are at most $`d,k`$.
The prescribed shift therefore satisfies the threshold already proved
for $`g`$. Multiplicativity of Mahler measure and $`m(h)\ge0`$ give

```math
\begin{aligned}
m(P_N)
&>m(h)+\frac{11}{12}m(g)-\frac1{127}
\\ &\ge\frac{11}{12}m(f)-\frac1{127}.
\end{aligned}
```

The original seed has a nonreciprocal factor, hence
$`m(f)>1/4`$. Finally

```math
\frac{11}{12}m(f)-\frac1{127}
>\frac{11}{48}-\frac1{127}
=\frac{1349}{6096}>\frac15.
```

Since $`e^{1/5}>1+1/5=6/5`$, the theorem follows.

## Verification and remaining scope

The argument is analytic; no finite sample of polynomials stands in
for its universal quantifiers. The
[exact arithmetic replay](verify_arithmetic_energy_shifts.py) checks the
elementary exponential, multiplicity and shift constants used above.
It is not a formalization of logarithmic potential theory.

The bounded source check on November 29, 2026 covered classical
[Salem–Boyd convergence](https://www.math.fsu.edu/~hironaka/papers/SalemBoyd.pdf),
Pritsker's quantitative-energy argument cited above, and searches for
quantitative Salem–Boyd estimates using discriminants. It did not locate
the displayed shift estimate. This is not an exhaustive priority review.

The new arithmetic control is automatic for the integer seeds in the
theorem. The outstanding restriction is the large shift in the
Salem–Boyd representation. The present argument does not show that
every small-measure irreducible reciprocal polynomial has such a
representation, so the general Mahler gap remains open.

**Independent review, November 29, 2026.** The five-flow research agent
read the full argument and independently checked the weighted
discriminant/resultant identity, overlapping root-circle regularization,
zero-mass energy normalization, one-sided dipole comparison, uniform
radius clearance, adaptive shift, large-measure branch, and
reciprocal-factor reduction. No mathematical correction was found; the
exact scalar replay also passed. The coordinating agent separately
completed a full mathematical review of the energy argument, one-sided
test, constants, Jensen step, large-measure branch and reciprocal-factor
reduction, also without corrections. There is no Lean verification or
external referee report.
