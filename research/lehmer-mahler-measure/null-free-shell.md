# Exact Gaussian-shell interpolation and dual quadratic filters

This supporting argument applies to every reciprocal signature.
It constructs a Schwartz interpolant whose wave operator has the
values of a positive Gaussian count at the exact integral norm level.
The resulting Fourier transform vanishes on the entire dual null cone.
More generally, the same construction deletes any prescribed finite
collection of dual norm levels while retaining the same lattice count.
This is an exact interpolation identity: Fourier mass is redistributed,
and no quantitative gain or upper bound for the remaining sum follows
from the deletion alone. A
[continuous level-volume bound](#6-a-uniform-continuum-level-volume-in-every-signature)
uses Odlyzko's classical discriminant estimate; comparison with the
discrete count remains open.

## 1. The norm shell and a selector with prescribed jets

Let $`P`$ be monic, irreducible and reciprocal of degree
$`n=2d\ge4`$, with $`M(P)>1`$. Use the integral trace lattice
$`O_E`$, $`Q_E=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(x\iota x)`$,
and signature $`(p,q)`$ from the
[existing dynamics construction](cartan-dynamics-interface.md#exact-determinant-and-shortest-vector-thickness).
Thus $`p+q=2d`$, $`p\ge d`$ and $`q\ge1`$. At a frame
identify the real quadratic space with

```math
 Q(x)=|x_+|^2-|x_-|^2,
 \qquad \Box=\Delta_{x_+}-\Delta_{x_-}.
 \tag{Z1}
```

The lattice in these coordinates is denoted by $`\Lambda`$;
$`Q(\Lambda)\subset\mathbb Z`$. Its Euclidean covolume is
$`c_Z=\sqrt{|\mathop{\mathrm{disc}}E|}/2^d`$.

Put

```math
 \psi_d(z)=e^{-2d|z|^2}\qquad(z\in\mathbb R^q).
 \tag{Z2}
```

Choose a nonnegative even bump $`\phi\in C_c^\infty(-1/2,1/2)`$
which equals one near zero, and set

```math
 \eta(u)=\frac{u^2\phi(u)}{8d}.
 \quad
 \eta(0)=\eta'(0)=0,\qquad\eta''(0)=\frac1{4d}.
 \tag{Z3}
```

Every derivative of $`\eta`$ vanishes at each nonzero integer.
The selector itself vanishes at zero; its second derivative supplies
the prescribed lattice values after applying the wave operator.

## 2. Orthogonal root averaging and the exact lattice values

Let $`u_s\in O(Q)`$ be one of the long- or short-root polynomial
one-parameter groups used in the
[existing one-root comparison](one-root-gaussian-comparison.md#1-an-embedding-adapted-root), and
let $`s\sim N(0,1/d)`$. More generally, this part works for any
finite-dimensional nondegenerate Gaussian parameter and polynomial
orthogonal unipotent family. Write $`\pi_-`$ for the negative
projection and define

```math
 J(x)=\eta(Q(x)-d)\,
       \mathbb E_s \psi_d(\pi_-u_s^{-1}x),
 \qquad K(x)=\Box J(x).
 \tag{Z4}
```

Both functions are Schwartz. Here is a direct justification of the
only tail issue. On the norm selector's support, $`Q(x)`$ is bounded
and
$`|u_s^{-1}x|^2=Q(x)+2|\pi_-u_s^{-1}x|^2`$.
If $`\|u_s\|\le C(1+|s|)^k`$, split the parameter integral at
$`|s|=|x|^{1/(2k)}`$ for $`|x|`$ large. In the first region the
negative projection has length at least a constant times
$`|x|^{1/2}`$, so the Gaussian in (Z2) gives rapid decay. The complementary
Gaussian parameter tail is also rapidly decreasing. Every derivative
adds only polynomial factors in $`x,s`$, which are absorbed by
these estimates. The same reasoning gives locally uniform bounds
as the frame varies in a compact set.

For any smooth $`F`$, the exact product rule is

```math
 \Box[\eta(Q-d)F]
  =\eta\Box F+4\eta'\mathcal EF
                 +(4Q\eta''+2n\eta')F,
 \qquad \mathcal E=\sum_i x_i\partial_{x_i}.
 \tag{Z5}
```

At $`Q=d`$, every term involving $`\eta`$ or $`\eta'`$
vanishes, and $`4d\eta''(0)=1`$. Consequently (Z5) gives
exactly

```math
 K(x)=\mathbb E_s e^{-2d|\pi_-u_s^{-1}x|^2}.
 \tag{Z6}
```

At every other integer value of $`Q`$, all selector derivatives
vanish. Consequently

```math
 \mathcal C_d(\Lambda)
 :=\frac12\sum_{\substack{x\in\Lambda\\Q(x)=d}}
                  \mathbb E_s e^{-2d|\pi_-u_s^{-1}x|^2}
  =\frac12\sum_{x\in\Lambda}K(x)\ge0.
 \tag{Z7}
```

This includes every entering integral normal, and is finite for each
lattice and locally uniformly over frames. It is an exact lattice
identity; $`K`$ need not be nonnegative away from the integral norm
levels.

It also majorizes the
[original narrow-shell count](cartan-dynamics-interface.md#the-globally-defined-shell-test)
for the same root operator. Indeed, for the spherical tail $`H_p(u)`$,

```math
 H_p(u)\le(1-u^2)^{(p-1)/2}
          \le e^{-(p-1)u^2/2}\qquad(0\le u\le1).
```

The first inequality follows by comparing derivatives: the derivative
of their difference changes sign once, and the difference is zero at
both endpoints. On the narrow kernel's support $`0\le R\le1/8`$,
$`u^2=(8d+1)R/(d+R)\ge8R`$ and
$`4(p-1)\ge2d`$. Thus the narrow kernel is at most
$`e^{-2dR}`$; it is zero outside that support.

## 3. The exact dual-cone deletion

Use Euclidean Fourier convention $`e^{-2\pi i\langle x,\xi\rangle}`$.
Since $`J`$ is Schwartz,

```math
 \widehat K(\xi)=-4\pi^2Q(\xi)\widehat J(\xi).
 \tag{Z8}
```

Poisson summation is therefore the absolutely convergent identity

```math
 \mathcal C_d(\Lambda)
   =-\frac{2\pi^2}{c_Z}
       \sum_{\substack{\xi\in\Lambda^\#\\Q(\xi)\ne0}}
                      Q(\xi)\widehat J(\xi).
 \tag{Z9}
```

Every null frequency vanishes individually, including $`\xi=0`$.
No interchange of a merely conditionally convergent dual sum and a
parameter integral is used. Remaining terms can have either sign.

## 4. The retained full-signature unit lower bound

Use exactly the embedding-adapted one-root operator from the reviewed
comparison: a long root when $`q\ge2`$, and a short root with a
compact positive coordinate when $`q=1`$. Use the actual compact
[holonomy average](cartan-dynamics-interface.md#an-invariant-measure-retaining-compact-holonomy)
$`\mu`$, the
[logarithmic velocity](relative-unit-logarithms.md#velocity-normalization-and-the-prime-root-test)
$`\nu`$, the
relative torsion order $`\omega`$, and the primitive relative-unit
line period $`L_*`$. The original length is $`L=\log M(P)`$,
with $`L/L_*`$ a positive integer.

Let $`p_0=\mathbb P(|N(0,1)|\le1/32)>0`$. The reviewed
[embedding-block estimate](one-root-gaussian-comparison.md#2-a-uniform-surviving-window-for-each-primitive-translate)
gives, for each primitive-line relative unit,

```math
 |\Delta|\le\frac1{32\sqrt d\,\nu},\qquad
 |s|\le\frac1{32\sqrt d}
 \quad\Longrightarrow\quad
 |\pi_-u_s^{-1}x|^2\le\frac1{64d}.
 \tag{Z10}
```

This is uniform in its compact embedding phases and in the actual
holonomy closure; arbitrary rotations mixing all embedding blocks
are not required. On this window (Z6) is at least
$`p_0e^{-1/32}`$.

Retain the oriented factor $`1/2`$, all $`\omega`$ torsion
translates, and every primitive-unit window, including overlapping
ones. Integrating over the original $`\varepsilon L`$ period,
$`\varepsilon\in\{1,2\}`$, counts a total window length
$`2/(32\sqrt d\,\nu L_*)`$ after division by that period.
Hence

```math
 \mu(\mathcal C_d)
   \ge\frac{\omega p_0e^{-1/32}}
               {32\sqrt d\,\nu L_*},
 \qquad
 \frac{\sqrt d\,\nu}{\omega}\mu(\mathcal C_d)
   \ge\frac{p_0e^{-1/32}}{32L_*}
   \ge\frac{p_0e^{-1/32}}{32\log M(P)}.
 \tag{Z11}
```

No small-measure threshold or transverse-exclusion hypothesis is used
for this lower bound. A uniform upper bound for the normalized positive
count, equivalently for the exact signed nonnull sum (Z9), remains
unproved. The construction applies to every reciprocal signature and
removes a specified Fourier sector, not the remaining Lehmer problem.

## 5. Finite polynomial filters do not supply a tail estimate

The construction is not specific to the null cone. Let $`A(T)`$ be
any monic real polynomial of degree $`m\ge1`$, and put

```math
 \eta_m(u)=\frac{u^{2m}\phi(u)}{(4d)^m(2m)!},
 \qquad
 J_m(x)=\eta_m(Q(x)-d)\,
             \mathbb E_s\psi_d(\pi_-u_s^{-1}x).
 \tag{Z12}
```

Every derivative of $`\eta_m`$ of order less than $`2m`$
vanishes at zero. In $`\Box^m J_m`$, the only surviving term
on $`Q=d`$ is
$`(4d)^m\eta_m^{(2m)}(0)\mathbb E_s\psi_d`$.
This follows by iterating (Z5): obtaining the maximal $`2m`$
derivatives on the selector requires taking $`4Q\eta''`$ at
every step; differentiating any other factor lowers that order.
Every lower power of $`\Box`$ vanishes there. Thus

```math
 A(\Box)J_m(x)=
 \begin{cases}
 \mathbb E_s\psi_d(\pi_-u_s^{-1}x),&Q(x)=d,
 \\ 0,&Q(x)\in\mathbb Z\setminus\{d\},
 \end{cases}
 \qquad
 \widehat{A(\Box)J_m}(\xi)
       =A(-4\pi^2Q(\xi))\widehat J_m(\xi).
 \tag{Z13}
```

Choosing $`A(T)=\prod_j(T+4\pi^2r_j)`$ deletes any finite
prescribed collection of dual quadrics $`Q(\xi)=r_j`$.
All these identities retain exactly the same positive lattice count
(Z7). The interpolant and the other Fourier terms change, so a larger
zero set does not by itself improve an absolute remainder estimate.
The remaining task is to bound the full signed nonnull sum with its
actual interpolant and normalization.

## 6. A uniform continuum level-volume in every signature

There is a uniform bound for the continuous level-volume associated
with the Gaussian shell, using a classical unconditional discriminant
estimate. This is not a lattice-point estimate. In particular it is
not the zero-frequency term of (Z9), which has already been deleted.

Keep $`p+q=2d`$, $`p\ge d\ge2`$, $`q\ge1`$,
$`D=|\mathop{\mathrm{disc}}E|`$ and
$`c_Z=\sqrt D/2^d`$. For any probability law on real orthogonal
transformations $`u`$, define

```math
 \mathcal V_{p,q}(E)
 =\frac1{2c_Z}\int_{\mathbb R^{2d}}
       \delta(Q(x)-d)\,
             \mathbb E_u e^{-2d|\pi_-u^{-1}x|^2}\,dx.
 \tag{C1}
```

The delta notation denotes ordinary coarea measure
$`dS/|\nabla Q|`$ on $`Q=d`$. This level is smooth because
$`d>0`$. Orthogonal changes preserve $`Q`$ and have determinant
of absolute value one. Nonnegative Tonelli and the change of variables
$`x=uy`$ show that (C1) is independent of the probability law.
In particular no root variance or dynamical period occurs in it.

Put $`k=p/2`$ and $`j=q/2`$, so $`k+j=d`$ and
$`k\ge1`$. Polar coordinates in the positive and negative spaces
give the exact formula

```math
 \mathcal V_{p,q}(E)
 =\frac{(2\pi)^d}{2\sqrt D\,\Gamma(k)\Gamma(j)}
       \int_0^\infty(d+u)^{k-1}u^{j-1}e^{-2du}\,du.
 \tag{C2}
```

Indeed, integration over the positive radius using the delta function
contributes $`(d+s^2)^{k-1}/2`$. Substituting $`u=s^2`$
in the negative radius contributes another factor $`1/2`$.
The sphere areas are $`2\pi^k/\Gamma(k)`$ and
$`2\pi^j/\Gamma(j)`$; multiplying by the oriented factor
$`1/(2c_Z)`$ gives (C2).

Define

```math
 \beta=2d-\frac{k-1}{d}\ge2d-1.
```

Since $`k-1\ge0`$,
$`(d+u)^{k-1}\le d^{k-1}e^{(k-1)u/d}`$.
Gamma integration in (C2) therefore gives

```math
 \mathcal V_{p,q}(E)
 \le\frac{(2\pi)^d d^{k-1}}
           {2\sqrt D\,\Gamma(k)\beta^j}
 \le\frac{(2\pi e)^d}
           {2\sqrt D\,\sqrt{2\pi d}\,\beta^{q/2}}.
 \tag{C3}
```

For the last inequality use the usual Stirling lower bound
$`\Gamma(k)\ge\sqrt{2\pi}k^{k-1/2}e^{-k}`$ for
$`k\ge1`$, together with
$`k\log(d/k)\le d-k`$ and $`\sqrt k/d\le1/\sqrt d`$.
These prove
$`d^{k-1}/\Gamma(k)\le e^d/\sqrt{2\pi d}`$,
including the smallest case $`k=1`$.

[Odlyzko, *Lower bounds for discriminants of number fields II*,
Theorem 1, equation (5), printed page 210](https://www.jstage.jst.go.jp/article/tmj1949/29/2/29_2_209/_pdf)
proves unconditionally

```math
 D\ge58.6^{r_1}21.8^{2r_2}e^{f_2-70}
     \ge21.8^{2d}e^{-70},
 \tag{C4}
```

where $`r_1+2r_2=2d`$. In the cited theorem $`f_2`$ is a
positive linear combination of $`Z(\sigma),Z_j(\sigma)`$
at $`\sigma>1`$, all positive by the preceding prime-ideal
expansions. Thus the second inequality discards a nonnegative term;
it imposes no GRH assumption or degree threshold.

Set $`\rho=2\pi e/21.8<1`$. Combining (C3) and (C4),

```math
 \mathcal V_{p,q}(E)
   \le\frac{e^{35}\rho^d}
           {2\sqrt{2\pi d}\,\beta^{q/2}},
 \qquad
 \frac{\sqrt d\,\nu}{\omega}\mathcal V_{p,q}(E)
   \le\frac{e^{35}\rho^d}
           {2\sqrt{2\pi}\sqrt{2d-1}}
   \le\frac{e^{35}\rho^2}{2\sqrt{6\pi}}.
 \tag{C5}
```

Only $`\nu\le1`$ and $`\omega\ge1`$ are used in the
normalization. These are explicit field- and degree-independent upper
bounds for the continuum quantity. The displayed degree-dependent
bound even tends to zero exponentially, in every reciprocal signature.

The discrete count $`\mathcal C_d(\Lambda)`$ in (Z7) is not
bounded by (C1) by any argument here. Establishing such an arithmetic
comparison, or directly bounding the signed nonnull sum in (Z9), is
still necessary. The continuum scale is controlled; the lattice error
has not been estimated. In particular (C5) supplies no Mahler gap.

## 7. Local representation densities add only a polynomial factor

The continuous estimate can also absorb every finite-place density
factor for the physical integral norm-$`d`$ shell. This controls the
product of local densities. It does not identify that product with an
individual lattice count, a root-thickened orbit average, or an
invariant probability-space mean.

Keep $`n=2d\ge4`$, $`D=|\mathop{\mathrm{disc}}E|`$ and the
integral form $`Q(x)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(x\iota(x))`$
on $`O_E`$. Its integral polar form $`B`$ has determinant of
absolute value $`D`$, and $`Q(1)=d`$. For a rational prime $`\ell`$
define

```math
 \beta_\ell(d)=\lim_{s\to\infty}\ell^{-s(n-1)}
   \#\{x\in O_E/\ell^sO_E:Q(x)\equiv d\pmod{\ell^s}\}.
 \tag{LD1}
```

This is the representation-density normalization in
[(G2) of the genus coefficient note](genus-coefficient-bound.md#exact-positive-average-and-coefficient-normalization).
The local argument below proves existence directly and uses no
signature restriction or genus identity.

### Primes dividing the represented level

For any prime $`\ell`$, put $`k=v_\ell(2d)`$ and $`r=k+1`$.
Euler's identity is $`\sum_i x_i\partial_iQ(x)=2Q(x)`$.
If $`Q(x)\equiv d\pmod{\ell^s}`$ with $`s\ge2k+2`$,
the minimum gradient valuation is some $`j\le k`$. This valuation
is constant on the ball $`a+\ell^r\mathbb Z_\ell^n`$ containing
$x$: the gradient changes by $`\ell^rBz`$. The exact expansion is

```math
 Q(a+\ell^rz)-d
  =Q(a)-d+\ell^rB(a,z)+\ell^{2r}Q(z).
 \tag{LD2}
```

The ball contributes nothing unless $`Q(a)-d`$ is divisible by
$`\ell^{r+j}`$. Otherwise divide (LD2) by $`\ell^{r+j}`$.
The resulting integral polynomial has a linear part with a unit
coefficient and a quadratic part divisible by $`\ell`$. Fixing
the other coordinates, its unit-derivative coordinate is a bijection
of $`\mathbb Z_\ell`$ onto itself: modulo $`\ell`$ the map is
affine with unit slope, and every solution lifts uniquely at each
higher precision.

Give $`\mathbb Z_\ell^n`$ Haar mass one. For $`s\ge2k+2`$,
the contribution of this ball to
$`\ell^s\mathbb P(Q(x)\equiv d\pmod{\ell^s})`$ is exactly
$`\ell^{-rn}\ell^{r+j}=\ell^{-r(n-1)+j}`$ when the divisibility
condition holds, and zero otherwise. These finitely many contributions
are independent of $`s`$. All solutions at this precision belong to
such balls, so (LD1) exists. There are at most $`\ell^{rn}`$ balls;
therefore

```math
 0<\beta_\ell(d)\le\ell^{2v_\ell(2d)+1}.
 \tag{LD3}
```

Positivity follows from the integral solution $`x=1`$ and a
sufficiently small submersion ball around it. In particular,

```math
 \prod_{\ell\mid2d}\beta_\ell(d)\le8d^3.
 \tag{LD4}
```

The dyadic factor is at most $`2^{2v_2(d)+3}`$, and each odd
$`\ell\mid d`$ contributes at most $`\ell^{2v_\ell(d)+1}`$.
Their product is $`8d^2\mathop{\mathrm{rad}}(d_{\rm odd})\le8d^3`$.
This includes arbitrary ramification.

### Nonzero levels modulo an odd prime

Suppose $`\ell\nmid2d`$, and put
$`r_\ell=\mathop{\mathrm{rank}}(B\bmod\ell)`$. Since
$`Q(1)=d\not\equiv0\pmod\ell`$, this rank is positive.
Quotienting the radical gives a nondegenerate quadratic form in
$`r_\ell`$ variables. Every solution at level $`d`$ modulo
$`\ell`$ is nonsingular by Euler's identity, so it has exactly
$`\ell^{(s-1)(n-1)}`$ lifts modulo $`\ell^s`$.

The classical finite-field quadratic counts already used in
[(B5) of the ramified-neighbor argument](rational-negative-line.md#a-prime-bounded-in-terms-of-degree)
therefore give the normalized density, with radical multiplicities
included:

```math
 \beta_\ell(d)=
 \begin{cases}
  1-\epsilon_\ell\ell^{-r_\ell/2},&r_\ell\text{ even},
  \\ 1+\epsilon_\ell\ell^{-(r_\ell-1)/2},&r_\ell\text{ odd},
 \end{cases}
 \qquad \epsilon_\ell\in\{1,-1\}.
 \tag{LD5}
```

For rank one the integral solution forces the value to be two.
Only the following bounds are needed:

```math
 \beta_\ell(d)\le2\quad(1\le r_\ell\le3),
 \qquad
 |\beta_\ell(d)-1|\le\ell^{-2}\quad(r_\ell\ge4).
 \tag{LD6}
```

Both rank four and rank five have error $`\ell^{-2}`$. Thus
no divergent product of $`\ell^{-1}`$ errors is used.

### Charging low-rank primes to the discriminant

Let $`S`$ consist of primes $`\ell\nmid2d`$ with $`r_\ell\le3`$.
Smith normal form gives $`v_\ell(D)\ge n-r_\ell\ge n-3`$.
Since every such prime is at least three, with
$`\theta=\log2/\log3`$ one obtains

```math
 \prod_{\ell\in S}\beta_\ell(d)
 \le2^{|S|}
 \le\left(\prod_{\ell\in S}\ell\right)^\theta
 \le D^{\theta/(n-3)}.
 \tag{LD7}
```

All other factors away from $`2d`$ have an absolutely convergent
product by (LD6). Using
$`\prod_\ell(1+\ell^{-2})=\zeta(2)/\zeta(4)=15/\pi^2`$ gives

```math
 0<\prod_\ell\beta_\ell(d)
 \le\frac{120}{\pi^2}d^3D^{\theta/(n-3)}.
 \tag{LD8}
```

The [Vandermonde/Hadamard estimate (V5)](cartan-dynamics-interface.md#exact-determinant-and-shortest-vector-thickness)
is $`D\le n^nM(P)^{2n-2}`$. Since
$`n/(n-3)\le4`$ and $`(2n-2)/(n-3)\le6`$ for $`n\ge4`$,

```math
 \prod_\ell\beta_\ell(d)
 \le\frac{120}{\pi^2}d^3n^{4\theta}M(P)^{6\theta}.
 \tag{LD9}
```

The degree cost is polynomial at bounded Mahler measure.
Combining (LD9) with (C5), for $`M(P)\le B_0`$,

```math
 \frac{\sqrt d\,\nu}{\omega}\,\mathcal V_{p,q}(E)
       \prod_\ell\beta_\ell(d)
 \le
 \frac{60e^{35}}{\pi^2\sqrt{2\pi}}B_0^{6\theta}
 \frac{d^3(2d)^{4\theta}\rho^d}{\sqrt{2d-1}},
 \qquad \rho=\frac{2\pi e}{21.8}<1.
 \tag{LD10}
```

The right side decays exponentially with degree and has finite
supremum over $`d\ge2`$ for each fixed $`B_0`$. All signatures and
all primes are included. The continuum factor remains independent
of the orthogonal-root probability law.

In degree at least six, the
[source-matched Siegel–Weil specialization](orthogonal-haar-mean.md)
identifies this product with the exact Haar probability mean of the
positive Gaussian shell on each real arithmetic component and each
finite cover, with no genus-number factor. This does not identify
Haar probability with the periodic Cartan measure. A uniform additive
discrepancy bound, or a justified comparison restricted to the
least-degree core, remains open. The signed nonnull sum in (Z9)
is still unbounded here; (LD10) supplies no Mahler gap.

## Review and verification

**Written review (2026-11-30).** The coordinating and independent
mathematical reviewers passed the final actual repository proof of
(Z1)–(Z13), including the selector jets, Gaussian root-average Schwartz
bounds, wave-operator product rule, exact Poisson formula, finite
polynomial filters, cap domination and all primitive-unit window
factors. Both also checked the durable dependency links and README
summary. This is a symbolic written argument; no numerical test, Lean
verification, uniform upper bound or Mahler gap is claimed.

**Continuum review (2026-11-30).** The coordinating and independent
mathematical reviewers passed the final actual repository proof of
(C1)–(C5) and read Odlyzko's original Theorem 1(5), including the
positivity of its correction term. They checked the oriented coarea
factors, orthogonal-law invariance, Gamma and Stirling estimates, and
all-signature normalized decay. Both also checked the saved lead link,
dependency navigation and README summary. No discrete lattice estimate,
numerical test or formal verification is claimed.

**Local-density review (2026-11-30).** The coordinating and independent
mathematical reviewers passed the final actual repository proof of
(LD1)–(LD10), including dyadic stabilization, finite-field normalization,
Smith-form discriminant cost, the Euler-product bound and the
continuum-product constant. Both checked the durable dependency links,
the saved formula normalization and the README summary. No individual
lattice estimate, numerical test or formal verification is claimed.
