# Root-unipotent averaging of the integral shell

This supporting estimate continues the
[Cartan dynamics interface](cartan-dynamics-interface.md).
It proves individual-normal sublevel estimates, then sums a Gaussian
long-root average when there are no compact trace places. The latter
bound applies to the unipotent-thickened measure, not to the original
Cartan-invariant probability. No reverse measure comparison or Mahler
gap is inferred.

The inputs concerning the field lattice and its Cartan majorant are
[(V1)--(V3)](cartan-dynamics-interface.md#exact-determinant-and-shortest-vector-thickness);
the spherical shell is
[(W3)](cartan-dynamics-interface.md#the-globally-defined-shell-test). All new
estimates below are proved directly by polynomial sublevel lengths,
Gaussian integration, and disjoint-ball packing. The root convention
agrees with the
[expanding right-action convention](cartan-dynamics-interface.md#source-matched-drift-and-expanding-thickening)
in (W5)--(W6); no
Margulis-function drift theorem is applied to this shell.

## 1. Coordinates and the angular kernel

Let the reciprocal polynomial have degree $`2d\ge4`$. Write the
signature of its original norm-trace form as $`(p,q)`$, with
$`p+q=2d`$, $`p\ge q\ge1`$, and $`p-q=2h`$. In a Cartan
frame choose coordinates

```math
 Q(X,Z,Y)=X\cdot Z+|Y|^2,
 \qquad X,Z\in\mathbb R^q,\quad Y\in\mathbb R^{2h}.
 \tag{P1}
```

Thus $`\xi=(X+Z)/2`$ and $`\zeta=(X-Z)/2`$ are the
paired positive and negative coordinates. The majorant is

```math
 Q_0(X,Z,Y)=\frac{|X|^2+|Z|^2}{2}+|Y|^2,
 \qquad R=|\zeta|^2=-Q(x_{Z_0}).
```

At a translated frame $`g u`$, the coordinates of a fixed lattice
normal are $`u^{-1}g^{-1}x`$. Consequently the formulas for
$`R`$ below use inverse action on normals.

For $`0<r\le1/2`$, set

```math
 \Phi_r(R)=H_p\!\left(\sqrt{\frac{R}{r^2(d+R)}}\right),
 \qquad
 H_p(v)=\mathbb P\{|\theta_1|\ge v\},
 \quad \theta\sim\mathrm{Unif}(S^{p-1}).
 \tag{P2}
```

Here $`H_p(v)=0`$ for $`v\ge1`$. If $`\beta=|\theta_1|`$,
the exact layer-cake expression is

```math
 \Phi_r(R)=\mathbb E_\beta
   \mathbf{1}\!\left\{R\lt\frac{d r^2\beta^2}{1-r^2\beta^2}\right\}.
 \tag{P3}
```

Changing strict to nonstrict inequalities affects none of the
integrals below. We use
$`\mathbb E\beta\le p^{-1/2}`$ and
$`\mathbb E\beta^{1/2}\le p^{-1/4}`$, both consequences of
$`\mathbb E\beta^2=1/p`$.

The Cartan group sends $`X_i\mapsto e^{c_i t}X_i`$ and
$`Z_i\mapsto e^{-c_i t}Z_i`$, while fixing $`Y`$.
All $`c_i>0`$; a complex quartet contributes its logarithmic
rate twice, and $`\sum_i c_i=1`$ under the logarithmic-Mahler
parameter convention. The $`Y`$ coordinates are precisely the
extra positive coordinates of zero Cartan rate.

## 2. A short-root estimate and its degenerate cases

Suppose $`h>0`$ and select one coordinate $`\eta`$ of $`Y`$
and one pair $`(X_i,Z_i)`$. Define the forward action

```math
 u_s:(X_i,\eta,Z_i)\longmapsto
       (X_i,\eta+sX_i,Z_i-2s\eta-s^2X_i).
 \tag{P4}
```

It preserves $`X_iZ_i+\eta^2`$ and satisfies
$`u_s a_t=a_tu_{e^{c_i t}s}`$. In positive/negative
coordinates its forward action sends
$`\zeta_i`$ to
$`\zeta_i+s\eta+s^2(\xi_i+\zeta_i)/2`$.
For inverse action on the normal, therefore,

```math
 R_s=R_{\rm rest}+
       \left(\zeta_i-s\eta+\frac{s^2}{2}(\xi_i+\zeta_i)\right)^2.
 \tag{P5}
```

Put $`A=(\xi_i+\zeta_i)/2=X_i/2`$. If $`A\ne0`$, then
for every $`S>0`$,

```math
 \frac1S\int_0^S\Phi_r(R_s)\,ds
 \le \min\!\left\{1,
 \frac{2\sqrt2}{S\sqrt{|A|}}
       \left(\frac{d r^2}{p(1-r^2)}\right)^{1/4}\right\}.
 \tag{P6}
```

Indeed, completing the square proves, for every real quadratic
$`As^2+Bs+C`$ and every $`b\ge0`$,

```math
 \mathop{\mathrm{Leb}}\{s\in\mathbb R:
                   |As^2+Bs+C|\le b\}
       \le 2\sqrt{\frac{2b}{|A|}}.
```

After scaling and translating, the maximum is the interval
$`\{|s^2-b|\le b\}`$; the same bound also follows directly
by considering the two roots of the interval of allowed $`s^2`$.
Apply this with the square root of the threshold in (P3), discard
$`R_{\rm rest}\ge0`$, and average
$`\beta^{1/2}`$ to obtain (P6).

If $`A=0`$ but $`\eta\ne0`$, the polynomial in (P5) is
linear. The length of the inverse image of an interval of radius
$`b`$ is $`2b/|\eta|`$, giving

```math
 \frac1S\int_0^S\Phi_r(R_s)\,ds
 \le \min\!\left\{1,
 \frac{2}{S|\eta|}
       \left(\frac{d r^2}{p(1-r^2)}\right)^{1/2}\right\}.
 \tag{P7}
```

If $`A=\eta=0`$, then $`R_s`$ is constant: this root gives
no decay. No nonvanishing of $`A`$ or $`\eta`$ is assumed
for a general shell vector. In particular, this short-root argument
does not apply when $`h=0`$ merely by selecting a positive
coordinate with a nonzero Cartan rate.

## 3. Long roots and the collective Gaussian block

For $`i\ne j`$, the long-root forward action fixes $`X,Y`$
and sends

```math
 Z_i\longmapsto Z_i+sX_j,
 \qquad Z_j\longmapsto Z_j-sX_i.
```

It has rate $`c_i+c_j`$. Its inverse-action negative coordinates
are $`\zeta_i+sX_j/2`$ and $`\zeta_j-sX_i/2`$.
Thus $`R_s=R_{\rm rest}+|v_0+s v_1|^2`$, where
$`v_1=(X_j,-X_i)/2`$. If $`v_1\ne0`$, a line meets a
Euclidean ball of radius $`b`$ in parameter length at most
$`2b/|v_1|`$. Exactly the proof of (P7) gives

```math
 \frac1S\int_0^S\Phi_r(R_s)\,ds
 \le \min\!\left\{1,
 \frac{2}{S|v_1|}
       \left(\frac{d r^2}{p(1-r^2)}\right)^{1/2}\right\}.
 \tag{P8}
```

If $`X_i=X_j=0`$, there is again no decay from this root.
When $`h=0`$, however, $`p=q=d\ge2`$ and a vector of
norm $`Q=d`$ has $`X\ne0`$. The collective long-root
block therefore always moves its component perpendicular to $`X`$.

More precisely, for a skew-symmetric matrix $`S`$ define

```math
 u_S(X,Z,Y)=(X,Z+SX,Y),
 \qquad
 u_S a_t=a_t u_{D_t S D_t},
 \quad D_t=\mathop{\mathrm{diag}}(e^{c_i t}).
 \tag{P9}
```

These form an abelian unipotent group. Let its entries
$`S_{ij}`$, $`i<j`$, be independent $`N(0,\sigma^2)`$
variables, with $`S_{ji}=-S_{ij}`$. If $`a=|X|>0`$,
then $`SX`$ is a Gaussian on $`X^\perp`$ with covariance
$`\sigma^2a^2 I_{X^\perp}`$. This follows directly from

```math
 \mathbb E\bigl[(SX)_i(SX)_j\bigr]
       =\sigma^2\bigl(a^2\delta_{ij}-X_iX_j\bigr).
```

In the split case $`h=0`$, the equation $`X\cdot Z=d`$
gives $`Z=(d/a)e+Z_\perp`$, with $`e=X/a`$. Inverse
action at the translated frame gives the exact formula

```math
 R_S=\frac14\left(a-\frac da\right)^2
               +\frac14|Z_\perp-SX|^2.
 \tag{P10}
```

Thus the random part is a full Gaussian in dimension $`d-1`$,
not a separate estimate for each long root.

For comparison, in every signature an entering $`r`$-shell vector
has

```math
 |X|^2+|Y|^2\ge d\frac{1-r}{1+r}.
 \tag{P11}
```

Indeed, the shell gives $`Q_0\le d(1+r^2)/(1-r^2)`$.
The quantities $`A_0=|X|^2+|Y|^2`$ and
$`B_0=|Z|^2+|Y|^2`$ have sum $`2Q_0`$ and product
at least $`d^2`$, by Cauchy--Schwarz applied to
$`(X,Y)`$ and $`(Z,Y)`$. Solving the resulting quadratic
inequality gives (P11). The long-root group fixes $`X,Y`$,
so this controls every possible entering vector. For $`h>0`$,
it need not give a lower bound on $`|X|`$ alone.

## 4. A summed bound in the split case

Assume $`h=0`$, so $`p=q=d`$, and use independent standard
Gaussian entries in (P9). At every reciprocal Cartan frame,
including its compact-holonomy translates, let

```math
 S_{r_d}(Z)=\frac12\sum_{\substack{x\in O_E\\Q_E(x)=d}}
       \Phi_{r_d}\bigl(-Q_E(x_Z)\bigr),
 \qquad r_d=(8d+1)^{-1/2}.
```

The following explicit bound is independent of the field:

```math
 \mathbb E_S S_{r_d}(g u_S Z_0)
 \le U_d\,m_d\le U_d,
 \qquad
 U_d=\frac{e^{77/162}}{2\sqrt\pi}
       \left(\frac{2}{3\sqrt d}\right)^{d-1}
       \left[4\left(\frac32+\frac1{\sqrt2}\right)\sqrt{18}\right]^d,
 \quad
 m_d=\frac{\Gamma(d/2)^2}{\sqrt\pi\,\Gamma(d-1/2)}.
 \tag{P12}
```

Here $`g`$ is any such frame. The factor $`m_d\le1`$ is
the exact spherical moment $`\mathbb E\beta^{d-1}`$; it
may be discarded. The proof bounds the complete sum, including
vectors absent from the shell before thickening.

First, if a vector can contribute, (P10) and $`R_S\le1/8`$
give

```math
 \left|a-\frac da\right|\le\frac1{\sqrt2},
 \qquad \frac{3\sqrt d}{4}\le a\le\frac{3\sqrt d}{2}.
```

The latter bounds hold for every $`d\ge2`$: at the proposed
lower and upper endpoints the absolute values of $`a-d/a`$
are respectively $`7\sqrt d/12`$ and $`5\sqrt d/6`$,
both exceeding $`1/\sqrt2`$.

The threshold in (P3) is at most $`\beta^2/8`$. Conditional
on $`\beta`$, (P10) therefore requires the Gaussian $`SX`$
to lie in the ball of radius $`\beta/\sqrt2`$ about
$`Z_\perp`$ in dimension $`d-1`$. Its covariance is
$`a^2 I`$. On this ball,

```math
 e^{-|v|^2/(2a^2)}
 \le e^{1/(4a^2)}e^{-|Z_\perp|^2/(4a^2)}
 \le e^{34/81}e^{-|Z|^2/(9d)}.
```

For the first inequality use
$`|v|^2\ge|Z_\perp|^2/2-1/2`$. For the second use
$`4a^2\le9d`$,
$`|Z_\perp|^2=|Z|^2-d^2/a^2`$, and

```math
 \frac1{4a^2}+\frac{d}{9a^2}
 \le\frac{4}{9d}+\frac{16}{81}
 \le\frac{34}{81}.
```

Multiplying the maximal density by the ball volume gives

```math
 \mathbb E_S\Phi_{r_d}(R_S)
 \le \frac{e^{34/81}m_d}{\Gamma((d+1)/2)}
       \left(\frac{2}{3\sqrt d}\right)^{d-1}
       e^{-|Z|^2/(9d)}.
 \tag{P13}
```

Its left side is zero outside the displayed $`a`$-band. Thus
only vectors with $`|X|\le3\sqrt d/2`$ enter the following sum.

It remains to sum this envelope. In the standard Euclidean
$`(X,Z)`$ coordinates, the integral lattice has minimum at least
$`\sqrt{2d}`$, since its squared norm is $`2Q_0`$ and the
Cartan AM--GM bound gives $`Q_0(x)\ge d`$ for every nonzero
integral $`x`$. The open balls of radius $`\sqrt{d/2}`$
about its points are disjoint. For a point $`(X',Z')`$ in
the ball about $`(X,Z)`$,

```math
 |X|\le\frac{3\sqrt d}{2}
 \ \Longrightarrow
 \ |X'|\le\left(\frac32+\frac1{\sqrt2}\right)\sqrt d,
 \qquad
 e^{-|Z|^2/(9d)}\le e^{1/18}e^{-|Z'|^2/(18d)}.
```

Integrating over the disjoint balls and then over this entire
$`X'`$-cylinder yields

```math
 \sum_{\substack{x\in O_E\\|X(x)|\le3\sqrt d/2}}
       e^{-|Z(x)|^2/(9d)}
 \le e^{1/18}
   \left[2\left(\frac32+\frac1{\sqrt2}\right)\sqrt{18}\right]^d
   \frac{\Gamma(d+1)}{\Gamma(d/2+1)}.
 \tag{P14}
```

This also proves convergence of the enveloping sum. All sum/integral
exchanges are nonnegative Tonelli applications. Combining (P13),
(P14), the oriented factor $`1/2`$ in the shell, and

```math
 \frac{\Gamma(d+1)}{\Gamma(d/2+1)\Gamma((d+1)/2)}
           =\frac{2^d}{\sqrt\pi}
```

proves (P12).

## 5. Exact scope for the dynamics target

For $`K_0=8+12\sqrt2`$, the coarser bound has the form

```math
 U_d=\frac{3e^{77/162}\sqrt d}{4\sqrt\pi}
             \left(\frac{K_0}{\sqrt d}\right)^d.
 \tag{P15}
```

In particular $`\sup_{d\ge2}\sqrt d\,U_d<\infty`$.
With the [velocity](relative-unit-logarithms.md#velocity-normalization-and-the-prime-root-test)
$`\nu\le1`$ and torsion multiplicity
$`\omega\ge2`$, the normalized test
$`F_0=(\sqrt d\,\nu/\omega)S_{r_d}`$ therefore has an
absolute upper bound under this Gaussian thickening. Integrating
over the compact-holonomy Cartan probability preserves the same
bound, since (P12) holds at each of its frames.

This conclusion is restricted to $`h=0`$. It is an upper bound
for the thickened average $`\mu(\mathbb E_S F_0(\cdot u_S))`$,
not for $`\mu(F_0)`$. The root parameters in (P9) expand
at different rates $`c_i+c_j`$, so this Gaussian is not silently
identified with a one-parameter stationary averaging operator.
No comparison such as
[(W9)](cartan-dynamics-interface.md#the-additional-comparison-that-would-give-an-upper-bound)
has been proved. In particular, the
Gaussian suppression of newly entering vectors does not justify
moving the bound back to the unthickened closed orbit.

## Review and verification

**Written review (2026-11-30).** The coordinating and independent
mathematical reviewers passed the complete off-file proof, including
the inverse-action signs, degenerate roots, collective Gaussian law,
all-entering support, spherical moment and packing constants. Both
also passed the final repository proof, dependency links and README
summary, including the split-signature and thickened-measure scope.
This is a symbolic
written estimate; no numerical test, Lean verification, reverse
measure comparison or Mahler gap is claimed.
