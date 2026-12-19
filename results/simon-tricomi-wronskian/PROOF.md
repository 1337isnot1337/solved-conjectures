# A derivative identity for Simon's weighted Tricomi determinants

[Overview](README.md) · [Sources and checks](audit.md)

## Statement

For $`b,z>0`$ and real $s$, let
```math
 I_b(s)=\Psi(b,b+1-s,z)
 =\frac{1}{\Gamma(b)}\int_0^\infty e^{-zt} t^{b-1}(1+t)^{-s}\,dt.
```
Here $\Psi$ is Tricomi's confluent hypergeometric function, also denoted
by $U$. Use the rising factorial, with $`(s)_0=1`$, and put
```math
 D^n_{b,d}(z)=
 \det_{0\le i,j\le n}\left[(d-n+j)_i I_b(d-n+i+j)\right].
```

**Theorem.** For every integer $`n\ge1`$ and all $`b,d>0`$ with
$`(d,b)\succ\mathcal E_n`$ in
[Simon's notation](https://arxiv.org/pdf/1207.6464#page=4), one has
```math
 D^n_{b,d}(z)>0,\qquad
 \frac{d}{dz}D^n_{b,d}(z)\lt0\qquad (z>0).
```
For $`d\le n`$ the logarithmic derivative is strictly less than
$`-b/z`$.

In this quadrant the staircase condition is
```math
 \lfloor d\rfloor+\lfloor b\rfloor\ge n-1.                 \tag{1}
```
Indeed, a point of the staircase obstructs the condition exactly
when both of its coordinates strictly exceed the corresponding
coordinates of $`(d,b)`$. For $`k\le d\lt k+1`$, $`0\le k\le n-2`$,
the greatest height on the staircase strictly to the right of $d$
is $`n-1-k`$. For $`d\ge n-1`$ there is no obstruction.

## The identity

Write $`a=d-n`$. For fixed $n,b,d$ abbreviate
```math
 D=D^n_{b,d},\qquad E=D^{n-1}_{b,d+1},\qquad
 G=D^n_{b+1,d+1}.
```
We also use an order $`n-1`$ determinant $F$. Its starting parameter
is $`a+1`$ and its entries are
```math
 F=\det_{0\le i,j\lt n}\left[(a+1+j)_i J(a+1+i+j)\right],
 \qquad J(s)=z I_b(s)+s I_b(s+1).
```
For $`b>1`$, integration by parts in the integral for $I_b$ gives
$`J(s)=I_{b-1}(s)`$, so $`F=D^{n-1}_{b-1,d}`$. The definition using
$J$ covers $`0\lt b\le1`$ as well.

We claim the following identity with derivatives taken in $z$.
For every $`b,z>0`$ and every real $d$,
```math
 \boxed{z(D'E-DE')+bDE=b(d-n)FG.}                          \tag{2}
```
The factor $`d-n`$ changes sign exactly where the usual positive
moment representation for $D$ ceases to apply.

### A positive measure when $d>n$

For $`s>0`$, gamma integration gives
```math
 \Gamma(s) I_b(s)
 =\int_0^\infty x^{s-1}e^{-x}(z+x)^{-b}\,dx.              \tag{3}
```
Indeed, insert the Laplace integral for $`\Gamma(s)(1+t)^{-s}`$
in the definition and integrate in $t$ first.

For now take $`a>0`$ and use the measure
```math
 d\mu=x^{a-1}e^{-x}(z+x)^{-b}\,dx\quad (0\lt x\lt\infty).
```
For any of the measures below let $`H_r(\nu)`$ denote the determinant
of $`[\int x^{i+j}d\nu]_{0\le i,j\lt r}`$. These Gram determinants
are positive because the measures have positive densities on the
whole half-line. Put $`N=n+1`$ and $`C_r(s)=\prod_{j=0}^{r-1}\Gamma(s+j)`$.
By (3), taking out a gamma factor in each column gives
```math
 \begin{aligned}
 H_N(\mu) &= C_N(a)D, &
 H_n(x^2\mu) &= C_n(a+2)E,
 \\ H_n(x(z+x)\mu) &= C_n(a+1)F, &
 H_N\left(\frac{x}{z+x}\mu\right) &= C_N(a+1)G.
 \end{aligned}                                             \tag{4}
```
The third formula follows by distributing $`z+x`$ inside the moment.
It works even when $`b\le1`$.

### Differentiating a ratio

Choose the unique polynomial $P$ of degree at most $n$ with
$`P(0)=1`$ and
```math
 \int P(x)x^i\,d\mu=0\qquad (1\le i\le n).
```
The linear system for its nonconstant coefficients has determinant
$`H_n(x^2\mu)>0`$. The coefficients are differentiable in $z$, since
the integrals and their derivatives converge locally uniformly for
$`z>0`$. Replacing the first vector in the monomial basis by $P$
preserves the Gram determinant and gives
```math
 h=\int P^2\,d\mu=\frac{H_N(\mu)}{H_n(x^2\mu)}.
```
As $`\partial_zP`$ has zero constant coefficient, its contribution to
$h'$ vanishes by orthogonality. Consequently
```math
 \begin{aligned}
 zh'+bh
 &= b\int P(x)^2\frac{x}{z+x}\,d\mu
 \\ &= bP(-z)\int P(x)\frac{x}{z+x}\,d\mu.
 \end{aligned} \tag{5}
```
The second step is the cancellation we need. The polynomial
$`x(P(x)-P(-z))/(z+x)`$ has degree at most $n$ and vanishes at zero.

To compute each factor on the right, use
```math
 H_n(x^2\mu) P(t)=
 \det\begin{pmatrix}
  1&t&\cdots&t^n
  \\ M_1&M_2&\cdots&M_{n+1}
  \\ \vdots&\vdots&&\vdots
  \\ M_n&M_{n+1}&\cdots&M_{2n}
 \end{pmatrix},
 \qquad M_j=\int x^j\,d\mu.
```
This follows by checking the constant term and the $n$
orthogonality conditions. At $`t=-z`$, add $z$ times the previous
column to each column, working from right to left. Expansion in
the first row gives
```math
 H_n(x^2\mu)P(-z)=H_n(x(z+x)\mu).
```
Instead integrate the first row against $`d\nu=x\,d\mu/(z+x)`$.
The rows now correspond to the polynomials $1$ and
$`x^{i-1}(z+x)`$ for $`1\le i\le n`$, paired against monomials
under $\nu$. This is a unit triangular change of basis, so
```math
 H_n(x^2\mu)\int P(x)\frac{x}{z+x}\,d\mu
 =H_N\left(\frac{x}{z+x}\mu\right).
```
Inserting both evaluations into (5), clearing denominators and
using (4) proves (2), since
```math
 \frac{C_n(a+1)C_N(a+1)}{C_N(a)C_n(a+2)}
 =\frac{\Gamma(a+1)}{\Gamma(a)}=a.
```

### Extending the identity

For fixed $`b,z>0`$, both $`I_b(s)`$ and $`\partial_z I_b(s)`$ are
entire in $s$. The defining integral and the one with extra factor
$`-t`$ are dominated on compact sets by the exponential times an
integrable power at zero and at most polynomial growth at infinity.
The rising factorials are polynomials. Thus both sides of (2)
are entire in $d$ and agree for $`d>n`$. This gives (2) everywhere,
including nonpositive integer values of $`d-n`$. Only the identity
with denominators cleared is continued.

## The sign argument

First, for every fixed $`b>0`$ and real $d$,
```math
 \lim_{z\to\infty} z^{(n+1)b} D^n_{b,d}(z)
 =\prod_{j=0}^n j!\ >0.                                   \tag{6}
```
Substitute $`t=u/z`$ in the defining integral and use dominated
convergence to get $`z^b I_b(s)\to1`$. The remaining determinant
has monic polynomials of degrees zero through $n$ evaluated at
$`a,a+1,\ldots,a+n`$, hence the stated Vandermonde product.

Induct on $n$. The order-zero function $`I_b(d)`$ is strictly
positive with strictly negative derivative by its integral.
At each order the case $`d>n`$ follows from the positive Gram
matrix in (4). Its derivative is negative definite, since
differentiation multiplies the measure by $`-b/(z+x)`$.
The logarithmic derivative of its determinant is the trace of
the derivative matrix conjugated on both sides by the inverse
positive square root of the Gram matrix, hence is strictly negative.

For $`0\lt d\le n`$ proceed also by induction on
$`\lfloor n-d\rfloor+1`$, taken as zero for $`d>n`$.
The step from $`(b,d)`$ to $`(b+1,d+1)`$ at the same order reduces
this integer by one and preserves (1). Thus $`G>0`$.
The outer induction gives $`E>0`$ and $`E'\lt0`$.

We check $`F>0`$ in all cases.

- If $`b>1`$, condition (1) at order $n$ implies it at order
  $`n-1`$ for $`(b-1,d)`$. Use the outer induction.
- If $`b=1`$, integrate the negative derivative in $t$ of
  $`e^{-zt}(1+t)^{-s}`$ to get $`J(s)=1`$ for all real $s$.
  The determinant is a positive Vandermonde as in (6).
- If $`0\lt b\lt1`$, (1) requires $`d\ge n-1`$. If the inequality
  is strict, $`a+1>0`$ and
  $`\Gamma(s)J(s)=\int_0^\infty x^{s-1}e^{-x}(z+x)^{1-b}\,dx`$
  for $`s>0`$ by (3). This gives a positive Gram determinant for $F$.
  At $`d=n-1`$, the first column has only its top entry
  $`J(0)=z^{1-b}>0`$ nonzero. The remaining submatrix has
  entries $`(j)_i J(i+j)`$ for $`1\le i,j\lt n`$. Multiplying
  column $j$ by $`\Gamma(j)`$ gives the positive Gram matrix on
  the monomials of degrees $`1,\ldots,n-1`$ for the weight
  $`x^{-1}e^{-x}(z+x)^{1-b}`$. All its entries converge.

We can now divide (2) by $`E^2`$ and obtain
```math
 \left(z^b\frac{D}{E}\right)'
 =b(d-n)z^{b-1}\frac{FG}{E^2}\le0.
```
By (6) the positive limit at infinity of $`z^bD/E`$ is $`n!`$.
It follows that $`D>0`$ everywhere. Finally
```math
 \frac{D'}{D}\le\frac{E'}{E}-\frac{b}{z}\lt-\frac{b}{z}.
```
This proves the theorem, including equality on the edges of the
parameter staircase.
