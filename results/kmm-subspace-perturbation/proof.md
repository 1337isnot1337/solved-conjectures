# Sharp thresholds for spectral subspace perturbation

## Theorem

Let $`A`$ be a self-adjoint operator on a complex Hilbert space,
possibly unbounded. Suppose its spectrum is the union of two
nonempty closed sets $`\sigma_0,\sigma_1`$ with
$`d=\mathrm{dist}(\sigma_0,\sigma_1)>0`$. Let $`P_i=E_A(\sigma_i)`$.
Let $`V`$ be bounded and self-adjoint. Use one of the following
two hypotheses, with its corresponding constant $`\kappa`$.

- **General perturbations.** $`\kappa=1/2`$ and $`\|V\|<\kappa d`$.
- **Off-diagonal perturbations.** $`\kappa=\sqrt3/2`$,
  $`P_0VP_0=P_1VP_1=0`$ and $`\|V\|<\kappa d`$.

Put $`B=A+V`$ on the domain of $`A`$. Write $`O_a(S)`$ for the
open $`a`$-neighborhood of a set $`S`$ in the real line. Then
```math
Q_i=E_B(O_{d/2}(\sigma_i))
\qquad\text{satisfy}\qquad
\|P_i-Q_i\|<1\quad(i=0,1).
```
The two questions are due to Kostrykin, Makarov and Motovilov.
See the [original generic question](https://arxiv.org/abs/math/0203240v3)
and the [Case I off-diagonal conjecture](https://arxiv.org/abs/math/0306025v2).
We use the operator setting of [Seelmann's problem (i)](https://arxiv.org/abs/1310.4360)
and [its off-diagonal counterpart](https://arxiv.org/abs/1412.6294v2).

Here is a quantitative version. Choose any $`b`$ with
$`\|V\|/\kappa\lt b\lt d`$ and put
```math
D=d/b,\qquad
a_D=\sqrt{3/8}\left(1-\frac1{\sqrt{2D-1}}\right).
```
We prove $`\|P_i-Q_i\|\le\sqrt{1-a_D^2}`$. The claim of optimality
concerns the perturbation threshold. We do not claim an optimal
angle estimate below it.

## Normalization and spectral inclusion

Divide both operators and the two spectral sets by $`b`$. Spectral
projections are unchanged with the correspondingly scaled sets.
Use $`A,V,\sigma_i`$ for the normalized data from now on. Their
separation is at least $`D>1`$ and $`\|V\|=v<\kappa`$. We allow
the separation to exceed $`D`$ so the same notation will also apply
on truncating the spectrum. Use neighborhoods of radius $`D/2`$.

For every $`0\le t\le1`$, the spectrum of $`B_t=A+tV`$ lies at distance
at most $`1/2`$ from $`\mathrm{spec}(A)`$. For the general case,
at a real $`z`$ with distance at least $`1/2`$ we have
$`\|tV(A-z)^{-1}\|\le 2v<1`$, so $`B_t-z`$ is invertible.

For the off-diagonal case and such a point $`z`$, let $`J=\mathrm{sign}(A-z)`$, a self-adjoint unitary. In the real
part of $`\langle (B_t-z)x,Jx\rangle`$, cross terms between the
spectral sides below and above $`z`$ cancel by self-adjointness.
On each side split $`x`$ according to $`P_0,P_1`$. If both parts
are present, let $`a_0,a_1`$ be the infima of the distances from
$`z`$ to the respective spectral subsets on that side. Both are
at least $`1/2`$, and they differ by at least $`D`$ since the
subsets are on the same side and are separated by $`D`$.
The contribution of this side is bounded below by
```math
a_0\|x_0\|^2+a_1\|x_1\|^2-2v\|x_0\|\|x_1\|.
```
It is positive definite since $`a_0a_1\ge(1/2)(D+1/2)>v^2`$.
For just one part the lower bound is its squared norm times $`1/2`$.
Thus $`B_t-z`$ is bounded below in norm on its domain, and
self-adjointness gives invertibility. In particular $`Q_0+Q_1=I`$.

## Intervals in the bounded case

Assume first that $`A`$ is bounded. Regard $`\sigma_1`$ as the
selected part. For each component of $`\mathbb R\setminus\sigma_0`$
meeting $`\sigma_1`$, take the closed interval hull of its points
of $`\sigma_1`$. Write the resulting intervals as
$`I_j=[c_j-r_j,c_j+r_j]`$. Their endpoints belong to $`\sigma_1`$.
Each interval has distance at least $`D`$ from $`\sigma_0`$ and
successive intervals have distance at least $`2D`$, since there is
a point of $`\sigma_0`$ between them. In particular there are finitely
many. Singletons are allowed.

For each $`j`$ let
```math
\mathcal Y_j(t)=
\mathrm{ran}\, E_{B_t}([c_j-r_j-1/2,c_j+r_j+1/2]).
```
The spectral inclusion shows these projections are norm continuous
in $`t`$. In detail, points coming from $`I_j`$ lie in its indicated
enlargement, while the remaining spectrum has distance at least
$`D-1/2>1/2`$ from $`I_j`$. Thus one fixed continuous cutoff function
gives the projection by functional calculus. Norm continuity follows
by uniform polynomial approximation on a common compact spectral
interval. At $`t=1`$, the orthogonal sum of the $`\mathcal Y_j(1)`$
is $`\mathrm{ran}\,Q_1`$.

For $`r\ge0`$ define a real function on the indicated parts of the
line by
```math
g_r(s)=
\begin{cases}
-1,& |s|\le r,
\\ 2h-1+\dfrac{h(h-2)}{r+1},& |s|=r+h,\ h\ge2 .
\end{cases}
```
On $`\mathcal H_1=\mathrm{ran}\,P_1`$ set
$`A_1=A|_{\mathcal H_1}`$ and $`G_j=g_{r_j}(A_1-c_j)`$.
Only the two displayed parts of the line occur in this functional
calculus. Write $`R_j=E_{A_1}(I_j)`$. Then $`G_j`$ is $`-I`$
on the range of $`R_j`$ and at least $`3I`$ on its orthogonal
complement.

The two hypotheses give the following local estimate by different
arguments. See the [general perturbation lemma](generic.md) and the
[off-diagonal lemma](local.md). For every
$`y_j\in\mathcal Y_j(1)`$, writing $`w_j=P_1y_j`$, it gives
```math
\|w_j\|^2\ge\tfrac12\|y_j\|^2,\qquad
\langle G_j w_j,w_j\rangle\le0.
\tag{1}
```
The first inequality alone controls just one spectral interval.
The role of the second is to control cancellation when adding
vectors from different intervals.

## Summing over the intervals

At a fixed $`s\in\sigma_1\cap I_k`$ we have
```math
\sum_{j\ne k}\frac{1}{g_{r_j}(s-c_j)}
\le\frac{1}{2D-1}.
\tag{2}
```
In fact, for an interval of radius $`r`$ on either side of $`s`$,
write $`h`$ for the distance from $`s`$ to that interval. We have
$`h\ge2D`$ and
```math
g_r(r+h)
=\frac{(h-1)(h+2r+1)+r}{r+1}.
```
Thus
```math
\frac1{g_r(r+h)}
\le \frac12\left(\frac1{h-1}-\frac1{h+2r+1}\right).
```
On the same side the next interval is at distance at least
$`h+2r+2D`$ from $`s`$. Summing from near to far gives at most
$`1/(2(2D-1))`$ on each side, proving (2).

For $`y=\sum_j y_j\in\mathrm{ran}\,Q_1`$ decompose
$`P_1 y=z+z'`$, with
```math
z=\sum_k R_k w_k,\qquad
z'=\sum_k\sum_{j\ne k}R_k w_j .
```
By (1),
```math
3\|(I-R_j)w_j\|^2
\le \sum_{k\ne j}\langle G_j R_k w_j,R_k w_j\rangle
\le \|R_j w_j\|^2 .
\tag{3}
```
So $`\|z\|^2\ge(3/4)\sum_j\|w_j\|^2\ge(3/8)\|y\|^2`$.

On the range of $`R_k`$, the row operator with blocks
$`G_j^{-1/2}`$ for $`j\ne k`$ has squared norm at most
$`1/(2D-1)`$. Indeed its product with its adjoint is the sum of the
restricted inverses, bounded by (2) and spectral calculus. Apply this
row to the column with entries $`G_j^{1/2}R_k w_j`$, using the
positive restrictions. Sum the squared estimates over $`k`$ and use (3).
This gives
```math
\|z'\|^2\le \frac1{2D-1}
\sum_j\sum_{k\ne j}\langle G_j R_k w_j,R_k w_j\rangle
\le \frac{\|z\|^2}{2D-1}.
```
We conclude $`\|P_1 y\|\ge a_D\|y\|`$ and therefore
$`\|P_0 Q_1\|\le\sqrt{1-a_D^2}`$. Interchanging the two original
spectral sets gives the same bound for $`\|P_1 Q_0\|`$.
Since $`P_1-Q_1=P_1 Q_0-P_0 Q_1`$ with orthogonal input and
output spaces for the two terms, the asserted bound follows.

## The unbounded case

Let $`F_N=E_A([-N,N])`$ and $`B^{(N)}=A+F_N V F_N`$.
The bounded result applies on the range of $`F_N`$ for all large
$`N`$, with the spectral sets given by the spectra of the restricted
parts of $`A`$. These are subsets of the original sets and their
distance remains at least $`D`$. The inclusion proved above gives
the same assignment of the perturbed spectrum whether we use
neighborhoods of the restricted sets or of the full sets. On the
orthogonal complement $`B^{(N)}=A`$. Thus the estimate holds with
the same $`a_D`$ for
$`Q_i^{(N)}=E_{B^{(N)}}(O_{D/2}(\sigma_i))`$ on the whole space.

The operators $`F_N V F_N`$ tend strongly to $`V`$. The resolvent
identity gives strong convergence of the resolvents of $`B^{(N)}`$
at $`\pm i`$ to those of $`B`$. Consequently the continuous functional
calculi converge strongly for functions vanishing at infinity, by
uniform approximation with polynomials without constant term in the
two resolvent functions. This follows from Stone–Weierstrass on the
one-point compactification. For a bounded continuous function $`f`$,
apply this first to $`f(s)/(s-i)`$ and use the strong convergence of
the resolvents and uniform boundedness of $`f(B^{(N)})`$ to get
convergence on the dense range of $`(B-i)^{-1}`$, hence everywhere.

Choose one bounded continuous cutoff equal to one at distances
at most $`1/2`$ from $`\sigma_i`$ and zero at distances at least
$`D/2`$ from it. This realizes both $`Q_i^{(N)}`$ and $`Q_i`$, so
$`Q_i^{(N)}\to Q_i`$ strongly. The norm bound on the difference from
$`P_i`$ passes to the limit by testing on each vector.

## Sharpness

In the original units take $`A=\mathrm{diag}(0,d)`$ with
$`\sigma_1=\{0\}`$. For general perturbations use
$`V=\mathrm{diag}(d/2,-d/2)`$. Then $`B=(d/2)I`$, so the open
neighborhood gives $`Q_1=0`$ and $`\|P_1-Q_1\|=1`$.

For the off-diagonal case take $`V`$ with both off-diagonal entries $`\sqrt3\,d/2`$ and zero diagonal. The two
perturbed eigenvalues are $`-d/2,3d/2`$. For $`\sigma_1=\{0\}`$ the
specified open neighborhood gives $`Q_1=0`$, while $`P_1`$ has rank
one. Thus the strict threshold cannot be increased.
