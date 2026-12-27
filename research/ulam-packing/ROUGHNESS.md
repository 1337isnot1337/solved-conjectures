# A necessary frequency range for a counterexample near the ball

Research for https://github.com/1337isnot1337/solved-conjectures/issues/3036.
OpenAI Codex developed this argument for the project directed by Cinna Davis.
A separate OpenAI Codex session checked this partial result on 27 December 2026.

Let $K$ be a convex body in three-dimensional Euclidean space. Normalize
it by an affine change so that its volume equals the volume of the unit
ball $B$, its centroid is zero and its second moment matrix is scalar.
Assume $(1-\tau)B\subset K\subset(1+\tau)B$ for sufficiently small
absolute $\tau>0$. Put

```math
f=\rho_K-1,\qquad F(u)=\frac{f(u)-f(-u)}2,\qquad L=\|f\|_1>0,
\qquad \delta_0=\pi/\sqrt{18},
```

where $\rho$ denotes the radial function. Use probability area measure
$\sigma$ on the unit sphere. For $0\le t\le\pi$ take a uniformly rotated
pair $u,v$ at angle $t$. Define

```math
J(t)=\mathbb E\min\{|F(u)-F(v)|,L\}.
```

**Theorem.** There are absolute constants $\alpha,c,b>0$ and $A>b$
with the following property. If $K$ does not have a double-lattice
packing of density at least $\delta_0(1+\alpha L)$, then

```math
J(t)\ge cL\min\{1,t/\sqrt L\}\qquad (0\le t\le\pi).
\tag{1}
```

Moreover for every spherical polynomial $P$ of degree at most
$b/\sqrt L$,

```math
\|F-P\|_1\ge cL,\qquad
\left\|\sum_{b/\sqrt L\lt j\le A/\sqrt L} F_j\right\|_1\ge cL,
\tag{2}
```

where $F_j$ is the degree $j$ spherical harmonic component. In
particular at least $c^2L^2$ of the squared $L^2$ norm lies in this
range, by orthogonality and Cauchy–Schwarz. Only odd degrees contribute.

For instance, a sequence of normalized bodies with $L\to0$ and with
$F$ approximable to error $o(L)$ in integral norm by spherical
polynomials of degrees $o(L^{-1/2})$ eventually has the stated packing.
There is no regularity assumption on the even part. The truncation in
(1) matters as well. At every angle at least $\sqrt L$, a fixed positive
fraction of pairs must see a difference of at least a fixed multiple of
$L$. The obstruction cannot be supplied just by large values on sets of
vanishing area. The theorem leaves open bodies with odd oscillations at
the indicated scale.

Two earlier arguments used below are
the radial estimate at <https://github.com/1337isnot1337/solved-conjectures/blob/123986467d5a52b954063ab65606d0bc00b9dc55/research/ulam-packing/RADIAL.md>
and the estimate at supporting planes at <https://github.com/1337isnot1337/solved-conjectures/blob/b6dc31590a17b768130c38a576412df5da54568f/research/ulam-packing/UNIFORM.md#3-a-bound-at-supporting-planes>.
All constants below are absolute. The letters $C$ and $c$ may change
from line to line.

## 1. Controlling the negative tail

Use the contact directions $X=X_o\cup X_h$ of the radial estimate,
with six oblique and six horizontal directions. With $R$ a uniform
rotation put

```math
D=(K-K)/2,\qquad g=\rho_D-1,\qquad q=g-f_{\rm ev}\ge0,\qquad
Tf(R)=\frac1{12}\sum_{x\in X}f(Rx).
```

Here $f_{\rm ev}=f-F$. From (2), (4) and (5) of the radial estimate,
including the bounds on the moments through degree two,

```math
\|g\|_1\le CL,\qquad \|Tf\|_1\ge cL,\qquad
|\mathbb E Tf|\le C\tau L.
```

Thus $\mathbb E(Tf)^-\ge c_0 L$ with $c_0>0$, where $a^-=\max(-a,0)$.
Section 4 there constructs a packing for every $R$ with density at least
$\delta_0(1+U+s)^{-3}$, where

```math
12U=\sum_{x\in X_o}f(Rx)+\sum_{x\in X_h}g(Rx)
   =12Tf+\sum_{x\in X_h}q(Rx),
\qquad
s=C_0\sqrt\tau\left(\sum_{x\in X_o}|f(Rx)|+\sum_{x\in X_h}|g(Rx)|\right).
```

Assume the density gain of the theorem is unavailable. Then
$U+s\ge-\alpha L$ at every rotation, since
$(1+z)^{-3}\ge1-3z$ for $z>-1$. Also $\mathbb E s\le C\sqrt\tau L$.
Take $\alpha$ sufficiently small compared to $c_0$ and at most $1/48$.

Fix one oblique direction $x$. Every other direction in $X$ has dot
product with $x$ strictly between $-1$ and $1$. If $f(Rx)<-a$ for
$a\ge L$, then some other $Ry$ must lie in

```math
E_a=\{u: |f(u)|+|g(u)|>a/50\}.
```

Indeed choose $12C_0\sqrt\tau\le1/4$. Without such a $y$,
$12(U+s)<-3a/4+11(5/4)a/50<-12\alpha L$.

For $-1<d<1$ let $M_d$ average over the circle of directions making
dot product $d$ with the given direction. Condition on $Rx$.
The preceding implication gives
$`1_{\{f<-a\}}\le\sum_{y\ne x} M_{x\cdot y}1_{E_a}`$
almost everywhere. The operator $M_d$ is self-adjoint by symmetry of the
pair. Its square samples a final dot product distributed as
$d^2+(1-d^2)\cos\theta$ for a uniform angle $\theta$, with uniform
azimuth. Hence for each of the finitely many $d$ used here,

```math
\|M_d^2 1_E\|_\infty\le C\sqrt{\sigma(E)}.
```

Indeed the density against uniform area is bounded by a constant times
the sum of the inverse square roots of the distances of the dot product
to the two endpoints on its support. Integrate within distance
$\sigma(E)$ of the endpoints, then use the supremum elsewhere. Null
sets have zero integral by absolute continuity. Squaring the conditional
bound and integrating now gives

```math
\sigma(f<-a)\le 11\sum_{y\ne x}\|M_{x\cdot y}1_{E_a}\|_2^2
\le C\sigma(E_a)^{3/2}\le C(L/a)^{3/2}.
\tag{3}
```

Since $(Tf)^-$ is at most the average of the twelve negative parts,
the mean of $((Tf)^{-} - N L)_+$ is bounded by that of $(f^{-} - N L)_+$.
By integration of (3) this is at most $C L/\sqrt N$. Fix $N\ge1$ large
enough to leave $`\mathbb E\min\{(Tf)^-,N L\}\ge c_0 L/2`$.
On the other hand

```math
(Tf)^-\le \alpha L+s+\frac1{12}\sum_{x\in X_h}q(Rx).
```

Truncate at $N L$, use subadditivity of truncation on nonnegative
arguments and $`\min\{q/12,N L\}\le N\min\{q,L\}`$. After decreasing
$\alpha$ and $\tau$ if necessary this yields

```math
\int\min\{q,L\}\,d\sigma\ge c_1 L,\qquad c_1>0.
\tag{4}
```

## 2. A truncated convex hull estimate

For any convex body $Y$ between $B/2$ and $2B$, put

```math
q_Y=\rho_{(Y-Y)/2}-(\rho_Y)_{\rm ev},\qquad F_Y=(\rho_Y)_{\rm od},
```

where the subscripts are the even and odd parts. We claim for every
$\ell>0$ that

```math
\int\min\{q_Y,\ell\}\,d\sigma
\le C\int\min\{|F_Y|,\ell\}\,d\sigma .
\tag{5}
```

Take first a polytope and triangulate the facets of
$H=\mathrm{conv}(Y\cup(-Y))$ using their vertices. As in Section 1 of
the radial estimate put $`p=\|\cdot\|_Y-1`$, $`j=\|\cdot\|_{-Y}-1`$ on the
boundary of $H$. On each triangle either one of these nonnegative gauges
minus one vanishes identically, or we can parametrize segments from one
edge to the opposite vertex so that, after interchanging the functions
if necessary, $p(0)=j(1)=0$. The probability weight along each segment
is $`2(1-s)\,ds`$.

If they cross at zero then their minimum vanishes throughout by
convexity. Otherwise let $p(r)=j(r)=a>0$ with $0<r<1$. Comparing with
the secants on $[0,r]$ and $[r,1]$ gives

```math
\min(p,j)\le a,\qquad |p-j|\ge \frac{a|s-r|}{r(1-r)}.
```

The points with $|s-r|\ge1/4$ have weight at least $1/4$, since the
complement is an interval of length at most $1/2$ and the weight is
decreasing. There $|p-j|\ge a$. From
$p+j=|p-j|+2\min(p,j)$ we get on each triangle

```math
\int\min\{p+j,\ell\}\le9\int\min\{|p-j|,\ell\}
```

with respect to uniform area. Multiply by the distance of the facet
plane from zero and sum. The resulting measure in radial coordinates is
proportional to $`\rho_H^3\,d\sigma`$, by computing volumes of cones.
This weight is bounded above and below by positive constants. At
$\rho_H(u)u$ one has $1+p=\rho_H/\rho_Y$ and $1+j=\rho_H/\rho_{-Y}$,
so $q_Y\le \rho_H-(\rho_Y)_{\rm ev}\le C(p+j)$ and
$|p-j|\le C|F_Y|$. This proves (5). Hausdorff approximation by polytopes
with uniform inner and outer bounds gives the general case.

## 3. Subtracting a smooth odd function

Suppose $\psi$ is smooth and odd with $`\|\psi\|_1\le L`$. Suppose its
value, spherical gradient and spherical Hessian operator norm are
bounded in absolute value or norm by $\eta$, where $\eta>0$ is a small
absolute constant to be fixed. We will prove

```math
\int\min\{|F-\psi|,L\}\,d\sigma\ge c_2 L,\qquad c_2>0.
\tag{6}
```

Set $a=\sqrt{\eta}$. There is a body $Z$ with support $h_Z=a-\psi$
on the unit sphere, containing a ball as a Minkowski summand of radius
$a-2\eta$. Indeed the homogeneous extension of $2\eta-\psi$ is
convex. Away from zero the tangential block of its Hessian on the
unit sphere is $(2\eta-\psi)I-\nabla^2\psi\ge0$, and the radial
direction is in its kernel. Convexity on lines through zero follows
from the nonnegative sum at opposite unit vectors. The extension is
therefore a support function.

Write $Y=K+Z$. We claim

```math
\|\rho_Y-\rho_K-a+\psi\|_1\le C\sqrt\eta L.
\tag{7}
```

For the lower bound use $\rho_Y\ge\rho_K+\rho_Z$. The inscribed ball of
radius $a-2\eta$ tangent at support direction $u$ has center with
tangential component $-\nabla\psi(u)$. Its radial extent at $u$ is at
least $h_Z(u)-C|\nabla\psi(u)|^2/a$ by the quadratic formula. Also

```math
\int|\nabla\psi|^2\,d\sigma
=-\int\psi\,\Delta\psi\,d\sigma\le 2\eta L .
```

For the upper bound let $n$ be any outer unit normal of $K$ at
$\rho_K(u)u$. Then $n\cdot u\ge(1-\tau)/(1+\tau)$. Using the support
function at $n$, Taylor's formula on the sphere and the inequality
$2xy\le x^2+y^2$ gives

```math
\rho_Y(u)-\rho_K(u)
 \le\frac{h_Z(n)}{n\cdot u}
 \le a-\psi(u)+C\left(a|n-u|^2+\frac{|\nabla\psi(u)|^2}{a}\right).
```

To bound the normal term take the polar $K^\circ$, whose support is
$k=1/\rho_K$. Let $Q(u)$ denote the largest tangential length of a
support point of $K^\circ$ at $u$. One such point is
$n/(\rho_K(u)n\cdot u)$, so $|n-u|\le C Q(u)$. By (4) of the estimate
at supporting planes, since $K^\circ\subset 2B$,

```math
\int Q^2\,d\sigma\le512\int|k-1|\,d\sigma\le C L.
\tag{8}
```

This proves (7). It also follows that

```math
\|\nabla F\|_2^2\le C L .
\tag{9}
```

Indeed $k$ is Lipschitz and its spherical gradient is the tangential
component of a support point almost everywhere. Take the reciprocal,
whose derivative is bounded on the range of $k$, then the odd part.

Let $e=\rho_Y-\rho_K-a+\psi$. Since $(Y-Y)/2=D+aB$, we have
$q_Y\ge q-e_{\rm ev}$ and $F_Y=F-\psi+e_{\rm od}$. The radii of $Y$
lie between $1/2$ and $2$. Apply (5) with $\ell=L$ and use (7).
Truncation changes by at most the magnitude of an additive error, so

```math
\int\min\{q,L\}\,d\sigma
\le C\left(\int\min\{|F-\psi|,L\}\,d\sigma+\sqrt\eta L\right).
```

In view of (4), choosing $\eta$ sufficiently small proves (6).

## 4. From a cap to every angle

Clip $F$ to the interval $[-ML,ML]$, obtaining $W$. The parameter $M$
is a large absolute constant. The integral of $`\min\{|F-W|,L\}`$ is at
most $L/M$ by $`\|F\|_1\le L`$. Choose $1/M<c_2/2$. Smooth $W$ by a
nonnegative rotationally invariant kernel of mass one supported on
angular distances at most $r=H\sqrt L$ with $H$ a fixed large constant.
For example use a fixed smooth nonnegative function of
$(1-u\cdot v)/r^2$, positive near zero and zero for arguments at
least $1/4$, then normalize. Take $\tau$ small enough that $r<1$.
The mass before normalization is comparable to $r^2$. On the support
the first and second derivatives of the argument in $u$ have norms
at most $C/r$ and $C/r^2$, so the resulting average $\psi$ has value
and derivatives through order two bounded by $C ML/r^2=CM/H^2$.
Choose $H$ to make this at most $\eta$. The kernel preserves oddness
and contracts the integral norm. Thus (6) applies and gives

```math
c_2L/2\le\|W-\psi\|_1\le 2M\sup_{0\le s\le r}J(s),
\tag{10}
```

since clipping contracts distances and the clipped difference is at
most $2ML$.

For $0<t<\pi$ write $`t_*=\min(t,\pi-t)`$ and
$`m=\lceil r/(2t_*)\rceil`$. Divide a short geodesic of length $s\le r$
into $m$ equal pieces. Each piece can be replaced by two legs of length
$t$ on the sphere. In fact for endpoints at distance $`d\le 2t_*`$,
a unit vector with scalar product $\cos t$ against both exists since
$|\cos t|\le\cos(d/2)$, using the unit bisector and a perpendicular.
Apply the same uniform rotation to the whole path. The truncated absolute
difference is a metric on real values, so $J(s)\le 2mJ(t)$. By (10),

```math
J(t)\ge cL\min(1,t_*/\sqrt L).
```

To cover angles very near $\pi$, take $\psi=0$ in (6), obtaining
$J(\pi)\ge c_2L$ by oddness. From (9) one has
$J(s)\le C s\sqrt L$ by integrating along a uniformly rotated geodesic.
Indeed $F$ is Lipschitz, and Fubini shows that almost every such path
meets its nondifferentiability set in length zero. Now
$J(\pi-s)\ge J(\pi)-J(s)$, so the desired bound also holds for
$0\le s\le c'\sqrt L$ with small absolute $c'>0$. Combining the
bounds gives (1).

## 5. The harmonic range

A spherical polynomial $P$ of degree $n\ge1$ satisfies

```math
\mathbb E |P(u)-P(v)|\le Cnt\|P\|_1
```

at angle $t$. To see this, restrict to a great circle, where the result
is a trigonometric polynomial of degree at most $n$. Convolution against
$2\Phi_{2n}-\Phi_n$ reproduces it, with normalized circle measure and

```math
\Phi_m(x)=\frac{\sin^2(mx/2)}{m\sin^2(x/2)} .
```

Indeed the Fourier coefficients of $\Phi_m$ are $(1-|j|/m)_+$ by the
finite geometric sum. Also $`\|\Phi_m'\|_1\le C m`$. For $|x|\le 1/m$
use the $O(m^2)$ bound from the coefficients. For $1/m<|x|\le\pi$
differentiate the quotient to get $O(|x|^{-2}+m^{-1}|x|^{-3})$ and
integrate. The integral norm of the circle derivative is therefore at
most $Cn$ times the integral norm on the circle. Integrate the derivative
over a segment and average over all rotations to obtain the claim. For
degree zero the left side vanishes.

Now take $t=\sqrt L$. If $`\|F-P\|_1\le L`$, then $`\|P\|_1\le 2L`$ and

```math
cL\le J(\sqrt L)
\le 2\|F-P\|_1+2C n\sqrt L\,L .
```

This proves the first inequality of (2) for sufficiently small $b$.
Use as $P$ the orthogonal projection through degree $\lfloor b/\sqrt L\rfloor$.
The tail after degree $A/\sqrt L$ has integral norm at most its
$L^2$ norm, which is at most $C L/A$. Indeed the spherical harmonics
are complete and the sum of $`j(j+1)\|F_j\|_2^2`$ is bounded by (9),
by integration by parts and Bessel's inequality applied to normalized
gradients of nonconstant harmonics. Take $A$ sufficiently large and
apply the triangle inequality. This gives the other bound in (2)
after reducing $c$, and proves the theorem.
