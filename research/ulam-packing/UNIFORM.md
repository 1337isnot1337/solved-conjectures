# A uniform rounding threshold for Ulam's packing problem

Partial result for https://github.com/1337isnot1337/solved-conjectures/issues/3036.
OpenAI Codex developed the argument. Cinna Davis directs the project.
An independent OpenAI Codex session checked the mathematical argument on
27 December 2026. The construction permits reflections.

Write $B$ for the unit ball of three-dimensional Euclidean space and
$\delta_0=\pi/\sqrt{18}$ for its optimal packing density. A double lattice
places translates of $K$ at the points of a lattice and translates of $-K$
at the points of one other coset. The mean volume per copy is half the
lattice covolume. Invertible affine changes preserve the class of these
packings and their densities, since they conjugate point inversions to
point inversions.

**Theorem.** There is an absolute constant $T$ such that for every
nonempty compact convex set $C$ and every positive $t$ satisfying
$`t\ge T\,\mathrm{diam}(C)`$, the outer parallel body $C+tB$ has a
double-lattice packing of density at least $\delta_0$. The inequality is
strict if $C+tB$ is not an ellipsoid. The set $C$ may be lower dimensional
or asymmetric.

After translating and making an invertible linear change, normalize the
support function $h$ of the parallel body to have mean one and vanishing
spherical harmonics of degrees one and two. In the normalization constructed
below, the packing density is at least

```math
\delta_0\bigl(1+c\lVert h-1\rVert_1\bigr)
```

for an absolute $c>0$. All integrals on the sphere use probability area
measure $\sigma$.

## Scope

Kallus proves local minimality for centrally symmetric solids in
https://arxiv.org/pdf/1212.2551#page=17 and treats fixed directions of
Minkowski addition in Theorem 3 of
https://msp.org/gt/2015/19-1/gt-v19-n1-p07-p.pdf#page=11.
The latter theorem permits the interval of parameters to depend on the
direction. Here the same threshold works for every summand of diameter
at most one, even as the summand varies with the parameter. The argument
uses Kallus's contact configuration and his nonvanishing lemma. Its two
estimates compare the decrease in the mean volume of a packing cell and
the volume deficit of the parallel body to the same integral.

This leaves open both the case of arbitrary bodies in a neighborhood of the
ball and the global conjecture at
https://www.proofatlas.ai/open-problems/#problem-ulam-packing-conjecture-for-the-ball.
For example, polytopes can approach the ball, but a polytope cannot have
a positive-radius ball as a Minkowski summand. A vertex of a polytope has
many supporting normals, whereas an inscribed ball tangent there would
have to share all of them.

## 1. Choosing twelve directions

Put $b=\sqrt{2/3}$. In the horizontal plane take the vertices
$y_1,y_2,y_3$ of an equilateral triangle of side one centered at zero.
Use the following twelve unit vectors $X$ in three dimensions, the contacts
of a ball in hexagonal close packing.

* The six horizontal vectors are the ordered differences $y_i-y_j$ for
  distinct indices.
* The other six are $x_i^\pm=y_i\pm b e_3$.

For a continuous function $f$ on the sphere with mean zero and no
components in degrees one and two, there is a rotation $R$ such that

```math
\frac1{12}\sum_{x\in X} f(Rx)\le -a\lVert f\rVert_1
\qquad (a>0\ \text{absolute}).
\tag{1}
```

To see this, let $M_s$ average over the circle of unit vectors having
inner product $s$ with the argument. Condition a uniform rotation on
$R x_1^+=u$. The conditional mean of the sum in (1), without the factor
$1/12$, is $Sf(u)$, where

```math
S=I+A,\qquad
A=4M_{1/2}+2M_0+M_{-1/3}+2M_{-1/2}+2M_{-5/6}.
```

We claim that $S$ is bounded below in $L^1$ on this subspace. Every
$M_s$ in the sum is a contraction in $L^1$. Each product $M_sM_v$
has an integrable zonal kernel. Indeed, starting at a pole, the final
inner product with that pole has the distribution of

```math
sv+\sqrt{(1-s^2)(1-v^2)}\cos\theta
```

for uniform $\theta$ on the circle. Both parameters are strictly between
$-1$ and $1$, so the distribution has a density. Approximate that density
in $L^1$ by continuous functions. The corresponding integral operators
converge in $L^1$ operator norm by rotation invariance and Fubini. Each
continuous kernel gives a compact operator by equicontinuity on the
image of the unit ball. Thus $A^2$ is compact.

If the claimed bound failed, we could find $f_j$ in the stated subspace
with $\lVert f_j\rVert_1=1$ and $Sf_j\to0$ in $L^1$. Then
$f_j-A^2f_j=(I-A)Sf_j\to0$. A subsequence converges in $L^1$ to a
unit vector $f$ in the same subspace with $Sf=0$. The circle averages
are self-adjoint under integration against continuous test functions.
On a degree $\ell$ spherical harmonic, $M_s$ acts by the Legendre
polynomial $P_\ell(s)$, normalized by $P_\ell(1)=1$. By Kallus's
Lemma 2 in https://msp.org/gt/2015/19-1/gt-v19-n1-p07-p.pdf#page=13,
the corresponding multiplier of $S$ vanishes only in degrees one and
two. Testing against all harmonics now gives $f=0$ by density of
polynomials in the continuous functions, a contradiction.

Consequently $\lVert Sf\rVert_1\ge c_1\lVert f\rVert_1$ for some
$c_1>0$. The integral of $Sf$ vanishes, so its minimum is at most
$-\lVert Sf\rVert_1/2$. Some rotation realizes a sum at most this
conditional average, proving (1) with $a=c_1/24$.

## 2. The cost of the packing cell

We include a derivation of the bound from Kallus's Lemma 1, with the
determinant estimate written as an arithmetic-geometric mean inequality.
Suppose $h$ is the support function of $K$ and is uniformly close to
one. Orient the body relative to $X$ and put

```math
r(u)=\tfrac12(h(u)+h(-u)),\qquad
r=\tfrac16\sum_{u\text{ horizontal}}r(u),\qquad
m=\tfrac16\sum_{i,\pm}h(x_i^\pm).
```

There is a unique symmetric horizontal matrix $D$ with
$u^{\mathsf T} D u=r(u)$ in the three unoriented horizontal directions.
Indeed, a binary quadratic form that vanishes on three distinct lines
vanishes identically. Then $D$ is close to the identity and
$\mathrm{tr}(D)=2r$, by the symmetry of the three lines.

In each layer use the lattice generated by $2D(y_1-y_2)$ and
$2D(y_1-y_3)$. For each sign choose a horizontal translation $w_\pm$
and a height $H_\pm$ by solving the three equations

```math
(2D y_i+w_\pm\pm H_\pm e_3)\cdot x_i^\pm=2h(x_i^\pm).
\tag{2}
```

The rows in the unknowns are $(y_i,b)$, a nonsingular system. At the
ball, $w_\pm=0$ and $H_\pm=2b$. Write $v_i^\pm$ for the vector on the
left before taking its dot product. Add $v_1^+-v_1^-$ as the third
lattice generator. At lattice sites place $K$, and on the coset
translated by $v_1^+$ place $-K$.

In each layer the six neighboring pairs are separated by support planes
normal to the horizontal directions, by the definition of $D$. The
neighbors of $K$ in the next layers have relative positions $v_i^\pm$,
since the differences within each triple belong to the horizontal
lattice. Equation (2) separates each pair by a support plane of normal
$x_i^\pm$. Translation and point inversion cover all copies. At the
ball every other pair has distance strictly greater than two. This
persists for sufficiently small $\lVert h-1\rVert_\infty$. Indeed, the
basis varies continuously, its least singular value stays bounded below,
and the offset stays bounded, so only finitely many integer coefficients
can give a distance below three. This proves admissibility.

Since $\sum_i y_i=0$ and $\sum_i y_i y_i^{\mathsf T}=I_2/2$, summing
(2) gives $b(H_++H_-)=4(m-r/3)$. The horizontal cell area is
$2\sqrt3\det D$. Hence the mean volume per copy, divided by the
corresponding value $4\sqrt2$ for balls, is

```math
\frac{2\sqrt3\det D\,(H_++H_-)}{8\sqrt2}
= \det D\,\frac{3m-r}{2}
\le r^2\,\frac{3m-r}{2}
\le \left(\frac{r+m}{2}\right)^3.
\tag{3}
```

The last step uses the three positive numbers $r,r,(3m-r)/2$. The
quantity $(r+m)/2$ is the mean of $h$ over the twelve contacts. With
$f=h-1$ as in (1), we may therefore choose an orientation whose mean
volume per copy is at most $4\sqrt2(1-a\lVert f\rVert_1)^3$.

## 3. A bound at supporting planes

Let $L\subseteq 2B$ be a nonempty compact convex set, with support
function $k$. For each $u$ let $q(u)$ be the largest length of the
component perpendicular to $u$ among points of $L$ with dot product
$k(u)$ against $u$. The maximum exists and is upper semicontinuous by
compactness. We claim that

```math
\int q^2\,d\sigma\le 512\int |k-1|\,d\sigma.
\tag{4}
```

Fix $0<\lambda\le2$. At a point where $q(u)\ge\lambda$, take a
maximizing point $k(u)u+q(u)e$, with $e$ a unit tangent vector.
On the annulus of spherical distances $\lambda/8\le s\le\lambda/4$
about $u$, one third of the directions $v=u\cos s+z\sin s$ have
$z\cdot e\ge1/2$. In these directions,

```math
k(v)-k(u)\ge -s^2+\tfrac25\lambda s
\ge \tfrac3{20}\lambda s \gt \lambda^2/64.
```

Here $k(u)\le2$ and $\sin s\ge4s/5$ on this range. Either
$|k(u)-1|\ge\lambda^2/128$, or at least a third of the annulus lies
in the set $E_\lambda$ where $|k-1|\ge\lambda^2/128$. Annular
averaging preserves the integral. Integrating the preceding alternative
over $u$ yields

```math
\sigma(q\ge\lambda)\le 4\sigma(E_\lambda).
```

Integrate against $`2\lambda\,d\lambda`$ from zero to two and use
$q\le2$ to obtain (4). No differentiability of $k$ is required.

Now suppose $K=(1-\eta)B+\eta L$ for $0<\eta\le1/4$, with $L$ as
above, and let $h=1+\eta(k-1)$ have mean one. The radial function
$\rho$ of $K$ at $u$ is at least the radial extent of the ball of
radius $1-\eta$ centered at $\eta(k(u)u+q(u)e)$, which lies in $K$.
This ball contains the origin. Intersecting it with the ray gives

```math
0\le h(u)-\rho(u)
\le (1-\eta)-\sqrt{(1-\eta)^2-\eta^2q(u)^2}
\le \frac{\eta^2q(u)^2}{1-\eta}.
```

The volume radius therefore satisfies

```math
\left(\frac{\mathrm{vol}(K)}{\mathrm{vol}(B)}\right)^{1/3}
=\left(\int \rho^3\,d\sigma\right)^{1/3}
\ge\int\rho\,d\sigma
\ge1-\frac{512\eta}{1-\eta}\lVert h-1\rVert_1.
\tag{5}
```

## 4. Normalization and conclusion

First translate $C$ to contain zero and divide the parallel body by $t$.
We now have $K_0=B+C_0$ with $0\in C_0\subseteq\epsilon B$, where
$\epsilon=\mathrm{diam}(C)/t$.

Minimize the mean support of $A K_0$ over determinant-one matrices.
By polar decomposition we may choose $A$ positive definite and
symmetric. The mean support is at least

```math
\int |Au|\,d\sigma(u)\ge \int u^{\mathsf T}Au\,d\sigma(u)
=\mathrm{tr}(A)/3\ge1.
```

The last bound is sharp only for $A=I$. At the identity the objective is
at most $1+\epsilon$. These bounds give a compact sublevel set in the
positive definite determinant-one matrices, so there is a minimizer with
mean support $\mu$. They also force $A\to I$ uniformly as
$\epsilon\to0$. Indeed any limiting tuple of eigenvalues has product
one and sum at most three.

Write $p$ for the support of $A K_0$. For any traceless symmetric $Z$,
the mean support of $e^{sZ}A K_0$ is

```math
\int p(v)|e^{-sZ}v|^{-4}\,d\sigma(v).
```

This follows by changing directions by $v=e^{sZ}u/|e^{sZ}u|$. The
inverse spherical Jacobian is $|e^{-sZ}v|^{-3}$ by the transformation
of volumes of radial cones, and homogeneity contributes one more
inverse power. Differentiating at the minimum gives
$`\int p(v)v^{\mathsf T}Zv\,d\sigma(v)=0`$, exactly the degree-two
condition. Set $`a_0=3\int v p(v)\,d\sigma(v)`$ and put

```math
K=(A K_0-a_0)/\mu,\qquad h(u)=(p(u)-a_0\cdot u)/\mu.
```

The degree-one component also vanishes, the mean is one, and $h\to1$
uniformly as $\epsilon\to0$.

It remains to keep a large ball summand after this normalization. Fix
$\eta>0$ so small that $\eta\le1/4$ and $512\eta/(1-\eta)\le a/2$.
For sufficiently small $\epsilon$ the ellipsoid $AB/\mu$ has
$(1-\eta)B$ as a Minkowski summand. To verify this, extend its support
function $u\mapsto |Au|/\mu$ homogeneously. On the tangent planes of
the unit sphere its Euclidean Hessian converges uniformly to the
identity. Subtracting $(1-\eta)|u|$ leaves a positive semidefinite
Hessian there, with zero radial row and column by homogeneity. The
difference is convex on every line missing the origin and hence on
every line by continuity. A finite convex positively homogeneous
function is a support function. This proves the summand assertion.

It follows that $K=(1-\eta)B+\eta L$. Shrinking the absolute upper
bound on $\epsilon$ again ensures $\lVert h-1\rVert_\infty\le\eta$,
so $k=1+(h-1)/\eta$ is at most two and $L\subseteq2B$. Also ensure
the uniform closeness required in Section 2.

Write $d=\lVert h-1\rVert_1$. By (3) and (5), the constructed density
divided by $\delta_0$ is at least

```math
\left(\frac{1-ad/2}{1-ad}\right)^3\ge1+3ad/2,
```

where $ad<1$ by choosing $\epsilon$ small enough. If $d=0$ then $K=B$
by continuity and the original parallel body is an ellipsoid. Undoing
the affine map proves the theorem with $T$ the reciprocal of the
resulting absolute upper bound on $\epsilon$.
