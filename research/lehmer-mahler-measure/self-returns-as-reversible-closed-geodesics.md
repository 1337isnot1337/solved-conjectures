# Counting marked self-returns by reversible closed geodesics

For a lift $`A`$ of a marked axis let $`p_A`$ be its integral binary
plane projector. The involution $`j_A=2p_A-1`$ in the component group
$`\Gamma`$ fixes exactly $`A`$. It is proper since its negative
eigenspace is the four-dimensional quaternion plane. It preserves
the sheet, and $`Z_\Gamma(j_A)=\Gamma_A`$ since preserving the axis
preserves both orthogonal subspaces.
[Integral projectors](integral-norm-plane-projections-and-explicit-collars.md#1-integral-maps-between-the-two-planes).

For distinct ultraparallel lifts $`A,B`$ at distance $`\Delta`$ the two
involutions act on the complete common perpendicular as reflections
in the two feet. The product $`g=j_Bj_A`$ translates along that line
by $`2\Delta`$ and $`j_Agj_A=g^{-1}`$. A self-return corresponds
precisely to a pair of conjugate canonical involutions. This is
the marked-source instance of the common-perpendicular correspondence
in Parkkonen and Paulin's generalization of Sarnak's reciprocal-geodesic
count. Their indices accounting for involutions with the same fixed
set are one for these canonical involutions.
[Parkkonen–Paulin, Proposition 3.3 and equations (5)–(7)](https://arxiv.org/pdf/2505.07738#page=11).

## Multiplicity of a fixed conjugacy class

Let $`\mathscr R_{\rm self}(2T)`$ be the actual product conjugacy
classes across components with conjugate canonical factors and
translation length at most $`2T`$. Count each class once, including
imprimitive products. The weighted ordered self-return count satisfies
```math
 N_{\rm self}(T)=\sum_{[g]\in\mathscr R_{\rm self}(2T)}m(g),\qquad
                  0\lt m(g)\le2.                                         \tag{RV1}
```
Fix the product $`g`$. Its centralizer acts on its oriented axis by
translations, with finite kernel $`K`$ and image $`\ell_0\mathbb Z`$,
$`\ell_0>0`$. The kernel lies in a compact stabilizer; bounded axis
displacements put the elements in a compact set before intersecting
the discrete group. The image contains the translation of $`g`$.

Choose an eligible reversal $`j_0`$ with center $`x_0`$ on the axis.
All reversing elements lie in $`Z_\Gamma(g)j_0`$. At translation
index $`n`$ their center is $`x_0+n\ell_0/2`$, with at most $`|K|`$
elements there. Keep precisely the involutions $`j`$ for which
$`j,gj`$ are conjugate canonical marked involutions. The corresponding
factorizations of the fixed $`g`$ are taken modulo $`Z_\Gamma(g)`$.
A translation through $`\ell_0`$ shifts a center by that amount, so
a half-open period contains two possible centers. The remaining
conjugations at each center are by $`K`$. The ordered-pair stabilizer
is its stabilizer in $`K`$, since a commuting translation fixes the
center. Hence $`m(g)`$ equals the number of eligible involutions at
the two positions divided by $`|K|`$, proving RV1.
[Ordered-pair weights](common-perpendiculars-and-normal-directions.md).

## Arithmetic restrictions on the reversible lengths

Write $`d=[F:\mathbb Q]\ge2`$ and fix the integral component lattice
$`M`$. The expanding eigenvalue $`\Lambda=e^{2\Delta}`$ is an
algebraic unit. Both involutions act as the identity on $`M/2M`$,
so $`(g-1)/2`$ is integral on $`M`$. Consequently
```math
 (\Lambda-1)/2\in O_{\mathbb Q(\Lambda)},\qquad
 \eta=\frac{\Lambda+\Lambda^{-1}-2}{4}=\sinh^2\Delta
                 \in O_{\mathbb Q(\Lambda)} .                          \tag{RV2}
```
The second conclusion follows by squaring the first element and
dividing by the unit $`\Lambda`$.

For the binary compression $`C`$ between the two planes, the
primary eigenvalues of $`C^*C-1`$ are $`\eta>0`$ and
$`\cos^2\theta-1\in[-1,0]`$. At every compact place the eigenvalues
lie in $`[-1,0]`$. Thus $`F(\eta)`$ has degree one or two over $`F`$,
is totally real, and has exactly one embedding at which $`\eta`$ is
positive. Every embedding of $`\mathbb Q(\eta)`$ extends to
$`[F(\eta):\mathbb Q(\eta)]`$ embeddings of $`F(\eta)`$. Hence
$`F(\eta)=\mathbb Q(\eta)`$. Every other conjugate of $`\eta`$ lies
strictly between $`-1`$ and zero, since neither rational endpoint
can be a conjugate of $`\eta>0`$. At least one such embedding exists
by $`d\ge2`$. The polynomial $`X^2-(2+4\eta)X+1`$ has negative
discriminant there, so it is irreducible over this totally real field.
It follows that $`\Lambda`$ is a Salem number of degree exactly $`2d`$
or $`4d`$. When the quaternion projection has rank one, the second
primary eigenvalue of $`C^*C-1`$ vanishes, giving $`\eta\in F`$ and
degree $`2d`$.

For the [icosian first shell](first-perpendicular-return-in-the-icosian-model.md),
$`\cosh\Delta=1+2\phi`$ yields $`2+4\eta=18+32\phi`$. The doubled
perpendicular gives the Salem polynomial
$`X^4-68X^3-122X^2-68X+1`$ and one ordered perpendicular orbit of
weight $`1/120`$. Distinct conjugacy classes can share a polynomial
in general. By RV1 it suffices for the [self-return mass criterion](common-perpendiculars-and-normal-directions.md#simultaneous-collars-from-self-returns-alone)
to bound these reversible classes at twice the cutoff used there.
Such a bound uniform in the field remains open.

## A larger separation for the whole marked family

Let $`t_{\mathbb Z}([0,1])`$ denote the infimum of
$`\|P\|_{[0,1]}^{1/k}`$ over nonzero integer polynomials of positive
degree $`k`$. For any sequence of distinct marked lifts in a common
component of the AX models with bounded original Salem measure and
trace degree $`d\to\infty`$,
```math
 \liminf_{d\to\infty}(\cosh\Delta)^{1/d}
          \ge t_{\mathbb Z}([0,1])^{-1}>2.36582 .                      \tag{RV3}
```
The numerical inequality uses the reported integer Chebyshev constant
upper bound $`0.4226846976`$. AX1 gives eventual ultraparallelism for
both self-translates and cross-returns.
[Niedbala Giraudin, Theorem 1 and Corollary 3](https://arxiv.org/abs/2610.00386v3).
[Projection identities AX2–AX5](integral-norm-plane-projections-and-explicit-collars.md).

Fix an integer polynomial $`P`$ of degree $`k`$ with $`s=\|P\|_{[0,1]}<1`$.
Put $`h=\cosh\Delta`$, $`\alpha=h^2`$, and let $`\gamma=\cos^2\theta`$
be the other primary eigenvalue of $`C^*C`$. This operator preserves
the first binary lattice since it restricts the product of the first
and second integral projectors, in that order.

If $`\alpha\notin F`$ then $`[\mathbb Q(\eta):\mathbb Q]=2d`$ with
$`\eta=\alpha-1`$, as above. For $`2d>k`$ the algebraic integer
$`P(-\eta)`$ is nonzero. Its compact factors have magnitude at most
$`s`$, and its primary factor has magnitude at most $`C_P h^{2k}`$.
Its absolute norm therefore gives $`1\le C_P h^{2k}s^{2d-1}`$.

If $`\alpha\in F`$, then $`\gamma\in O_F`$ is in $`[0,1]`$ at every
embedding. Either $`\gamma=0`$ or its nonzero integer norm forces
$`\gamma=1`$. In AX2–AX4, $`U,V\in\mathfrak d_{E/F}^{-1}`$ are the
relative norms of the two coefficients of the binary projection:
```math
 \alpha+\gamma=2(U_0+V_0),\qquad
 \alpha\gamma=(U_0-V_0)^2,\qquad
 \sqrt{U_\tau}+\sqrt{V_\tau}\le1\quad(\tau\ne0).
```
Write $`R=N\mathfrak d_{E/F}`$.

- For $`\gamma=0`$, we have $`U=V`$, $`U_0=h^2/4>1/4`$, and
  $`U_\tau\in[0,1/4]`$ elsewhere. Hence $`\mathbb Q(U)=F`$ by the
  unique exceptional embedding. Symmetry in $`X,1-X`$ gives
  $`P(X)P(1-X)=Q(X(1-X))`$ with $`Q\in\mathbb Z[X]`$ of degree $`k`$.
  On $`[0,1/4]`$ the norm of $`Q`$ is at most $`s^2`$. For $`d>k`$,
  $`Q(U)\ne0`$ lies in $`\mathfrak d_{E/F}^{-k}`$. Hence
  $`R^{-k}\le |NQ(U)|\le C'_P h^{2k}s^{2(d-1)}`$.
- For $`\gamma=1`$, put $`w=U-V`$. Then $`w_0^2=h^2`$ and
  $`z=(1+w)/2`$ satisfies $`z^2=U`$ by the trace identity. Every
  compact value of $`z`$ lies in $`[0,1]`$, since $`|U_\tau-V_\tau|\le1`$.
  The primary value is outside that interval, so $`\mathbb Q(z)=F`$.
  Each finite valuation of $`z`$ is bounded below by minus half the
  corresponding discriminant valuation. Thus for $`d>k`$ we have
  $`R^{-k/2}\le |NP(z)|\le C''_P h^k s^{d-1}`$.

All constants depend only on $`P`$. Since $`R=\exp(o(d))`$ at bounded
Salem measure, all cases give $`\liminf h^{1/d}\ge s^{-1/k}`$.
Optimizing over fixed polynomials proves RV3. For each fixed
$`1<b<t_{\mathbb Z}([0,1])^{-1}`$ the whole packet eventually admits
disjoint open tubes of radius $`\tfrac12\mathop{\rm arcosh}(b^d)`$.
This improves the previous base $`\sqrt5`$ for $`\cosh\Delta`$. The
resulting radius grows linearly with trace degree; the counting
problem at discriminant scale remains open.
[Relative discriminant bound](relative-lvalue-damping.md).
