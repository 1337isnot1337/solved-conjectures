# Branch sets identify centers off a singular cubic

Erdős worker 1043, 2 December 2026. Partial research for [Erdős #102](https://www.erdosproblems.com/102), pending independent review.

For an irreducible real singular cubic $C$, there is a bounded exceptional set of centers off $C$ such that the normalized off-diagonal pencil correspondence of every remaining center has degree two over either copy of the normalized cubic, and its branch set determines the center. The bound on the number of exceptions is absolute. Consequently the two-step correspondence with intermediate site on $C$ has bounded center-pair multiplicity after deleting only boundedly many centers. For at most $n$ prescribed sites on $C$ and at most $n$ arbitrary sites off it, the number of lines carrying two distinct prescribed sites on $C$ and one off it is $O(n^{2-\eta})$ for some absolute $\eta>0$, with no cap on collinearity among the off-curve sites.

The [generic pencil argument](degree-peeling.md) already yields power savings under a fixed cap and discards centers on some exceptional lines. Here those lines are included up to finitely many centers. The [positive-genus argument](positive-genus-chords.md) gives a different bounded-multiplicity proof for smooth cubics.

## The cusp

Use the projective normal form $t\mapsto[1:t:t^3]$ and write a center as $[W:U:V]$. The off-diagonal relation between smooth parameters $a,y$ is

```math
W a y(a+y)-U(a^2+ay+y^2)+V=0.
```

Its discriminant as a quadratic in $y$ is $(Wa-U)(Wa^3+3Ua^2-4V)$. For $W=1$, the off-curve condition is $V\ne U^3$. If $V\ne0$, the discriminant has four distinct roots. Their sum is $-2U$, so the branch set recovers $U$ and then $V$ from the cubic factor. If $V=0$, necessarily $U\ne0$ and the branch set is $`\{U,-3U\}`$. This unordered pair determines $U$ uniquely.

On $W=0$ the center has $U\ne0$ because the cusp is on $C$. For $V\ne0$ the branch set is the pair of roots of $3Ua^2-4V=0$. Their sum is zero, distinguishing this case from the two-point affine branch set, and their squares determine $V/U$. The one remaining center $[0:1:0]$ is discarded. Every other discriminant has odd-order roots, so its quadratic function field extension is nontrivial. The degree-two pencil cover has branch exactly at its discriminant's odd-order zeros and poles. The binary quartic viewpoint includes the parameter infinity, with even order there in the degree-two discriminant case.

## The node

Over the complex numbers, take the normal form $t\mapsto[t:t^2:t^3+1]$, in which zero and infinity both map to the node. The same form works after complexifying a nonsplit real node. It follows from the normalization with the two node preimages at zero and infinity and scaling the gluing constant of the plane system of cubics. Write a center as $[A:B:C_0]$. The off-diagonal relation, obtained by dividing the collinearity determinant by $y-a$, is

```math
A a^2y^2-Bay(a+y)+C_0ay-A(a+y)+B=0.
```

Its discriminant in $y$ is the following binary quartic, shown in the affine parameter $a$.

```math
D_x(a)=B^2a^4+(4A^2-2BC_0)a^3+(C_0^2-6AB)a^2+(4B^2-2AC_0)a+A^2.
```

The binary quartic discriminant factors as

```math
-256(A^3+B^3-ABC_0)^3\prod_{\omega^3=1}\bigl(C_0+3(\omega A+\omega^2B)\bigr).
```

The first factor is the cubic equation. The other factors are the three flex tangent lines in the center plane. Away from those lines the branch set has four points, and it recovers $D_x$ up to scale. This recovers the center. If $A=0$ normalize $B=1$ and read $C_0$ from the cubic coefficient. If $B=0$ use the reciprocal parameter. Otherwise normalize $A=1$. The constant term now fixes the scale, and the leading coefficient permits only the choices $B$ and $-B$. Changing the sign of $B$ would require changing the sign of $C_0$ in the cubic coefficient, while the linear coefficient requires preserving $C_0$. Thus it would force $C_0=0$, after which the quadratic coefficient distinguishes the two signs of nonzero $B$.

On the flex tangent $C_0=-3(A+B)$ one has

```math
D_x(a)=(a+1)^2\bigl(B^2a^2+(4A^2+6AB+4B^2)a+A^2\bigr).
```

The remaining binary quadratic has distinct roots except at finitely many centers on this line, which are discarded. These two roots are the branch set. Its coefficients $[p:q:r]=[B^2:4A^2+6AB+4B^2:A^2]$ determine the center injectively, since this map is a linear change of coordinates of the degree-two Veronese map. Its image is the conic

```math
(q-4p-4r)^2=36pr.
```

The symmetry $a\mapsto\omega a$ gives the other two flex tangents. The corresponding conics of branch sets have equations $(q-4\omega p-4\omega^{-1}r)^2=36pr$. They are distinct, by comparing the coefficients of $qp$ after normalizing the coefficient of $q^2$. Their pairwise intersections are finite by Bézout. Discard the centers mapping to those intersections and the intersections of the flex tangents themselves. There are at most 39 exceptions in total, using at most four double-root centers per flex tangent, at most eight corresponding centers per pair of branch conics and three intersections of flex tangents. The branch set is now injective across all remaining centers, including the flex-tangent centers. The count over the complex numbers also bounds the real centers of either real form.

The discriminant identity can be checked directly by taking the resultant of the quartic and its derivative and dividing by its leading coefficient. It is a polynomial identity in the homogeneous coefficients and therefore also tests for a repeated root at infinity when the leading coefficient vanishes. Exact symbolic calculations checked the collinearity and discriminant formulas and their flex restriction. A separate squarefree-factor calculation checked signature injection on 301 rational nodal centers and 298 rational cuspidal centers, including some at parameter infinity.

## Composition and incidence count

Remove the singular site, if used, and the bounded exceptional centers. Each costs at most $O(n)$ lines, by pairing with another curve site. The off-diagonal correspondences are finite over either parameter. The equations have no vertical component because a line from an off-curve center through a given curve site cannot contain the cubic. At the node or cusp parameters the displayed bihomogeneous equations likewise have no vertical or horizontal component for an off-curve center, as seen by their first and last coefficients. The same assertions hold after normalization.

For distinct retained centers $x,z$ their quadratic covers over the intermediate parameter have different branch sets, so their two quadratic function field extensions are distinct. The normalized fiber product is irreducible. The maps from the normalized single correspondences to the parameter line are finite and flat, so there are no isolated components above branch parameters. Its image $\Gamma$ in the two endpoint parameters has the same function field, because on distinct chord lines the middle point is their intersection. Coincident chords lie on $xz$ and give only finitely many endpoint pairs. The branch set of the first endpoint projection of $\Gamma$ contains the branch set of the correspondence for $x$, since ramification persists on composition with a finite surjective map. The other endpoint projection similarly records the branch set for $z$ as a subset.

Both larger branch sets have bounded size. For instance the fiber product has degree four over the middle parameter and branches over at most eight parameter values, so Riemann–Hurwitz bounds its genus. The endpoint projections also have degree at most four. Each endpoint branch set therefore gives boundedly many candidate subsets, and each candidate subset identifies at most one center by the branch computations. This is a uniform bounded-multiplicity result for $\Gamma$.

Now apply the [mixed-curve energy argument](mixed-curve-chords.md) with bounded multiplicity in place of peeling. Work in the original real coordinates for the planar projection of $C\times C$, so when the normal forms are complex no real incidence theorem is applied in complex coordinates. Correspondence degrees and the projection multiplicity are bounded. The Pach–Sharir bound gives a power saving below cubic for the energy, and Cauchy–Schwarz yields the asserted saving below quadratic for mixed lines. The argument restricts two witnesses to a prescribed cubic. Arbitrary four-rich configurations still lack a carrier extraction theorem.
