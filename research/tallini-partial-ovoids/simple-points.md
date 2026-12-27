# A conic from the points on no trisecant

This is the plane lemma for [Question 10.3](https://github.com/1337isnot1337/solved-conjectures/issues/3100). Call a point of a plane set **simple** if no line through it contains three or more points of the set. A tangent at a simple point means a line containing just that one point of the set.

**Theorem.** Let $`q\ge 10^6`$ be an odd prime power. Suppose that $`S\subseteq\mathrm{PG}(2,q)`$ has $`q+2-t`$ points with $`t\ge0`$. If at least $`13q/25+8t^2`$ of its points are simple, then all of $`S`$ lies on one nonsingular conic over $`\mathbb F_q`$.

The issue is which size governs the tangent degree. Deleting every nonsimple point first could leave an arc only slightly larger than half the plane order. The argument below uses all of $`S`$ to compute the tangent products and uses just the simple points for interpolation. This adapts Segre's lemma of tangents and his dual curve method for arcs. See [Ball and Lavrauw, Lemma 10 and Theorem 11](https://arxiv.org/pdf/1705.10940#page=9).

## The sign at an intersection

Let $`A`$ be the simple points, $`g=|A|`$. Each $`a\in A`$ lies on exactly $`t`$ tangents since the other $`q+1-t`$ points of $`S`$ give distinct secants through $`a`$. In the dual plane write $`L_a`$ for the line parametrizing all lines through $`a`$. Take a degree-$`t`$ binary form $`F_a`$ on the underlying vector space of $`L_a`$ with one simple zero at each tangent. Here and below all forms initially have coefficients in $`\mathbb F_q`$. For distinct $`a,b\in A`$, take any vector $`u_{ab}`$ representing the line $`ab`$ and put

```math
 r_{ab}=\frac{F_a(u_{ab})}{F_b(u_{ab})}.
```

These are nonzero and independent of the representative. We claim that for any distinct $`a,b,c\in A`$,

```math
 r_{ab}r_{bc}r_{ca}=-1.
```

In primal coordinates with $`a,b,c`$ the three coordinate points, use dual coordinates $`U,V,W`$. All other points $`(x,y,z)`$ of $`S`$ have nonzero coordinates. On $`L_a`$, given by $`U=0`$, the forms $`yV+zW`$ from the other $`q-1-t`$ points outside the triangle have distinct zeros. Along with the tangents these zeros give the whole projective line except the two coordinate directions. Thus

```math
 F_a(0,V,W)\prod_{S\setminus\{a,b,c\}} (yV+zW)
       = c_a(V^{q-1}-W^{q-1}), \qquad c_a\ne0 .
```

Evaluating at the $`W`$ and $`V`$ coordinate points gives $`F_a(u_{ab})/F_a(u_{ac})=-\prod y/z`$ when these representatives are the unit vectors. The two cyclic expressions multiply with this to give the claimed sign. The calculation also shows that $`t=0`$ is impossible, because constant forms have product of ratios one.

Fixing one point of $`A`$ and rescaling all other forms relative to it now gives

```math
 F_a(u_{ab})=-F_b(u_{ab})
```

for every pair. The triangle identity gives the equations for pairs avoiding the fixed point.

## Interpolating the squares

There is a homogeneous form $`H`$ of degree $`2t`$ in the dual plane with restriction $`F_a^2`$ on every $`L_a`$. Indeed the required forms agree at intersections and no three of these lines are concurrent. Impose the lines one by one. After imposing $`k`$ lines, the discrepancy on a new line vanishes at its $`k`$ distinct intersections with them. If $`k\le2t`$, divide by the product of the restricted equations of those lines, extend the quotient to a form on the plane and add the extension times the product of the line equations, taking the discrepancy as desired minus current. For $`k>2t`$ the discrepancy is zero.

No $`L_a`$ divides $`H`$. Over the algebraic closure, $`H`$ cannot be a square. Otherwise a square root would restrict to $`\epsilon_a F_a`$ with $`\epsilon_a=\pm1`$. Agreement at intersections would force $`\epsilon_a=-\epsilon_b`$ for every pair, which is impossible on a triangle.

## An odd-multiplicity component

Choose a geometric irreducible factor $`C`$ of odd multiplicity and degree $`d`$. Its multiplicity is one, since its restriction to any $`L_a`$ has positive degree and each zero of $`H|_{L_a}`$ has multiplicity exactly two. Write $`H=CJ`$. By Bézout the distinct common points of $`C`$ and $`J`$ number at most $`d(2t-d)`$, with zero if $`J`$ is constant. Each such point on a line $`L_a`$ represents a tangent to $`S`$ at $`a`$, so it lies on no other $`L_b`$ in this family.

Discard the lines meeting this common zero set. At least

```math
 g-d(2t-d)\ge g-t^2\ge 13q/25+7t^2
```

remain. On each remaining line all roots of $`C`$ have multiplicity two and are rational, since they are roots of $`F_a`$. In particular $`d`$ is even. These $`d/2`$ points per line are distinct across the lines. The factor $`C`$ is defined over $`\mathbb F_q`$ up to scaling. Indeed, a distinct Frobenius conjugate would divide $`J`$ and contain all those rational points, contrary to the choice of lines. Normalize any one nonzero coefficient to one.

Apply the Aubry–Perret bound for absolutely irreducible plane curves, [Hou and Iezzi, equation (1.2)](https://aiezzi.it/documents/art4.pdf#page=1). It allows singular curves. We obtain

```math
 \frac d2\big(g-d(2t-d)\big)
 \le q+1+(d-1)(d-2)\sqrt q .
```

For $`d\ge4`$ this gives

```math
 g\le f(d)+d(2t-d),\qquad
 f(d)=\frac{2(q+1)}d+2d\sqrt q .
```

If $`4\le d\le\sqrt q/8`$, convexity gives $`f(d)\le\max(f(4),f(\sqrt q/8))\le 51q/100`$, using $`\sqrt q\ge1000`$. This contradicts $`g-t^2\ge13q/25`$. If $`d\ge\sqrt q/8`$, the first term of $`f(d)`$ is at most $`17q/1000`$. Since $`d\le2t`$ and the hypothesis gives $`t\le\sqrt q`$ (use $`8t^2\le g\le q+2`$),

```math
 2d\sqrt q+d(2t-d)\le 4t\sqrt q\le q/2+8t^2.
```

This contradicts $`g\ge13q/25+8t^2`$ as well. Thus $`d=2`$, so $`C`$ is a nonsingular conic. Each retained line is tangent to it, and the corresponding primal points belong to its dual conic $`K`$. Duality here is the ordinary duality of a nonsingular quadratic form in odd characteristic, given by its inverse matrix.

Finally $`K`$ contains at least $`g-t^2>(q+3)/2`$ simple points. If any point of $`S`$ lay outside $`K`$, each line through it could contain at most one of these simple points, since otherwise neither would be simple. An off-conic point lies on at most two tangents, since the pencil line meets the dual conic in at most two points. The conic has $`q+1`$ points, so at most $`(q+3)/2`$ lines through the outside point meet it. This is a contradiction. Hence all of $`S`$ lies on $`K`$.
