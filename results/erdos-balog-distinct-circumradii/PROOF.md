# The minimum number of distinct circumradii

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. Statements

Let $`P`$ be a set of $`n`$ distinct points of the real Euclidean plane. Assume throughout that no line contains all of $`P`$ and no circle contains all of $`P`$. Let $`\mathcal R(P)`$ be the set of circumradii of its noncollinear triples and put $`R(P)=|\mathcal R(P)|`$. Equivalently, count the distinct radii of circles containing at least three points of $`P`$. We allow collinear triples and concyclic quadruples.

Write $`m=n-1`$. For a positive integer $`N`$ put

```math
b(N)=\left\lceil\frac N2\right\rceil-\mathbf 1_{3\mid N}.
```

**Minimum and equality.** For all sufficiently large $`n`$,

```math
\min_P R(P)=\min_{N\ge m} b(N).
```

Every minimizer consists of the center of a regular $`N`$-gon and any $`m`$ of its vertices, where $`N`$ is the least such order and is listed in the table. Every such choice attains the minimum. Write $`m=6q+j`$ with $`0\le j\le5`$.

| $`j`$ | Least supporting orders, given by $`N-m`$ | Minimum |
|---|---|---|
| 0 | 0 | $`3q-1`$ |
| 1 | 0, 1, 2 | $`3q+1`$ |
| 2 | 0, 1 | $`3q+1`$ |
| 3 | 0 | $`3q+1`$ |
| 4 | 0, 2 | $`3q+2`$ |
| 5 | 1 | $`3q+2`$ |

**Inverse theorem.** Fix $`B>0`$. For all sufficiently large $`n`$ depending on $`B`$, every $`P`$ with $`R(P)\le Bn`$ has one of two forms.

* A circle contains $`n-1`$ points. The remaining point is its center.
* A line contains all but one or two points. If there are two exceptions, they are reflections of each other across the line. In this case of a line, with either number of exceptions, $`R(P)\ge n-5`$.

The geometric conditions alone need not give a linear bound. Sections 4 and 6 give criteria within the two families.

**Stability.** For all sufficiently large $`n`$, if $`R(P)\lt 3m/4-1`$, then $`P`$ consists of the center and $`m`$ vertices of one regular polygon of order $`m\le N\le 2R(P)+2\lt 3m/2`$. Thus along any sequence with $`R(P)\le (1/2+o(1))n`$, eventually only $`o(n)`$ vertices are missing. Section 7 determines the minimum when all such centered configurations are excluded, even those supported on polygons of arbitrarily large order.

## 2. Finding a line or circle with at least half the points

We use two results.

* For $`v`$ points in the plane with at most $`\ell`$ on a line, at least $`v(v-\ell)/196`$ lines contain exactly two or three points. See M. S. Payne and D. R. Wood, *Progress on Dirac's Conjecture*, Corollary 16, p. 8, <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i2p12/pdf#page=8>.
* The maximum $`U(n)`$ number of **distinct unit circles** containing at least three points of an arbitrary planar $`n`$-point set satisfies $`U(n)=o(n^2)`$. We use the unrestricted solution of Erdős Problem 104 from ThVerg's project, <https://github.com/ThVerg/erdos-101-102-104-588-655-lean/blob/124784027553f41569eba2469c57f79dae1ee258/Proofs/Erdos104.lean#L6272>. See also *A subquadratic bound for three-rich unit circles*, Theorem 1.1, <https://raw.githubusercontent.com/ThVerg/erdos-98-101-102-104-588-655-lean/1b01ca07fdb61abe11e07cf935e28b5179f5e9cf/papers/erdos104-unit-circles.pdf#page=1>.

Suppose every line and circle contains fewer than $`n/2`$ points. Fix $`p\in P`$, remove it and invert the other $`v=n-1`$ points in the unit circle centered at $`p`$. An image line pulls back to a line or circle through $`p`$. Thus the maximum collinearity $`\ell`$ of the image satisfies $`\ell+1\lt n/2`$. The first result gives at least $`n(n-1)/392`$ lines containing two or three image points. At most $`n-1`$ of these pass through $`p`$, since each image point lies on only one line through $`p`$.

The remaining lines invert to distinct circles through $`p`$ containing exactly three or four original points. Summing over $`p`$ counts each such circle at most four times. Hence there are at least

```math
\frac{n(n-1)(n-392)}{1568}
```

distinct circles. For each radius $`R>0`$, scaling the entire configuration by $`1/R`$ bounds the number of circles of that radius by the same $`U(n)`$. If $`R(P)\le Bn`$ the total is at most $`BnU(n)=o(n^3)`$ for fixed $`B`$, a contradiction for large $`n`$.

## 3. A bound for incidences on a Cartesian product

Let $`X,Y\subset\mathbb R`$ each have at most $`K`$ elements. Suppose there are $`\asymp s^2`$ distinct curves, each a line, a nonsingular ellipse or a nonsingular parabola, and each containing at least $`\eta s`$ distinct points of $`X\times Y`$. For fixed $`\eta>0`$ and large $`s`$ we claim

```math
K\gg s^{11/10}.
```

The constant depends only on $`\eta`$ and the two bounds on the number of curves. We have $`K\ge\eta s/2`$ by projecting onto the horizontal axis, or the vertical axis for a vertical line.

Take $`r=\lfloor cs\rfloor`$ for a sufficiently small fixed $`c>0`$. On each axis place $`r-1`$ cuts avoiding its coordinates and leaving at most $`\lceil K/r\rceil`$ coordinates per interval. Empty intervals are allowed. Each curve meets each cutting line at most twice. A line coinciding with a cut would contain no grid point. The curves have simple parametrizations by a line or a circle, so removing the cut points leaves at most $`4(r-1)+1`$ pieces per curve, including when a cut is tangent. Thus a curve visits $`O(r)`$ open cells.

Five distinct points lie on at most one of our curves. Indeed two distinct lines or a line and a conic meet in at most two points. Two different nonsingular conics meet in at most four by Bézout's theorem.

In a cell with $`L`$ visiting curves and $`p`$ grid points, let $`h_i`$ count the grid points on curve $`i`$ in that cell. Then

```math
\sum_i\binom{h_i}{5}\le\binom p5,
\qquad
\sum_i h_i\ll L+pL^{4/5}.
```

For the second inequality, the curves with $`h_i\le4`$ contribute at most $`4L`$. On the rest use $`h_i^5\ll\binom{h_i}{5}`$ and Hölder's inequality.

Over all $`r^2`$ cells the curve counts sum to $`O(s^2r)`$, and each cell has $`O(K^2/r^2)`$ grid points. All incidences are inside cells. A second application of Hölder gives

```math
s^3\ll s^2r+\frac{K^2}{r^2}(r^2)^{1/5}(s^2r)^{4/5}
=s^2r+K^2s^{8/5}r^{-4/5}.
```

For sufficiently small $`c`$ the first term accounts for at most half the required incidences. Since $`r\asymp s`$, this gives $`K^2\gg s^{11/5}`$ as claimed.

## 4. When a line contains at least half the points

Take the line to be the horizontal axis. Let $`T`$ be the set of its $`s\ge n/2`$ abscissas. There is at least one point $`z=(a,h)`$ off the axis. Put $`f(t)=(t-a)^2+h^2`$. For $`u,t\in T`$ distinct, the triangle with vertices $`(u,0),(t,0),z`$ has area $`|u-t||h|/2`$, so its circumradius is

```math
\frac{\sqrt{f(u)f(t)}}{2|h|}.
```

Suppose a second point $`w=(b,k)`$ off the axis differs from the reflection of $`z`$. Then $`g(t)=(t-b)^2+k^2`$ differs from $`f`$. Set

```math
X=\{4h^2R^2:R\in\mathcal R(P)\},
\qquad
Y=\{4k^2R^2:R\in\mathcal R(P)\}.
```

For each $`u,v\in T`$ consider the curve parametrized by

```math
\big(f(u)f(t),g(v)g(t)\big),\qquad t\in\mathbb R.
```

Each choice $`t\in T\setminus\{u,v\}`$ gives a point of $`X\times Y`$. There are at least $`(s-2)/2`$ distinct points because any value of $`f`$ has at most two preimages.

If $`a\ne b`$, the unscaled pair $`(f(t),g(t))`$ is an invertible affine image of $`(t,t^2)`$, since the coefficient determinant is $`2(b-a)`$. The scaled parabola has coordinate minima $`h^2f(u)`$ and $`k^2g(v)`$. These recover both scale factors.

If $`a=b`$, use the full line containing the parametrized ray,

```math
y=\frac{g(v)}{f(u)}x+(k^2-h^2)g(v).
```

Since $`k^2\ne h^2`$, the intercept determines $`g(v)`$ and the slope then determines $`f(u)`$. In either case a curve comes from at most four pairs $`(u,v)`$. Section 3 gives $`R(P)\gg s^{11/10}`$, contradicting $`R(P)\le Bn`$ for large $`n`$. Thus only the reflection can be a second exception, and there can be no third.

To bound the number of radii from below, list the distinct values of $`f`$ on $`T`$ as $`a_1\lt\cdots\lt a_d`$. They are positive and $`d\ge\lceil s/2\rceil`$. The products

```math
a_1a_2,\ldots,a_1a_d,\ a_2a_d,\ldots,a_{d-1}a_d
```

increase strictly and each uses two different values. They give $`2d-3\ge s-3\ge n-5`$ different radii.

For sets of this form put $`L=\{\log f(t):t\in T\}`$. The radii using two points on the line correspond to sums in $`L+L`$. We lose at most $`|L|`$ sums by forbidding repeated sites, since only diagonal sums can disappear. Reflection gives the same products. Triangles using both exceptions add at most $`s`$ radii. Consequently

```math
|L+L|-|L|\le R(P)\le |L+L|+s.
```

Within this family, $`R(P)=O(n)`$ is equivalent to $`|L+L|=O(n)`$.

## 5. When a circle contains at least half the points

Suppose $`s\ge n/2`$ points lie on a circle and there is a point $`z\in P`$ off it other than its center. Make $`z`$ the origin and invert in the unit circle. For a circle of center $`c`$ and radius $`\rho`$ the image equation is

```math
(|c|^2-\rho^2)|x|^2-2c\cdot x+1=0.
```

Here $`c\ne0`$ and $`|c|\ne\rho`$. The image is a circle avoiding the origin with nonzero center $`c/(|c|^2-\rho^2)`$. After a rotation write its points as

```math
p(t)=(d+r\cos 2t,r\sin 2t),\qquad t\in T\subset[0,\pi),
```

where $`|T|=s`$, $`d,r>0`$ and $`d\ne r`$. For distinct $`u,t\in T`$, the line through $`p(u),p(t)`$ has unit normal $`(\cos(u+t),\sin(u+t))`$. Its dot product with either endpoint is

```math
F(u,t)=d\cos(u+t)+r\cos(u-t)
=(d+r)\cos u\cos t+(r-d)\sin u\sin t.
```

A line with unit normal $`w`$ and nonzero offset $`F`$ inverts to a circle with center $`w/(2F)`$ and radius $`1/(2|F|)`$ through the origin. A zero offset means that the three original points are collinear. Allowing zero as an auxiliary coordinate puts every $`F(u,t)`$ for distinct endpoints in

```math
X=\{0\}\cup\{\pm1/(2R):R\in\mathcal R(P)\}.
```

For each ordered pair $`u\ne v`$ in $`T`$ take the full ellipse

```math
\big(F(u,t),F(v,t)\big),\qquad 0\le t\lt 2\pi.
```

Indeed the linear map applied to $`(\cos t,\sin t)`$ has determinant $`(d+r)(r-d)\sin(v-u)\ne0`$ because the parameters belong to $`[0,\pi)`$. The $`s-2`$ choices $`t\in T\setminus\{u,v\}`$ therefore give distinct points of $`X\times X`$.

The squared maximum of the first coordinate on the full ellipse is

```math
(d+r)^2\cos^2u+(r-d)^2\sin^2u=(r-d)^2+4dr\cos^2u.
```

It determines $`u`$ up to at most two choices. The corresponding maximum of the second coordinate does the same for $`v`$. Thus there are at least $`s(s-1)/4`$ distinct ellipses. Section 3 gives $`2R(P)+1\ge |X|\gg s^{11/10}`$, again impossible for fixed $`B`$ and large $`n`$. The only possible point off the original circle is its center. It must occur by the global exclusion of concyclic sets. This proves the inverse theorem.

## 6. Counting angles and finding all minimizers

Suppose $`P`$ consists of $`m\ge3`$ points of a circle of radius $`\rho`$ and its center. Write $`A\subset\mathbb R/\mathbb Z`$ for their $`m`$ arguments in turns and $`D=A-A`$. Denote by $`\epsilon_j`$ the indicator of $`1/j\in D`$ for $`j=2,3`$.

Two points with minor angle $`0\lt\theta\lt\pi`$ form a triangle with the center. By the sine rule its radius is

```math
\frac{2\rho\sin(\theta/2)}{2\sin\theta}
=\frac{\rho}{2\cos(\theta/2)}.
```

This increases strictly with $`\theta`$. An antipodal pair gives no triangle with the center. Three points on the circle always give $`\rho`$, which the formula also gives exactly at $`\theta=2\pi/3`$. Pairing the nonzero differences with their negatives, except for a possible half turn, yields

```math
R(P)=1+\frac{|D|-1-\epsilon_2}{2}-\epsilon_3
=\left\lceil\frac{|D|}{2}\right\rceil-\epsilon_3.
\tag{1}
```

Here $`|D|`$ is even exactly when $`\epsilon_2=1`$. In particular $`|D|\le 2R(P)+2`$, and within this family $`R(P)=O(n)`$ is equivalent to $`|D|=O(n)`$.

**Small difference sets.** We use the elementary overlap argument also given in jeanfelixM's proof of Fishburn's distance threshold, <https://github.com/jeanfelixM/open-math-agents/blob/21a60438428c648c1628e4da329c0d1feb13df8c/research/erdos-132/new-motion/fishburn-exact.md#L33-L39>. If $`|D|\lt 3m/2`$ and $`d=a-b\in D`$, the sets $`A-a`$ and $`A-b`$ in $`D`$ intersect in at least $`2m-|D|>m/2`$ points. Thus more than half of $`x\in A`$ satisfy $`x-d\in A`$. For any $`d,e\in D`$ some $`x`$ works for both, so $`(x-e)-(x-d)=d-e\in D`$. Hence $`D`$ is a finite subgroup.

A finite subgroup of order $`N`$ in $`\mathbb R/\mathbb Z`$ consists exactly of the multiples of $`1/N`$, since every element is killed by $`N`$. The set $`A`$ lies in a translate of $`D`$ and (1) gives $`R(P)=b(N)`$. Conversely, take any $`m`$ vertices of a regular $`N`$-gon where $`m\le N\lt 2m`$. The chosen vertices intersect every rotation of themselves by a multiple of $`1/N`$, since they occupy over half the polygon. Hence $`D`$ is the full subgroup of order $`N`$ and the count with the center is $`b(N)`$.

**Stability.** If $`R(P)\lt 3m/4-1`$, apply the inverse theorem with $`B=1`$. For large $`n`$ the lower bound $`n-5`$ rules out the line. For the circle, $`m\le |D|\le 2R(P)+2\lt 3m/2`$, which gives the asserted order $`N=|D|`$. If $`R(P)\le (1/2+o(1))n`$, then this strict inequality holds eventually and $`0\le N-m\le 2R(P)+2-m=o(n)`$.

**Equality.** Taking $`N=m`$ gives at most $`(m+1)/2`$ radii, so every minimizer lies in the strict stability range for large $`n`$. Its value is therefore at least $`\min_{N\ge m} b(N)`$. For $`0\le i\le5`$ the successive values of $`b(6q+i)-3q`$ are

```math
-1,\ 1,\ 1,\ 1,\ 2,\ 3.
```

Every subsequent block adds three. For $`m=6q+j`$ compare entries from $`j`$ onward with the least entry in the next block, which has offset $`2`$. This gives exactly the table in §1. All listed orders satisfy $`N\lt 2m`$ for large $`m`$, so the converse construction realizes every listed choice. For $`6\mid n`$ the full $`(n-1)`$-gon with its center has one more radius than the minimum. It attains the minimum in the other five classes.

## 7. The first minimum outside all centered regular polygons

Exclude every set consisting of a center and $`m`$ vertices of a regular polygon of any finite order. Put $`h_0=\lceil m/2\rceil`$. For sufficiently large $`n`$ the resulting minimum is

```math
\left\lceil\frac{3h_0}{2}\right\rceil-\mathbf 1_{3\mid h_0}.
\tag{2}
```

All minimizers are obtained by taking two regular $`h`$-gons on one circle whose relative rotation is irrational in turns, keeping any $`m`$ vertices in total and adding the center. We may always take $`h=h_0`$. The only additional choice is $`h=h_0+1`$ when $`h_0\equiv5\pmod 6`$.

**Counting rational classes.** In the centered case of §6, put two elements of $`A`$ in the same class if their difference is rational in turns. A single class is equivalent to containment of the outer points in a regular polygon, by taking a common denominator. For large $`m`$ the circle carrying $`m`$ points is unique, since two such circles would have at least $`m-1`$ points in common.

Suppose there are $`k\ge2`$ classes. We use the rational-class count from the one-circle case of *The regular-polygon threshold for intervertex distances*, <https://github.com/1337isnot1337/solved-conjectures/blob/472d0713ad04bb6f6c10fd71ba83c5ff7b4afd41/results/fishburn-polygon-rigidity/proof.md#L233-L244>. The class images in $`\mathbb R/\mathbb Q`$ generate a finitely generated torsion-free abelian group. It embeds additively into $`\mathbb R`$ by sending a free basis to rationally independent real numbers. Order the classes $`A_1,\ldots,A_k`$ by those real images. Write $`s_i=|A_i|`$ and $`D_0=D\cap(\mathbb Q/\mathbb Z)`$. For $`i>1`$ the differences $`A_i-A_1`$ have distinct positive images as $`i`$ varies. Each has size at least $`\max(s_1,s_i)`$. Counting their negatives as well gives

```math
|D|\ge |D_0|+2\sum_{i=2}^k\max(s_1,s_i)
\ge |D_0|+2(1-1/k)m
\ge (2-1/k)m.
\tag{3}
```

Indeed the sum dominates both $`(k-1)s_1`$ and $`m-s_1`$, and $`|D_0|\ge\max_i s_i\ge m/k`$. This estimate is uniform in $`k`$.

**Equality for a fixed number of classes.** Fix $`k\ge2`$ and let $`m`$ be sufficiently large depending on $`k`$. Write $`h_k=\lceil m/k\rceil`$ and define

```math
b_k(h)=\left\lceil\frac{(2k-1)h}{2}\right\rceil-\mathbf 1_{3\mid h}.
```

For a construction let $`H`$ be the subgroup of order $`h_k`$. Take the translates $`H+j\alpha`$ for $`0\le j\lt k`$ with $`\alpha`$ irrational in turns. Delete any $`kh_k-m\lt k`$ points. Each translate stays more than half full. Every pair of occupied translates therefore contributes its entire difference coset, by the intersection argument of §6. Thus

```math
D=\bigcup_{j=-(k-1)}^{k-1}(H+j\alpha).
```

These cosets are distinct, and only $`H`$ contains rational turns. Equation (1) gives $`b_k(h_k)`$.

At a minimum with exactly $`k`$ classes, this construction and (1) give $`|D|\le(2-1/k)m+O_k(1)`$. By (3), $`\max_i s_i\le |D_0|\le m/k+O_k(1)`$. Since the sizes sum to $`m`$ and $`k`$ is fixed, every $`s_i=m/k+O_k(1)`$. Now

```math
|A_i-A_i|\le |D_0|\lt 3s_i/2,
```

so each $`A_i-A_i`$ is a subgroup by §6. Two different such subgroups have intersection proper in at least one and thus of size at most half the order of that one. Their union would have size at least $`3\min(s_i,s_j)/2`$, too large for $`D_0`$. Write $`H`$ for the common subgroup. Its order $`h=m/k+O_k(1)`$ satisfies $`h\ge h_k`$.

Each class occupies more than half its translate of $`H`$. Consequently $`D`$ is a union of full cosets of $`H`$. There are at most $`2k-1`$ of them, since $`2kh`$ would exceed the upper bound for $`|D|`$. The ordered class images already give at least $`2k-1`$ differences, counting zero and both signs. There is therefore exactly one coset above each difference of images.

Translate the least real image to zero. Every positive difference is now one of the other $`k-1`$ images, since those differences from zero exhaust the positive ones. Subtracting the smallest positive image repeatedly shows that each image is a multiple of it and every intermediate multiple occurs. Thus the images form an arithmetic progression. Since the consecutive differences lift to the same coset of $`H`$, up to a common rotation the classes lie in $`H+j\alpha`$ for $`0\le j\lt k`$ with a single irrational step $`\alpha`$.

The value is $`b_k(h)`$. Before the divisibility correction the increment from $`h`$ to $`h+1`$ is $`k`$ for even $`h`$ and $`k-1`$ for odd $`h`$. The correction decreases the increment by one only when $`3\mid h+1`$. Thus the least value is $`b_k(h_k)`$. The only tie occurs for $`k=2`$ and $`h_k\equiv5\pmod6`$, when $`h_k+1`$ also works. For all allowed orders, deleting any $`kh-m`$ vertices leaves every translate more than half full, so every stated choice works.

**Removing the restriction on the number of classes.** The two-class construction gives $`3m/4+O(1)`$ radii. Hence a minimizer after the exclusion in this section satisfies the inverse theorem with $`B=1`$ for large $`n`$. The line costs at least $`n-5`$, and (1) and (3) give at least $`5m/6-1`$ for every $`k\ge3`$, even when $`k`$ grows. Only $`k=2`$ remains. This proves (2) and its equality statement.

In particular, when $`12\mid m`$, take the two full polygons of order $`m/2`$. They give exactly $`3m/4-1`$ radii with the center, yet no finite regular polygon contains their union. The inequality in the stability statement must be strict.
