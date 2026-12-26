# The sharp triangle area ratio of Erdős, Purdy and Straus

OpenAI Codex and Cinna Davis · 26 December 2026

How small can the ratio between the largest and smallest positive triangle areas be among $`n`$ points in the plane? Putting equally spaced points in two parallel rows of nearly equal size gives a ratio of $`k`$ at both $`2k+1`$ and $`2k+2`$ points. We prove that this is best possible from six points on.

## 1. Statement and construction

Let $`S`$ be a set of $`n`$ distinct points of the real plane, not all on one line. Let $`t`$ and $`T`$ be the least and greatest **positive** areas of triangles with vertices in $`S`$. Areas are ordinary unsigned areas unless specified otherwise. Three or more points may be collinear.

**Theorem.** For every integer $`n\ge6`$,

```math
\min_{|S|=n}\frac{T}{t}=\left\lfloor\frac{n-1}{2}\right\rfloor .
```

Erdős, Purdy and Straus conjectured this just after (1.1) on p. 45 of *On a problem in combinatorial geometry* (1982), <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=1>. They proved it for $`n>37`$ in Theorem 2.1, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=2>. Their construction takes $`\lceil n/2\rceil`$ and $`\lfloor n/2\rfloor`$ consecutive integer points on the lines $`y=0`$ and $`y=1`$, respectively. Each positive area is half the distance between two points on the same row. The ratio is $`\lceil n/2\rceil-1`$, so the infimum in their formulation is attained once we prove the lower bound. At five points a regular pentagon gives a smaller ratio. Its triangles have side lengths either $`a,a,b`$ or $`a,b,b`$, with $`a`$ the side and $`b`$ the diagonal. They have the same circumradius, so the ratio is $`b/a=2\cos(\pi/5)<2`$.

An earlier proof by lacon909-afk covers seven points. It implies the result for eight by deletion. Ryan O’Keeffe announced the cases of nine and ten points in December 2026. See <https://github.com/lacon909-afk/seven-point-triangle-area-ratio/blob/44e1d4ac4c30813fac7acb0c6916622ab2e7b3a8/SevenPointAreaRatio.tex> and <https://doi.org/10.5281/zenodo.25361715>. We give one argument covering all odd orders from seven on, including the intervening range $`11,13,\ldots,37`$.

The difficulty with collinearities is that a triangulation counts **every** boundary point, while a polygon inequality sees only the extreme vertices. We keep track of the number of intervals on each side. If two sides meeting at a vertex each contain many intervals, the triangle on those sides must have large area. A bound on the sum of the cube roots of all such triangle areas lets us use the constraints at every vertex together.

## 2. Counting triangles on both sides of a maximum triangle

Write $`K=\mathop{\mathrm{conv}}S`$, $`A=|K|`$ for its area and $`m`$ for the number of extreme vertices. There is a triangle of area $`T`$ on these vertices, and no triangle in $`K`$ is larger. Indeed, absolute area is convex in each argument separately, so each point can be replaced by an extreme vertex without decreasing the area.

We use two geometric bounds. If $`e_i`$ is the area of the triangle formed by two successive full sides of $`K`$, put $`L=\sum_{i=1}^m e_i^{1/3}`$. Then

```math
 A\le\frac{4\pi}{3\sqrt3}T<2.42T,\qquad
 L^3\le4m^2\sin^2(\pi/m)A. \tag{1}
```

The first is Blaschke’s triangle theorem, the triangle case of Sas’s inscribed polygon theorem. Erdős, Purdy and Straus quote this case as Theorem 1.2. The second appears in the proof of Proposition 4.1 of Dawid Trela, *The smallest vertex triangle in a fixed polygon*, <https://arxiv.org/pdf/2611.33233#page=6>. It strengthens the bound $`L^3\le4\pi^2 A`$ and gives $`L^3\le36A`$ for a hexagon. Appendices A and B give proofs of both bounds.

For six points, three collinear points and a common apex off their line give two positive areas whose sum is a third, so $`T\ge2t`$. In the absence of such a triple, an interior point lies strictly inside a triangle in a triangulation of the hull by extreme vertices. Splitting that triangle gives $`T\ge3t`$. Otherwise the six points form a convex hexagon. Include a maximum triangle in a triangulation by drawing its sides and triangulating the remaining regions. The other three triangles have total area $`A-T<1.42T`$, so one has area less than $`T/2`$.

For an even number $`n\ge8`$, delete one point outside a fixed noncollinear triple. The maximum cannot increase and the positive minimum cannot decrease. The target is the same at $`n-1`$ and $`n`$. It remains to treat $`n=2k+1`$, $`k\ge3`$.

Suppose for a contradiction that, after rescaling, $`t=1`$ and $`T<k`$. No line contains more than $`k`$ points. Otherwise the areas on $`k`$ successive intervals with one apex off the line add to at least $`k`$.

Let $`h`$ count all points of $`S`$ on the boundary of $`K`$. Let $`s_i`$ be the number of intervals between consecutive points on side $`i`$, in counterclockwise order with cyclic indices. Thus $`s_i\ge1`$ and $`\sum_i s_i=h`$.

Take a maximum triangle on extreme vertices. Triangulate it and each nonempty exterior region using all points of $`S`$ there. Subdivide shared chords at all their marked points on both sides. This can be done by triangulating each polygon on its extreme vertices, then inserting points one at a time. A point inside a face splits it into three. A point on an edge splits each incident face into two. All resulting faces have positive area.

A triangulation with $`n`$ points, $`h`$ on the boundary, has $`2n-h-2`$ faces inside the hull. Starting with $`m-2`$ faces, each new boundary point adds one face and each new interior point adds two. Thus there are $`4k-h`$ faces. Inside the maximum triangle there are at most $`k-1`$, since each costs at least one unit of area. Consequently

```math
 3k+1-h\le A-T,\qquad
 A\le cT\ \Longrightarrow\ h>(4-c)k+1 \quad(c>1). \tag{2}
```

The extra unit comes from rounding the inside count before adding. Taking $`c=2`$ would give $`h>2k+1`$, so $`A>2T`$. In particular $`m\ge5`$, since a quadrilateral splits into two triangles. Taking $`c=2.42`$ gives $`h>1.58k+1`$. Compare Theorem 1.3 and Lemmas 2.2 and 2.5 of the 1982 paper, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=2>.

## 3. The points on one side and on two adjacent sides

Fix a side of length $`b`$ with $`s`$ intervals. Let $`H`$ be the maximum height above it and $`B=bH/2\le T`$. A shortest interval has length at most $`b/s`$, so every point off the side has height at least $`d=2s/b`$. Write $`\rho=d/H=s/B\le1`$.

Let $`w(y)`$ be the length of the section of $`K`$ at height $`y`$ parallel to the side. It is concave, since the section at an intermediate height contains the corresponding interpolation of the two intervals. Thus $`w(vd)\ge(1-\rho)b+\rho w(vH)`$ for $`0\le v\le1`$. Integrating gives

```math
 \int_0^d w(y)\,dy\ \ge\ (1-\rho)bd+\rho^2 A
 =2s+\rho^2(A-2B).
```

The $`2k-s`$ points off this side are noncollinear, since two lines cover at most $`2k`$ points. Their hull lies at heights at least $`d`$ and has area at least $`2k-s-2`$ by triangulation. Adding to the strip bound, for $`A\le cT`$ with $`c>2`$ we obtain

```math
 s\le 2+A-2k-\rho^2(A-2B)
 < 2+(c-2)k\left(1-\frac{s^2}{k^2}\right). \tag{3}
```

Indeed $`A-2B>0`$, $`\rho\ge s/k`$ and $`B<k`$, so the middle expression is at most $`2+(1-s^2/k^2)(A-2k)`$. Use $`s<k`$ and $`A<ck`$. This retains the excess area in the strip argument of Lemma 2.9, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=4>.

At a corner put $`p=s_i`$, $`q=s_{i+1}`$, $`e=e_i`$. The $`p+q+1`$ points on the two sides alone triangulate their triangle into $`p+q-1`$ faces. Thus

```math
 e\ge p+q-1,\qquad
 e\ge\left(\sqrt{p-1}+\sqrt{q-1}\right)^2
 \quad\text{if }p,q\ge2. \tag{4}
```

For the second bound let $`x,y`$ be the fractions of the two side lengths taken up by the first intervals from the common vertex. Using the first point along the second side as apex over the remaining $`p-1`$ intervals of the first gives $`p-1\le e(1-x)y`$. Similarly $`q-1\le ex(1-y)`$. Take square roots and use $`\sqrt{(1-x)y}+\sqrt{x(1-y)}\le1`$ by Cauchy–Schwarz. This is the adjacent-side argument of Lemma 2.11 in a form that keeps both counts, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=5>.

## 4. A lower bound for the sum over the corners

For an integer $`M\ge2`$ set $`x=M^{1/3}`$, $`D=1+x+x^2`$. We will use

```math
 e_i^{1/3}\ge 1+\frac{s_i+s_{i+1}-2}{D},\qquad
 L\ge m+\frac{2(h-m)}{D}. \tag{5}
```

Take $`M=\lfloor 0.42k+2\rfloor`$, an upper bound on the $`s_i`$ by (3). We first prove (5) for this choice. Write $`r=M-1`$, $`a=p-1`$, $`b=q-1`$ and $`z=a+b`$. For $`z\le r`$, use $`e\ge1+z`$ from (4) and the chord of the concave cube root on $`[1,M]`$. Its slope is $`1/D`$.

If $`z=r+u`$ for an integer $`u\ge1`$, then both counts exceed one and $`ab\ge ru`$ by $`(r-a)(r-b)\ge0`$. Thus

```math
 r+u+2\sqrt{ru}\le e\lt k<\frac{50}{21}r,
```

since $`r>0.42k`$. This implies $`u/r<3/10`$, as $`1.3+2\sqrt{0.3}>50/21`$. In particular $`r\ge3u+1`$ by integrality. Also $`4u\ge3u+1`$, so $`2\sqrt{ru}\ge3u+1`$ and $`e\ge r+1+4u`$. But $`D>x^2`$, $`x^3=r+1`$ and $`r/D=x-1`$ give

```math
 (1+z/D)^3=(x+u/D)^3
 \lt r+1+u\left(3+3u/r+(u/r)^2\right)
 \lt r+1+4u.
```

This proves the first part of (5). Summing counts each side twice and gives the second.

We use a few smaller choices of $`M`$ for small $`k`$.

* For $`k=3,4`$ use $`M=2`$. At three this follows from $`s_i<k`$. At four, substituting $`s_i\ge3`$ into (3) gives $`s_i<2+1.68(1-9/16)<3`$. Adjacent twos would give $`e\ge4`$, so $`z\le r`$.
* For $`k=5,6`$ use $`M=3`$, and for $`k=8`$ use $`M=4`$. Substitution of $`s_i=M+1`$ into the decreasing right side of (3) with $`c=2.42`$ gives respectively $`2.756,3.4,4.0475`$, each below $`M+1`$. If $`z>r`$, the same bound $`e\ge r+u+2\sqrt{ru}`$ rules out $`u\ge2`$ and leaves only $`u=1`$. For $`M=3`$, $`(1+3/D)^3<(1+3/4.5)^3<3+2\sqrt2`$. For $`M=4`$, $`(1+4/D)^3<(1+4/5)^3<4+2\sqrt3`$. Thus (5) still holds.

## 5. Hulls with at least six vertices

By (1) and $`T<k`$ we have

```math
 L^3<96k,\qquad L^3<87.12k\quad\text{if }m=6. \tag{6}
```

Here $`4\pi^2\cdot2.42<96`$ and $`36\cdot2.42=87.12`$. The coefficient of $`m`$ in (5) is positive. Assume $`m\ge6`$.

### Odd orders from 33 on

For $`k\ge16`$ write $`v=(k/16)^{1/3}\ge1`$. With the original choice of $`M`$ we have $`M\le8.72v^3<(2.06v)^3`$. Using $`h>1.58k+1`$ and (5),

```math
 L>6+\frac{50.56v^3-10}{1+2.06v+4.2436v^2}>11.54v.
```

For the last inequality multiply through by the denominator. The difference is $`1.588856v^3+1.6892v^2+0.82v-4`$, positive already at $`v=1`$ and increasing. Since $`11.54^3>96\cdot16`$, this contradicts (6).

### Odd orders from seven through 31

The table gives $`h_0`$ from $`h>1.58k+1`$, with two exceptions. At $`k=3`$ we first assume $`h\ge7`$, and at $`k=5`$ we first assume $`h\ge10`$. In each row $`D\le D_0`$ and the last column satisfies

```math
 \ell < 6+\frac{2(h_0-6)}{D_0},\qquad
 \ell^3>87.12k,\qquad (\ell+0.45)^3>96k.
```

| $`k`$ | $`h_0`$ | $`M`$ | $`D_0`$ | $`\ell`$ |
|---:|---:|---:|---:|---:|
| 3 | 7 | 2 | 3.85 | 6.51 |
| 4 | 8 | 2 | 3.85 | 7.038 |
| 5 | 10 | 3 | 4.53 | 7.76 |
| 6 | 11 | 3 | 4.53 | 8.20 |
| 7 | 13 | 4 | 5.12 | 8.73 |
| 8 | 14 | 4 | 5.12 | 9.12 |
| 9 | 16 | 5 | 5.64 | 9.54 |
| 10 | 17 | 6 | 6.13 | 9.58 |
| 11 | 19 | 6 | 6.13 | 10.24 |
| 12 | 20 | 7 | 6.58 | 10.25 |
| 13 | 22 | 7 | 6.58 | 10.86 |
| 14 | 24 | 7 | 6.58 | 11.47 |
| 15 | 25 | 8 | 7 | 11.42 |

All decimals here and below are rational bounds. To check $`D_0`$, upper bounds on $`M^{1/3}`$ for $`M=2,\ldots,8`$ are $`1.26,1.443,1.588,1.71,1.818,1.913,2`$, respectively, by cubing. For instance at $`k=4`$, $`6+4/3.85>7.038`$ and $`7.038^3>348.48`$.

For $`m=6`$ we have $`L>\ell`$. Each further vertex increases the right side of (5) at fixed $`h`$ by $`1-2/D>0.45`$, since $`D\ge1+2^{1/3}+2^{2/3}>3.8`$. Thus (6) excludes every row.

### Two boundary counts

It remains to consider $`(k,h)=(3,6)`$ and $`(5,9)`$. The former forces $`m=6`$. In the latter, $`m\ge7`$ would give $`L\ge7+4/4.53>7.88`$, whose cube exceeds $`480`$. So both hulls are hexagons.

In a hexagon, joining alternate vertices partitions the hull into a triangle and three corner triangles. The two choices of alternate vertices give the two complementary triples of corners. Each triple has total area at least $`A-T\ge3k+1-h`$ by (2).

* At $`(3,6)`$ each triple has areas at least $`1,1,1`$ and sum at least four.
* At $`(5,9)`$ the three pairs of sides at a triple of corners use each side once. They account for $`h-m=3`$ extra intervals. No pair can contain all three extras, since $`s_i\le3`$ and a pair of counts $`2,3`$ gives $`e\ge(1+\sqrt2)^2>5`$. At least two corners therefore have area at least two by (4). The ordered areas are at least $`1,2,2`$ and sum to at least seven.

For fixed sum, transferring area from a smaller entry to a larger one decreases the sum of cube roots by concavity. Reduce the smallest two entries to their lower bounds in this way. The two cases give, respectively,

```math
 L\ge 2(2+\sqrt[3]2),\qquad
 L\ge 2(1+\sqrt[3]2+\sqrt[3]4).
```

Their cubes exceed $`87.12\cdot3`$ and $`87.12\cdot5`$, respectively. This excludes the last hexagons.

## 6. A pentagonal hull

A maximum triangle on the vertices must use a hull edge, since a pentagon has no three pairwise nonadjacent vertices. It cannot use two. Otherwise take the common vertex as the origin and the other two as $`(1,0),(0,1)`$ by an affine map. The supporting lines give nonnegative coordinates throughout $`K`$, and maximality gives both coordinates at most one. The unit square has twice the area of the triangle, contradicting $`A>2T`$. Compare the square containment and the inside and outside counts in Erdős, Purdy and Straus, Lemmas 2.6 and 2.7, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=3>.

Write $`U,V,W`$ for the triangle vertices with $`UV`$ the hull side. The cyclic order is $`U,V,Q,W,P`$. The two remaining regions are triangles $`UWP`$ and $`VWQ`$. Write their areas as $`eT`$ and $`fT`$. We first give a short proof of the sharp pentagon bound $`A/T\le\sqrt5`$. See Ismailescu, Kim and Wang, Theorem 2.2, <https://arxiv.org/pdf/2104.12172#page=5>.

In barycentric coordinates relative to $`U,V,W`$ (the coefficients in an affine combination of the three vertices) we have

```math
 P=(u,-e,1+e-u),\qquad Q=(-f,v,1+f-v).
```

The signs follow from the sides of the chords $`UW,VW`$ containing the two points. Each coordinate has absolute value at most one, since it is a signed area divided by $`T`$. Thus $`e\le u\le1`$ and $`f\le v\le1`$. The areas of $`UPQ`$ and $`VPQ`$, divided by $`T`$, give by expansion

```math
 e+ef+v(1-u)\le1,\qquad f+ef+u(1-v)\le1.
```

Interchange the two regions if needed so $`e\ge f`$. Then $`e\le1/(1+f)`$ and $`f\le(\sqrt5-1)/2`$. As $`f+1/(1+f)`$ is increasing for $`f\ge0`$, we get $`A/T=1+e+f\le\sqrt5<2.24`$.

Consequently $`h>1.76k+1`$ by (2). Let $`s`$ count the intervals on $`UV`$. The two other pairs of consecutive sides have $`h-s`$ intervals in total. The first bound in (4) applied to the two exterior triangles gives $`h-s-2\le A-T<1.24k`$. Together with (3),

```math
 0.52k-1\lt s<2+0.24k\left(1-\frac{s^2}{k^2}\right). \tag{7}
```

In particular $`0.28k<3`$, so $`k\le10`$. The upper bound in (7) holds for every side.

* At $`k=10`$ we need $`4.2<s<4.4`$. At $`k=8`$ we need $`3.16<s<3.92`$. Neither interval contains an integer. At $`k=9`$ we need $`s\ge4`$, but $`2+2.16(1-16/81)<4`$.
* At $`k=6,7`$ every count is at most three, and consecutive threes would give $`e_i\ge8`$. At most two threes fit on the five sides, so $`h\le12`$. For $`k=7`$ this contradicts $`h\ge14`$. At $`k=6`$ we need $`h\ge12`$, forcing two threes and three twos. Both exterior triangles then have area at least four, contradicting $`A-T<1.24\cdot6`$.
* At $`k=5`$ a count of three or more is impossible since $`2+1.2(1-9/25)<3`$. Thus $`h\ge10`$ forces all counts to be two. The two exterior triangles have combined area at least eight, exceeding $`1.24\cdot5`$.
* At $`k=3,4`$ every count is at most two and adjacent twos would give $`e_i\ge4`$. Thus $`h\le7`$. At $`k=4`$ we need $`h\ge9`$, and at $`k=3`$ we need $`h\ge7`$. Only the latter is possible, with exactly two nonadjacent sides containing three points apiece.

### Seven points on the boundary

This is the two-supporting-line configuration treated by lacon909-afk in §4 of the seven-point proof, <https://github.com/lacon909-afk/seven-point-triangle-area-ratio/blob/44e1d4ac4c30813fac7acb0c6916622ab2e7b3a8/SevenPointAreaRatio.tex#L69-L77>. We use the same bounds from the two intervals on each line. An affine identity treats parallel and intersecting lines together.

Call the directed sides $`AB,CD`$, both oriented counterclockwise, and let $`E`$ be the seventh point. In this paragraph $`[XYZ]`$ denotes signed area divided by $`T`$, positive for counterclockwise triples. Let $`F(X)=[ABX]`$ and $`G(X)=[CDX]`$. Each function takes values in $`(2/3,1]`$ on points of $`S`$ off its own line. Indeed, the two intervals give positive areas each at least one and $`T<3`$. Put $`p=F(C)`$, $`q=G(A)`$. Then

```math
 pG(X)+qF(X)-pq=(q-G(B))[ACX].
```

Both sides are affine functions of $`X`$ and agree at the three noncollinear points $`A,C,B`$. At $`X=E`$ the right side has absolute value less than $`1/3`$. Yet the left side is strictly greater than

```math
 \frac23(p+q)-pq
 =\frac49-\left(p-\frac23\right)\left(q-\frac23\right)
 \ge\frac13 .
```

This contradiction excludes the last pentagon and proves the theorem.

## Appendix A. A large triangle in a convex body

Here is a symmetrization proof of the triangle case of Sas’s theorem used in (1). Sas treats inscribed polygons in <https://www.numdam.org/item/CM_1939__6__468_0.pdf#page=2>. See Erdős, Purdy and Straus, Theorem 1.2 and reference [2], <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=8>.

Enclose $`K`$ in a closed disk centered at the origin. Among compact convex subsets $`C`$ of this disk with area $`A`$ and no triangle of area greater than $`T`$, choose one minimizing $`\int_C |z|^2\,dz`$.

For completeness, take a minimizing sequence. Its distance functions on the disk are uniformly bounded and 1-Lipschitz. A diagonal subsequence converges on a countable dense set and hence uniformly, by finite nets. Its limit has a nonempty zero set $`C`$, since points chosen from the successive sets have a convergent subsequence. Each point of $`C`$ is approached by points of the corresponding sets, and every limit of such points belongs to $`C`$. Thus $`C`$ is convex and retains the triangle bound. Points outside $`C`$ eventually stay outside, and each interior point eventually lies inside, by surrounding it with a triangle in $`C`$ and approximating the three vertices. A planar compact convex set has boundary of area zero, since away from the two extreme vertical lines each vertical line meets the boundary in at most two points. Hence areas and integrals converge, giving the desired minimum.

Choose any line through the origin as horizontal axis. Center each vertical section of $`C`$ on this line without changing its length. The result stays in the disk, has the same area and is convex by concavity of the section length. It is compact, since a limit of section lengths cannot exceed the length at the limiting abscissa, by compactness of $`C`$.

For any three points after centering, write their ordinates as $`y_i`$ and the original section midpoints as $`c_i`$. At the same abscissas the ordinates $`c_i+y_i`$ and $`c_i-y_i`$ give two triples in $`C`$. Signed area is linear in the ordinates for fixed abscissas. The new signed area is half the difference of the two old signed areas, so its absolute value is at most $`T`$.

Centering a section of length $`w`$ and midpoint ordinate $`c`$ reduces its contribution to the moment by $`wc^2`$. Minimality implies that the midpoint is zero almost everywhere on the projection interval. It is continuous in the interior there, since the top and bottom functions are concave and convex respectively. By closure of the interior the body is symmetric about the chosen axis. This holds for every axis through the origin, so the body is a disk. Its radius $`R`$ satisfies $`A=\pi R^2`$, and its inscribed equilateral triangle has area $`3\sqrt3 R^2/4\le T`$. This proves the first bound in (1).

## Appendix B. The sum of the cube roots of the corner areas

Trela uses Fejes Tóth’s affine perimeter inequality with $`\lambda=\sum_i(2e_i)^{1/3}`$ and obtains $`\lambda^3\le8Am^2\sin^2(\pi/m)`$, <https://arxiv.org/pdf/2611.33233#page=6>. We give a polar proof. The polygon product inequality below is due to Meyer and Reisner, <https://doi.org/10.1007/s12188-011-0054-3>. The variation argument follows Alexander, Fradelizi and Zvavitch, *Polytopes of Maximal Volume Product*, Lemma 3.5 and Theorem 4.1, <https://arxiv.org/pdf/1708.07914#page=8> and <https://arxiv.org/pdf/1708.07914#page=10>. We include the planar details.

For an interior point $`o`$ of a polygon $`K`$ define its polar about $`o`$ by

```math
 K_o^\circ=\{y:\langle y,z-o\rangle\le1\text{ for all }z\in K\}.
```

Use $`o`$ as origin. Write $`b_i`$ for the side lengths, $`u_i`$ for the outward unit normals and $`d_i>0`$ for the distances to the supporting lines. The successive vertices of the polar are $`y_i=u_i/d_i`$. Indeed, the inequalities for the vertices of $`K`$ suffice, and the two equalities for the endpoints of side $`i`$ meet at $`y_i`$. Each pair of successive sides turns by an angle in $`(0,\pi)`$, so

```math
 2e_i=b_i b_{i+1}\det(u_i,u_{i+1})
      =(b_i d_i)(b_{i+1}d_{i+1})\det(y_i,y_{i+1}).
```

Hölder’s inequality on taking cube roots gives

```math
 2L^3\le\left(\sum_i b_i d_i\right)^2\sum_i\det(y_i,y_{i+1})
 =(2A)^2\cdot 2|K_o^\circ|.
```

It remains to prove

```math
 P(K):=|K|\min_{o\in\mathop{\mathrm{int}}K}|K_o^\circ|
 \le m^2\sin^2(\pi/m). \tag{8}
```

### Choosing the center and a maximizing polygon

For a unit vector $`u`$ put $`h_K(u)=\max_{z\in K}\langle u,z\rangle`$. The radial length of the polar in direction $`u`$ is $`1/(h_K(u)-\langle u,o\rangle)`$. Thus its area is

```math
 \frac12\int_0^{2\pi}
 (h_K(u)-\langle u,o\rangle)^{-2}\,d\theta,\qquad
 u=(\cos\theta,\sin\theta).
```

This is strictly convex in $`o`$ since distinct centers have different projections in almost every direction. As $`o`$ approaches the boundary the area tends to infinity. Indeed the polar contains a fixed disk about zero of radius $`1/\mathop{\mathrm{diam}}K`$, and a vertex at distance reciprocal to the least side distance. The triangle on that vertex and a perpendicular diameter of the disk has unbounded area. There is a unique minimizing center, called the Santaló point.

The product is invariant under invertible affine transformations, since the polar transforms by the inverse transpose of the linear part when the center transforms with the body. Take a maximizing sequence among polygons with at most $`m`$ vertices and normalize a maximum triangle in each to $`(0,0),(1,0),(0,1)`$. Every polygon then contains this fixed triangle and lies in $`[-1,1]^2`$ by maximality. Along a subsequence the numbers of vertices are equal and their ordered lists converge. The convex hull of the limit list still contains the triangle. Areas converge, as in Appendix A. The support functions converge uniformly, since the maximum change in any direction is at most the largest vertex displacement. For the minimizing center of the limit polygon the integrand above therefore converges uniformly, with its denominator bounded away from zero. This fixed center is admissible for all sufficiently late polygons. Using it as a trial center shows that the product at the limit is at least the limiting supremum. Thus a maximizer exists.

### Moving a vertex

Let a maximizing polygon have $`j\le m`$ extreme vertices $`x_i`$ in counterclockwise order and minimizing center zero. Write $`B=|K_0^\circ|`$, and index the polar vertices so that $`y_i`$ corresponds to $`x_i x_{i+1}`$. Set

```math
 \Delta_i=\det(x_i,x_{i+1})>0,\qquad
 \delta_i=\det(y_{i-1},y_i)>0.
```

Vary one vertex $`x_i`$ by $`tv`$ for fixed $`v`$ and small $`t`$ of either sign. The order and strict corners persist. To differentiate the minimized polar area at zero we may hold its center fixed. Here is a justification. The polar area $`F(t,o)`$ is smooth near $`(0,0)`$ because its vertices are obtained by solving successive pairs of linear equations with nonzero determinants. The minimizing centers $`o_t`$ tend to zero. Indeed they remain bounded, and no subsequence can approach the boundary of the limiting polygon, by the disk and triangle estimate above and the bounded trial value $`F(t,0)`$. Each limit must minimize $`F(0,\cdot)`$ by continuity and comparison with every fixed interior center. Now

```math
 F(t,o_t)-F(0,o_t)\le F(t,o_t)-F(0,0)\le F(t,0)-F(0,0).
```

Both outer differences are $`t\,\partial_t F(0,0)+o(|t|)`$ by the mean value theorem. This proves the differentiation rule.

Differentiating the two area formulas at fixed center gives

```math
 \begin{aligned}
 2A'&=\langle\Delta_{i-1}y_{i-1}+\Delta_i y_i,v\rangle,
 \\ 2B'&=-\delta_i\langle y_{i-1}+y_i,v\rangle .
 \end{aligned}
```

For the first identity differentiate $`\det(x_{i-1},x_i)+\det(x_i,x_{i+1})`$. For example $`\Delta_i\langle y_i,v\rangle=\det(v,x_{i+1}-x_i)`$ by evaluation at both endpoints. For the second identity among the polar supporting lines only the line $`\langle x_i,y\rangle=1`$ of the polar moves. Its outward normal speed at $`y`$ is $`-\langle v,y\rangle/|x_i|`$ by differentiation. Integrate this affine speed over the edge, whose length is $`|x_i|\delta_i`$ by the triangle area formula. This integration computes the derivative because the displaced strip has width equal to the speed times $`t`$ up to $`O(t^2)`$, and the two endpoint corrections have area $`O(t^2)`$.

The derivative of the product vanishes for every $`v`$. Comparing coefficients of the independent vectors $`y_{i-1},y_i`$ gives

```math
 B\Delta_{i-1}=A\delta_i=B\Delta_i.
```

Thus all $`\Delta_i`$ equal a common $`\Delta`$ and all $`\delta_i`$ equal a common $`\delta`$. The first equality of consecutive determinants implies $`x_{i-1}+x_{i+1}=a_i x_i`$. In the basis $`(x_{i-1},x_i)`$ the two polar functionals have rows $`(1,1)`$ and $`(a_i-1,1)`$. Hence $`\delta\Delta=2-a_i`$, making $`a_i`$ constant.

It follows from this recurrence that the linear map taking $`x_1,x_2`$ to $`x_2,x_3`$ advances every vertex by one. It preserves orientation and its $`j`$th power is the identity. Summing the Euclidean inner products of the images under its first $`j`$ powers gives an invariant inner product. In orthonormal coordinates for this inner product the map is a rotation, so the polygon is regular. By rotational symmetry and uniqueness its minimizing center is the center of the polygon.

With circumradius one the areas of a regular $`j`$-gon and its polar are $`j\sin(\pi/j)\cos(\pi/j)`$ and $`j\tan(\pi/j)`$. Their product is $`j^2\sin^2(\pi/j)`$, increasing with $`j`$ since $`\sin x/x`$ decreases on $`(0,\pi)`$. This proves (8), and hence (1).
