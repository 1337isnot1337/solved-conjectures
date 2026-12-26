# Equality in the triangle area ratio of Erdős, Purdy and Straus

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`S`$ consist of $`n\ge6`$ distinct points in the real plane, with at least one noncollinear triple. Write $`t,T`$ for the least and greatest **positive** areas of triangles determined by $`S`$, and put $`k=\lfloor(n-1)/2\rfloor`$.

**Theorem.** The sets with $`T/t\le k`$ are precisely the following, up to invertible affine maps. Each has $`T/t=k`$.

* **Two parallel rows.** Take $`(0,0),(1,0),\ldots,(k,0)`$ and $`n-k-1`$ points on $`y=1`$. In increasing order of their first coordinates, the gaps on the second row are at least one and their sum is at most $`k`$.
* **Seven points.** The vertices and center of a regular hexagon.
* **Nine points.** The square grid $`\{0,1,2\}^2`$.

For even $`n`$ there is one affine class. For odd $`n`$ two row configurations are equivalent exactly when their lists of gaps on the shorter row agree up to reversal.

Erdős, Purdy and Straus gave the two-row construction on p. 45 of *On a problem in combinatorial geometry* (1982), <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=1>. Their Theorem 2.1 proves the minimum for $`n>37`$ and affine uniqueness for even $`n\ge38`$, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=2>. Their proof describes the freedom in the odd row spacings, and they give both exceptional examples on p. 51, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=7>.

For the minimum, lacon909-afk proved the seven-point bound, which also implies the eight-point bound by deletion, <https://github.com/lacon909-afk/seven-point-triangle-area-ratio/blob/44e1d4ac4c30813fac7acb0c6916622ab2e7b3a8/SevenPointAreaRatio.tex>. Ryan O’Keeffe announced the sharp bound at nine and ten, <https://doi.org/10.5281/zenodo.25361715>. Here we prove that the list of attaining sets is exhaustive at every order from six on.

## 1. Lines with many points

Scale areas so $`t=1`$ and suppose $`T\le k`$. In affine coordinates we sometimes use the absolute determinant of the two difference vectors to measure area. We specify the unit each time. An affine change multiplies all areas by the same factor.

With an apex off a line, the triangles on successive intervals of the points on that line have areas at least one and their sum is at most $`k`$. Hence there are at most $`k+1`$ points on a line. If there are $`k+1`$, every one of these areas is one for every off-line apex. The intervals are equal and the absolute height of the apex is fixed. In coordinates putting the row at $`(i,0)`$ for $`0\le i\le k`$ and the other heights at $`\pm1`$, absolute determinants now give our normalized areas.

If $`(x,1),(z,-1)`$ both occur, the two ends of the row give

```math
 |x+z|\le k,\qquad |x+z-2k|\le k.
```

Thus $`x+z=k`$ for every opposite pair. Each sign would allow only one point, yet at least three points are off the row. They therefore lie on a single parallel line. Every positive triangle has a base on one of the rows and its area is the length of that base. This proves both the necessity and the sufficiency of the gap conditions.

For even $`n`$ the second row has $`k`$ gaps, so each equals one. For odd $`n`$ the first row is the unique line with $`k+1`$ points, since a transversal meets the two rows at most twice. A map between two normalized configurations must carry the unit step there to itself or its negative. Its linear part acts the same way on the other row. Reflection realizes reversal and a shear $`(x,y)\mapsto(x+cy,y)`$ adjusts the offset arbitrarily. Neither exceptional set has a line of $`k+1`$ points.

For the hexagon use $`0,\pm(1,0),\pm(0,1),\pm(1,1)`$. Sending the two basis vectors to unit vectors at angle $`120^\circ`$ gives a regular hexagon and its center. In double coordinate area, the determinants are integral and one occurs. Each minor of two position vectors has absolute value at most one, so the sum of the three cyclic minors for a triangle has absolute value at most three. The points $`(1,0),(0,1),(-1,-1)`$ attain three. In the grid, double areas are again integral, one occurs in a unit cell and the maximum is four at three corners. Indeed, area is convex in each vertex separately, so a maximum over the square is attained on corners.

## 2. Counting faces at equality

Assume henceforth that every line has at most $`k`$ points. Write $`K`$ for the convex hull, $`A`$ for its area, $`m`$ for its number of extreme vertices and $`h`$ for the number of points of $`S`$ on its boundary. Let $`s_i`$ count the intervals on side $`i`$ between successive points of $`S`$. Thus $`1\le s_i\le k-1`$ and $`\sum_i s_i=h`$. The triangle on consecutive full sides $`i,i+1`$ is an *ear* of area $`e_i`$. Indices are cyclic. Put $`L=\sum_i e_i^{1/3}`$.

We use the two geometric inequalities in §2, equation (1), of the companion proof *The sharp triangle area ratio of Erdős, Purdy and Straus*, <https://github.com/1337isnot1337/solved-conjectures/blob/4acd920ad960fec82af3616f354552f6758397dd/research/erdos-purdy-straus-areas/PROOF.md#L23-L34>. Its Appendices A and B prove them. The first is Blaschke’s triangle theorem, also the triangle case of Sas’s theorem, quoted in the 1982 paper as Theorem 1.2. The second follows from the affine perimeter estimate in Dawid Trela’s proof of Proposition 4.1, <https://arxiv.org/pdf/2611.33233#page=6>.

```math
 A\le\frac{4\pi}{3\sqrt3}T\lt 2.42T,\qquad
 L^3\le4m^2\sin^2(\pi/m)A\lt 4\pi^2 A. \tag{1}
```

Here the maximum over $`K`$ equals $`T`$ by separate convexity. In particular $`L^3\lt 96k`$, and for $`m=6`$ we have $`L^3\le36A\lt87.12k`$.

A triangulation using all points has $`2n-h-2`$ faces inside $`K`$. Start with $`m-2`$ faces, then insert boundary and interior points. A boundary point adds one face and an interior point adds two, including when it splits an internal edge. We can prescribe any positive-area triangle with vertices in the set as a union of faces. Start with that triangle and insert all other points in turn. Split incident faces when a point falls in a face or on an edge. For a point outside the current hull join it to the endpoints of each boundary interval whose supporting line strictly separates the point from the hull interior. The resulting triangles fill exactly the added region, with collinear continuations contributing no area. Each face has area at least one.

**Six points.** Here $`k=2`$ and there is no collinear triple left to consider. Since $`10-h\le A\lt4.84`$, all six points are extreme. Include a largest triangle in a triangulation. The other three faces have area at least three in total, whereas $`A-T\lt1.42T\le2.84`$. This proves uniqueness at six by §1.

We now treat **odd** $`n=2k+1`$, $`k\ge3`$. Section 8 will deduce all remaining even cases. A maximum triangle can contain $`k`$ unit faces at equality, so the strict bound on its face count in the companion proof does not apply. We start with

```math
 4k-h\le A\lt2.42k,\qquad h>1.58k. \tag{2}
```

### A strip next to a side

For a side of length $`b`$ with $`s`$ intervals, let $`H`$ be the greatest height above it and $`B=bH/2\le k`$. A shortest interval has length at most $`b/s`$, so every point off the side has height at least $`d=2s/b`$. There are $`2k-s>k`$ such points. They are noncollinear, so $`\rho=d/H=s/B\lt1`$.

Let $`w(y)`$ be the section length of $`K`$ at height $`y`$. Interpolation of the sections gives $`w(vd)\ge(1-\rho)b+\rho w(vH)`$ for $`0\le v\le1`$. Integrating, the strip below height $`d`$ has area at least $`2s+\rho^2(A-2B)`$. The hull of the remaining points lies above this strip and has area at least $`2k-s-2`$ by triangulation. Thus

```math
 s\le 2+(A-2k)(1-\rho^2)-2\rho^2(k-B). \tag{3}
```

If $`A\lt 2k`$, every side has just one interval. Then (2) forces $`m=h=2k+1`$, impossible since $`L\ge m`$ and $`(2k+1)^3>96k`$ for $`k\ge3`$. Hence $`A\ge2k`$. From $`\rho\ge s/k`$ we obtain

```math
 A\lt ck,\quad c>2
 \quad\Longrightarrow\quad s\lt2+(c-2)k(1-s^2/k^2). \tag{4}
```

### At a corner

Write $`p,q`$ for the interval counts on two adjacent sides and $`e`$ for their ear area. Triangulating with just the points on those sides gives $`e\ge p+q-1`$. If $`p,q\ge2`$, let $`x,y`$ be the first interval lengths from their common endpoint as fractions of the corresponding sides. Taking the first point on one side as apex over the remaining intervals on the other gives $`p-1\le e(1-x)y`$ and $`q-1\le ex(1-y)`$. Add square roots and apply Cauchy–Schwarz to get

```math
 e\ge(\sqrt{p-1}+\sqrt{q-1})^2 \qquad (p,q\ge2). \tag{5}
```

These lower bounds also apply to two nonparallel segments sharing an endpoint, including a side and a chord. Compare the strip and corner arguments in Erdős, Purdy and Straus, Lemmas 2.9 and 2.11, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=5>.

For an upper bound take the two full sides as coordinate unit vectors. The two supporting lines give nonnegative coordinates on $`K`$. Comparing triangles on those sides with $`T`$ makes each coordinate at most $`T/e`$. The enclosing parallelogram has area $`2e(T/e)^2`$, whence

```math
 e\le 2T^2/A\le 2k^2/A\le k. \tag{6}
```

For $`m\ge5`$ the first inequality is strict since the hull cannot fill the parallelogram. In particular $`e\lt k`$, and no maximum triangle uses two hull sides, since $`e=T`$ would force $`A\lt2T`$.

## 3. Triangles and quadrilaterals

If $`m\le4`$, then $`2k\le A\le2T\le2k`$. A triangular hull is impossible. In a quadrilateral each diagonal divides the area in half. Thus the other two vertices have equal heights on opposite sides of that diagonal, so the diagonal bisects the other one. The hull is a parallelogram.

Now (3) gives $`s_i\le2`$ and (2) gives $`h\ge2k`$, so $`k=3`$ or $`4`$. For $`k=3`$, adjacent twos violate (5). Thus $`h=6`$, with two opposite sides split and one interior point. Joining that point to the intervals on the split sides gives four triangles of total area $`A/2=3`$ by equal base lengths and complementary heights. This is impossible.

For $`k=4`$ each side is split, $`h=8`$ and one point is interior. Joining it to the eight intervals gives eight unit triangles since $`A=8`$. Equal areas on each side imply bisection. The interior point is equidistant from each pair of opposite sides, so it is the center. This gives the grid.

## 4. Pentagons

A largest triangle on extreme vertices has exactly one hull side. It must have one since no three vertices of a pentagon are pairwise nonadjacent, and (6) excludes two. Label the hull cyclically $`U,V,Q,W,P`$, with $`UVW`$ the triangle. Write $`eT,fT`$ for the areas of the two remaining triangles $`UWP,VWQ`$, interchanging labels if needed so $`e\ge f`$.

We recall the pentagon estimate from §6 of the companion proof. See also Ismailescu, Kim and Wang, Theorem 2.2, <https://arxiv.org/pdf/2104.12172#page=5>. In barycentric coordinates on $`UVW`$,

```math
 P=(u,-e,1+e-u),\qquad Q=(-f,v,1+f-v).
```

Each coordinate is a signed area divided by $`T`$, so $`e\le u\le1`$ and $`f\le v\le1`$. Expanding the area of $`UPQ`$ gives $`e(1+f)+v(1-u)\le1`$. Therefore $`f\le e\le1/(1+f)`$, so $`f\le(\sqrt5-1)/2`$. The function $`f+1/(1+f)`$ is increasing for $`f\ge0`$. It follows that

```math
 A/T=1+e+f\le\sqrt5\lt 2.24.
```

Thus $`h>1.76k`$. If $`UV`$ has $`s`$ intervals, the other four sides have $`h-s`$ between them, so $`h-s-2\le A-T\lt1.24k`$ by the first corner bound. Combining this with (4) gives

```math
 0.52k-2\lt s\lt 2+0.24k(1-s^2/k^2).
```

Hence $`k\le14`$. The upper bound holds on every side. Its right side decreases with $`s`$ and increases with $`k`$.

* For $`10\le k\le14`$, testing $`s=5`$ at $`k=14`$ gives $`s_i\le4`$. For $`k\ge12`$ this gives $`h\le20`$, too small. For ten and eleven, adjacent fours would give an ear of area at least twelve by (5). At most two fours fit, so $`h\le17`$, again too small.
* For $`6\le k\le9`$, testing four at nine gives $`s_i\le3`$. At nine even fifteen intervals are too few. At seven and eight, adjacent threes are impossible by (5) and $`e_i\lt k`$, so $`h\le12`$.
* At six $`h\ge11`$. Some three must be next to at least a two, since pairing each three with a following one would give $`h\le10`$. By (5) and (6), $`A\le72/(1+\sqrt2)^2\lt13`$, forcing $`h\ge12`$. Adjacent threes are impossible. The counts are therefore $`3,3,2,2,2`$ in some order. Each of the two remaining triangles has area at least four by (5), yet $`A-T\lt1.24\cdot6`$.
* For $`3\le k\le5`$, testing three at five gives $`s_i\le2`$. At five, $`h\ge9`$, so at least three of the four sides other than $`UV`$ have two intervals. One remaining triangle has area at least four by (5) and the other at least two. Thus $`e\ge4/5`$ and $`f\ge2/5`$, contradicting $`e(1+f)\le1`$. At four, adjacent twos are impossible by (5) and $`e_i\lt k`$, so $`h\le7`$, too small.

At $`k=3`$ we have $`h=6`$ or $`7`$. We treat six boundary points in §7. With seven, two nonadjacent sides each contain three points by (5). We use the supporting lines from §4 of lacon909-afk’s proof, <https://github.com/lacon909-afk/seven-point-triangle-area-ratio/blob/44e1d4ac4c30813fac7acb0c6916622ab2e7b3a8/SevenPointAreaRatio.tex#L69-L77>. We need the endpoint case where a triangle can have area exactly $`T/3`$.

Direct the two sides $`AB,CD`$ counterclockwise and call the seventh point $`E`$. Write $`[XYZ]`$ for signed area divided by $`T`$, positive in counterclockwise order, and set $`F(X)=[ABX]`$, $`G(X)=[CDX]`$, $`p=F(C)`$, $`q=G(A)`$. Each function takes values in $`[2/3,1]`$ on points of $`S`$ off its own line, by adding the two interval areas. The identity from §6 of the companion proof gives

```math
 pG(X)+qF(X)-pq=(q-G(B))[ACX].
```

The affine functions agree at $`A,C,B`$. At $`X=E`$ the right side is at most $`1/3`$ in absolute value. The left side is at least

```math
 \tfrac23(p+q)-pq
 =\tfrac49-(p-\tfrac23)(q-\tfrac23)\ge\tfrac13.
```

Equality forces $`p=q=1`$ and $`G(B)=2/3`$. But bilinearity gives $`F(D)-F(C)=G(A)-G(B)=1/3`$, so $`F(D)=4/3`$, impossible.

## 5. Six or more vertices

Suppose $`m\ge6`$. For an upper bound $`M>1`$ on the $`s_i`$ write $`x=M^{1/3}`$ and $`D=1+x+x^2`$. We will choose $`M`$ so that

```math
 e_i^{1/3}\ge1+\frac{s_i+s_{i+1}-2}{D},\qquad
 L\ge m+\frac{2(h-m)}{D}. \tag{7}
```

The second inequality sums the first. Its right side increases with $`m`$ at fixed $`h`$.

### All $`k\ge12`$

Take $`r=0.42k`$ and $`M=1+r`$. Indeed, if $`s_i>1+r`$, (4) with $`c=2.42`$ gives $`u>0.42(0.42+u)^2`$ for $`u=1/k`$. The difference of the two sides is increasing on $`[0,1/12]`$ and still negative at $`1/12`$.

At a corner put $`a=s_i-1`$, $`b=s_{i+1}-1`$, $`z=a+b`$. If $`z\le r`$, use $`e_i\ge1+z`$ and the chord of $`(1+z)^{1/3}`$ on $`[0,r]`$, of slope $`1/D`$. Otherwise write $`z=r+w`$, $`w>0`$. Both $`a,b`$ are positive integers at most $`r`$. We have $`ab\ge z-1`$ and $`ab\ge rw`$ by expanding $`(a-1)(b-1)`$ and $`(r-a)(r-b)`$. Thus (5) gives

```math
 e_i\ge r+w+2\sqrt{ab}\ge r+w+2\sqrt{rw}.
```

Since $`e_i\le k=50r/21`$ and $`1.3+2\sqrt{0.3}>50/21`$, we have $`w\lt0.3r`$. We claim $`2\sqrt{ab}\ge1+3w`$.

* If $`w\le1`$, use $`ab\ge z-1>4`$.
* If $`w>1`$, then $`k\ge13`$. Indeed at twelve the integer $`z`$ would lie strictly between $`6.04`$ and $`6.552`$. Thus $`r\ge5.46`$. The concave function $`2\sqrt{rw}-3w`$ exceeds one at both ends of $`[1,0.3r]`$, since $`2\sqrt r-3>1`$ and $`(2\sqrt{0.3}-0.9)r>1`$.

Using $`1+r/D=x`$, $`D>x^2`$ and $`x^3=r+1`$ gives

```math
 (1+z/D)^3=(x+w/D)^3
 \lt r+1+w(3+3w/r+(w/r)^2)
 \lt r+1+4w\le e_i.
```

This proves (7) without assuming $`r`$ integral.

Put $`j=6`$ for a hexagon and $`j=7`$ otherwise. We have $`x>1.82`$, $`D>6`$. Using (2) and $`r/D=x-1`$ in (7) gives

```math
 L>C(x-1)+2j/3,\qquad C=158/21.
```

The cube of the right side divided by $`k`$ increases with $`x`$. Indeed $`k=(x^3-1)/0.42`$, so the derivative has the sign of $`(C-2j/3)x^2-C>0`$. At $`k=12`$ the right side exceeds $`10.16`$ for $`j=6`$ and $`10.83`$ for $`j=7`$. Their cubes exceed $`87.12\cdot12`$ and $`96\cdot12`$ respectively, contradicting (1).

### The range $`3\le k\le11`$

Here all counts are at most five by (4). For $`1\le p,q\le5`$ we use the stronger estimate

```math
 e^{1/3}\ge p^{1/3}+q^{1/3}-1,\qquad
 L\ge2\sum_i s_i^{1/3}-m. \tag{8}
```

If one count is one, use $`e\ge p+q-1`$. Otherwise set $`a=p-1,b=q-1`$. By (5) it suffices to prove that

```math
 (\sqrt a+\sqrt b)^{2/3}+1-(1+a)^{1/3}-(1+b)^{1/3}
```

is nonnegative on $`[1,4]^2`$. Its derivative in $`a`$ has the sign of $`(2a+1)/a^{3/2}-\sqrt b`$, a decreasing expression. The minimum is at an endpoint in each variable. For $`(1,1),(1,4),(4,4)`$ the three checks are

```math
 \sqrt[3]4+1>2\sqrt[3]2,\qquad
 \sqrt[3]9+1>\sqrt[3]2+\sqrt[3]5,\qquad
 \sqrt[3]{16}+1>2\sqrt[3]5.
```

These follow by cubing the rational bounds $`\sqrt[3]2\lt1.26`$, $`\sqrt[3]5\lt1.71`$, $`\sqrt[3]4>1.58`$, $`\sqrt[3]9>2`$, $`\sqrt[3]{16}>2.5`$. The chord on $`[1,M]`$ in (8) gives (7).

The table rules out $`h\ge H`$ for each indicated vertex count. The entries $`\ell`$ satisfy $`L\ge\ell`$ at and above the threshold. In the first pair of columns $`\ell^3>87.12k`$, and in the second $`\ell^3>96k`$, contradicting (1). All decimals denote rationals.

| $`k`$ | $`M`$ | $`H`$ for $`m=6`$ | $`\ell`$ | $`H`$ for $`m\ge7`$ | $`\ell`$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 7 | 6.519 | 7 | 7 |
| 4 | 2 | 8 | 7.039 | 8 | 7.519 |
| 5 | 3 | 10 | 7.76 | 9 | 7.88 |
| 6 | 3 | 11 | 8.20 | 10 | 8.324 |
| 7 | 3 | 12 | 8.64 | 12 | 9.20 |
| 8 | 4 | 13 | 8.869 | 13 | 9.34 |
| 9 | 4 | 15 | 9.51 | 15 | 10.12 |
| 10 | 5 | 16 | 9.72 | 16 | 10.19 |
| 11 | 5 | 18 | 10.25 | 18 | 10.90 |

To check $`M`$, test $`s=M+1`$ in (4) with $`c=2.42`$ at the largest $`k`$ in each group, namely $`4,7,9,11`$. The respective upper bounds are below $`3,4,5,6`$. For $`\ell`$ substitute $`m=6`$ or $`7`$ and $`h=H`$ into (7), except for the two hexagon entries below. At $`M=2`$ use $`1/D=\sqrt[3]2-1>0.2599`$. At $`M=3,4,5`$ use $`D\lt4.53,5.12,5.64`$ respectively, from the cube-root upper bounds $`1.443,1.588,1.71`$.

For hexagons at $`k=8,10`$, first decrease counts to total $`H`$ if necessary. Moving a unit from one count to another at least as large decreases the sum of cube roots by concavity. With the bounds $`1\le s_i\le M`$, the minimizing lists up to permutation are therefore

```math
 (4,4,2,1,1,1),\qquad (5,5,3,1,1,1).
```

By (8) they give $`4\sqrt[3]4+2\sqrt[3]2`$ and $`4\sqrt[3]5+2\sqrt[3]3`$ as lower bounds for $`L`$. Use $`\sqrt[3]4>1.5874`$, $`\sqrt[3]5>1.709`$ and $`\sqrt[3]3>1.442`$. In particular $`8.869^3>696.96`$.

By (2) the remaining hexagons have $`(k,h)=(3,6),(4,7),(5,8),(5,9),(6,10)`$. For $`m\ge7`$ only $`(4,7),(5,8)`$ remain, and $`m=7`$ since $`8^3>96\cdot5`$.

## 6. The remaining hexagons and heptagons

### Hexagons

Joining three alternate vertices partitions the hexagon into a triangle and three ears. The other choice of alternate vertices uses the other three ears. In each triple, the side pairs at the ears use every side once and the three areas sum to at least $`A-k`$.

We use concavity again. With lower bounds on the three areas, we can first reduce their total to the stated minimum whenever the lower bounds permit. Then transfer as much area as possible from the smallest entry above its lower bound to the largest entry below its upper bound, provided the donor is no larger than the recipient. Such a transfer decreases the sum of cube roots.

**$`k=6,h=10`$.** Here $`A\ge14`$. By (6) each ear has area at most $`72/14\lt(1+\sqrt2)^2`$, so a three can only be next to a one. Within a triple the four extra intervals beyond the six mandatory ones therefore split among the three pairs as $`0,2,2`$ or $`1,1,2`$. The ordered areas are at least $`1,3,3`$ or $`2,2,3`$ respectively, with total at least eight. Concentrating the excess gives $`1,3,4`$ or $`2,2,4`$, and the first has the smaller sum of cube roots. Thus

```math
 L\ge2(1+\sqrt[3]3+\sqrt[3]4)>8.058,\qquad 8.058^3>522.72.
```

This contradicts $`L^3\lt87.12\cdot6`$.

**$`k=5,h=8`$.** Now $`A\ge12`$. Each ear has area in $`[1,25/6]`$ by (6) and each triple has total at least seven. Concentrating seven units gives $`1,11/6,25/6`$. Thus $`L\ge2(1+\sqrt[3]{11/6}+\sqrt[3]{25/6})>7.64`$, whose cube exceeds $`435.6`$. The two radicals exceed $`1.22`$ and $`1.60`$.

**$`k=5,h=9`$.** Here $`11\le A\lt12.1`$. The three extra intervals in a triple cannot all belong to one pair. With $`s_i\le3`$ this would require a two beside a three, contradicting (5). At least two ears in the triple thus have area at least two. The total is at least $`A-5`$, so concentrating gives $`1,2,A-8`$. Consequently

```math
 L^3\ge8(1+\sqrt[3]2+\sqrt[3]{A-8})^3>36A.
```

For the strict inequality, the middle expression exceeds $`396`$ at $`A=11`$, and its derivative $`8(1+(1+\sqrt[3]2)/(A-8)^{1/3})^2`$ exceeds $`36`$ throughout, using $`\sqrt[3]{4.1}\lt1.61`$. This contradicts (1).

**$`k=4,h=7`$.** Here $`A\ge9`$, so every ear has area at most $`32/9\lt4`$. There is one point inside a hull side and there are two interior points. In each partition at least one interior point lies in a closed ear. Otherwise the central triangle would strictly contain both, requiring at least five faces of area at least one each.

The ear containing the split side cannot contain such a point. A point strictly inside that ear would give at least four faces using also the side mark. A point on its internal chord would give area at least four by (5) applied to the chord and split side. Thus a different ear has area at least two by subdivision, as does the ear on the split side. In both triples the ordered areas are at least $`1,2,2`$. This gives $`L\ge2+4\sqrt[3]2>7.039`$, already excluded at four.

### Heptagons

**$`k=4,h=7`$.** Two points are interior. Every ear has area below two, since one such area of at least two would imply

```math
 L^3\ge(6+\sqrt[3]2)^3>7.2599^3>4(22/7)^2\cdot9.68>4\pi^2 A.
```

No interior point can belong to a closed ear, even on its chord. Index the vertices modulo seven and let $`Q_i`$ be the closed quadrilateral on $`i,i+1,i+2,i+3`$. Together with two ears it leaves the triangle on $`i,i+3,i+5`$. That triangle cannot strictly contain both interior points, so $`Q_i`$ must contain at least one. The chord from $`i`$ to $`i+3`$ separates $`Q_i`$ and $`Q_{i+3}`$, which meet only at vertex $`i+3`$. They must contain different interior points. Stepping by three would alternate the two points around a cycle of length seven, impossible.

**$`k=5,h=8`$.** There are twelve faces and $`12\le A\lt12.1`$. Each positive triangle of $`S`$ has area in $`[j,j+0.1)`$ for some positive integer $`j`$. Indeed, prescribe it in a triangulation as in §2. The total excess of the twelve face areas over one is less than $`0.1`$, and the triangle is a union of $`j`$ faces.

One side $`PQ`$ has an extra point $`X`$. Name its ends so $`PX\le XQ`$. For each of the five extreme vertices $`V`$ off that side, the area of $`PXV`$ is at most $`5/2`$. Put $`P=0,X=(1,0)`$ in coordinates with positive heights off the side and with absolute determinants giving normalized area. The five heights belong to $`[1,1.1)\cup[2,2.1)`$. Three vertices $`U,V,W`$ have heights in one interval. Choose $`y_U`$ smallest among the three. Expanding gives

```math
 y_U\det(V,W)+y_V\det(W,U)+y_W\det(U,V)=0.
```

Replace only the coefficients $`y_V,y_W`$ outside the determinants by $`y_U`$. Each determinant has magnitude at most five, so the absolute change is less than $`2\cdot0.1\cdot5=1`$. The new expression is $`y_U`$ times the signed area of $`UVW`$. But $`y_U\ge1`$ and three extreme vertices are noncollinear, a contradiction.

## 7. Seven points with six on the boundary

The following choice of three rays also occurs in the [seven-point proof by lacon909-afk](https://github.com/lacon909-afk/seven-point-triangle-area-ratio/blob/44e1d4ac4c30813fac7acb0c6916622ab2e7b3a8/SevenPointAreaRatio.tex#L32-L38).

There is one interior point $`O`$, which we take as origin. The hull has five or six vertices. Some three extreme vertices strictly enclose $`O`$. Indeed, if the ray opposite any vertex meets the relative interior of a side, use that vertex and the two ends of the side. Otherwise the vertices come in opposite pairs of rays. There must be six. In cyclic order write their directions as $`a,b,c,-a,-b,-c`$. The directions $`a,c,-b`$ have all three successive angular gaps below $`\pi`$, so they give the required triangle.

Every triangle of the set strictly enclosing $`O`$ splits at $`O`$ into three positive triangles, each of area one since $`T\le3`$. Hence its centroid is $`O`$. For one such triangle choose coordinates $`A=(1,0), B=(0,1), C=(-1,-1)`$. Absolute determinants give normalized area.

Let $`P`$ be any of the other three boundary points, including a possible point inside a side. Unless $`P`$ lies on a ray opposite $`A,B`$ or $`C`$, the vector $`-P`$ is a strictly positive combination of two of them. Together with $`P`$ those two strictly enclose $`O`$. Their centroid condition would force $`P`$ to be the third point already used. Each ray from an interior point meets the boundary once, so the remaining points are $`-\lambda A,-\mu B,-\nu C`$ for positive $`\lambda,\mu,\nu`$. They too strictly enclose $`O`$. Their three triangles with $`O`$ give $`\lambda\mu=\mu\nu=\nu\lambda=1`$. All three factors are one. This is the centered hexagon of §1, which also excludes a pentagon with a point inside a side.

## 8. Even orders by deletion

Let $`n=2k+2\ge8`$ and suppose no line contains $`k+1`$ points. Every deletion leaves a noncollinear set of $`2k+1`$ points with ratio at most $`k`$, since the maximum cannot increase and the positive minimum cannot decrease. A deletion cannot create a line of $`k+1`$ points. By the odd classification every deletion must therefore give the centered hexagon at $`k=3`$ or the grid at $`k=4`$.

In either case every deletion leaves exactly one interior point, the center of the remaining hull. The original set must have an interior point, since a point interior to a smaller hull is interior to the full hull. Deleting an interior point preserves the hull, so the original set has exactly two interior points. Delete each in turn. The two distinct survivors would both have to be the center of the same hull, which is unique since two distinct central symmetries would compose to a nonzero translation preserving a bounded set. This contradiction leaves only the two equal rows of §1.
