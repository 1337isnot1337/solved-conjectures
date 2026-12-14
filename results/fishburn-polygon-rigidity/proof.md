# The regular-polygon threshold for intervertex distances

**Prior work (noted 14 December 2026).** [jeanfelixM](https://github.com/jeanfelixM) proved the same eventual threshold, its sharpness and the same extremizers earlier, in a [manuscript](https://github.com/jeanfelixM/open-math-agents/blob/21a60438428c648c1628e4da329c0d1feb13df8c/research/erdos-132/new-motion/fishburn-exact.md) made public on 2 December 2026. Its large-circle and bounded-radius input is in a [companion note](https://github.com/jeanfelixM/open-math-agents/blob/21a60438428c648c1628e4da329c0d1feb13df8c/research/erdos-132/sharp/extremal.md) and its [finite-rank circle lemma](https://github.com/jeanfelixM/open-math-agents/blob/21a60438428c648c1628e4da329c0d1feb13df8c/research/erdos-132/continue-finite/large-circle.md). Cite that manuscript for the theorem below. This page, written on 11 December 2026, is a later proof by a different argument. It is unranked and is not counted as a new resolution. The inverse theorem in Sections 1–4 has different hypotheses: $`D\le Cn`$ with $`n^{1-1/4096}`$ points in convex position, where the companion note assumes $`D\le n`$ with $`An^{47/48}`$ such points. See [sources](sources.md#earlier-proof).

## Statement

For a set $`P`$ of $`n`$ distinct points in the Euclidean plane write $`D=D(P)`$ for its number of distinct positive distances. Convex position means that every point is a vertex of the convex hull. Call $`P`$ **regularly contained** if it is a subset of the vertices of some regular polygon, of any finite order.

Let $`f(n)`$ be the threshold in [Fishburn's Proposition 1](sources.md). Thus for $`n\ge 7`$ it is the largest nonnegative integer $`t`$ for which every set of $`n`$ points in convex position with $`D\le \lfloor n/2\rfloor+t`$ is regularly contained. Fishburn conjectured that $`f`$ is unbounded.

**Theorem.** Put $`N=\lceil n/2\rceil`$. For all sufficiently large $`n`$, the least possible $`D`$ in convex position without regular containment is $`\lfloor 3N/2\rfloor-1`$. Equivalently,

```math
 f(n)=\left\lfloor\frac{3N}{2}\right\rfloor
       -\left\lfloor\frac n2\right\rfloor-2 .
```

In particular $`f(n)=n/4+O(1)`$. This proves unboundedness. It does not determine all the exceptional small orders.

The main step is a structural result of independent interest.

**Inverse theorem.** Fix $`C>0`$. Suppose $`D\le Cn`$ and $`P`$ contains at least $`n^{1-1/4096}`$ points in convex position. For all sufficiently large $`n`$ there is a point $`o`$ such that $`P\setminus\{o\}`$ lies on $`r=O_C(1)`$ circles centered at $`o`$. With $`S`$ the set of all polar angles of the noncentral points, taken in $`[0,2\pi)`$, one has $`|S-S|=O_C(n)`$ with ordinary real subtraction.

Conversely, those two bounds on the number of circles and on $`|S-S|`$ suffice for $`D=O_C(n)`$ by the cosine rule, with no convexity assumption. In the forward direction, writing $`m_1\ge\cdots\ge m_r`$ for the positive circle populations, we will also prove

```math
 D\ \ge\ \frac12\sum_{i=1}^r (r+1-i)m_i-O_C(n^{2/3})
 \ \ge\ \frac{(r+1)(n-1)}4-O_C(n^{2/3}).
 \tag{1}
```

Sections 1–4 prove the inverse theorem. Sections 5–7 give the exact threshold. See [sources and credits](sources.md) for dependencies, including the antecedents of the motion and angle arguments. Constants in $`O,\ll,\gg`$ may depend on fixed $`C`$.

## 1. Three consecutive anchors

We first give two observations about distances to ordered triples. They also work outside convex position.

Let $`A=(a_1,\ldots,a_l)`$ and $`X`$ be disjoint sets from $`P`$ of sizes comparable to $`m`$. Suppose that for each $`x\in X`$ the distances to $`A`$ in this order are monotone in either direction. Suppose also that each anchor $`a_i`$ sees distinct distances to the points of $`X`$. Set $`d=\max(1,D/m)`$. For an ordered triple $`T=(a,b,c)`$ of anchors, the **profile** of $`x`$ is

```math
 F_T(x)=(|x-a|^2,|x-b|^2,|x-c|^2).
```

**Counting profiles.** Split the list into disjoint triples of consecutive entries, ignoring at most two unused entries. If $`m`$ is sufficiently large, there is a fixed triple $`T_0`$ and there are $`\gg m/d^3`$ triples $`T`$ in this family, each satisfying

```math
 |F_{T_0}(X)\cap F_T(X)|\gg m/d^3 .
 \tag{2}
```

Indeed order the $`D`$ positive squared lengths by rank. For each pin $`x`$ the sum of the rank spans of its triples is at most $`D`$ by monotonicity. At least half have span $`O(d)`$. Among these incidences there are $`O(Dd^2)=O(md^3)`$ possible profiles, by choosing the first rank and two offsets. There are $`\gg m^2`$ incidences, with no profile repeated within one triple because the first anchor has distinct distances to $`X`$. Cauchy–Schwarz therefore gives

```math
 \sum_{T_0,T}|F_{T_0}(X)\cap F_T(X)|\gg m^3/d^3 .
```

Choose a row at least as large as the average. Entries smaller than a sufficiently small constant times $`m/d^3`$ account for at most half this row sum, and all entries are $`O(m)`$. This gives (2).

**Rigidity of shared profiles.** For any two ordered triples of distinct anchors, if they are not congruent in the indicated order, the common profiles on $`X`$ give that many distinct points of $`X`$ on one zero set of a nonzero polynomial of degree at most two. If they are congruent, one isometry sending the first triple to the second takes at least half that many points of $`X`$ back into $`X`$.

To see this, write $`a_i,b_i`$ for the anchors in the two triples, and $`x,y`$ for pins with the same profile. If the second triple is noncollinear, subtract the first squared distance equation from the two others. The rows $`b_i-b_1`$, $`i=2,3`$, are independent, so the equations give $`y=Lx+t`$ with $`L,t`$ fixed. The remaining equation is

```math
 |Lx+t-b_1|^2-|x-a_1|^2=0 .
```

If this vanishes identically then $`L^\mathsf{T}L=I`$ and $`La_1+t=b_1`$. The two differences of equations hold identically under the substitution, so the same identity holds at the other two anchors. This is congruence. We may interchange the triples if only the first is noncollinear.

If both are collinear, write $`b_3=(1-u)b_1+u b_2`$ with $`u\ne 0,1`$. Every common profile gives

```math
 |x-a_3|^2-(1-u)|x-a_1|^2-u|x-a_2|^2
      +u(1-u)|b_1-b_2|^2=0 .
```

An identity first forces $`a_3=(1-u)a_1+u a_2`$ by the linear part, then $`|a_1-a_2|=|b_1-b_2|`$. Finally, for congruent triples, a matched pair of pins is carried to one another by the unique congruence in the noncollinear case, or by one of two congruences differing by reflection in the target line in the collinear case. This follows by intersecting the first two circles and using the third distance. Distinct profiles give distinct pins on each side. This proves the observations.

## 2. Forcing a large circle

Choose a convex-position subset of size $`m\ge n^{1-1/4096}`$. From the boundary of its hull take a chain $`Q`$ of $`\gg m`$ vertices such that the forward chords have directions in a common interval of width at most $`\pi/3`$. For instance partition the directions of the directed boundary edges into six consecutive sectors. Choose a sector with at least $`m/6`$ edges. They form one cyclic run, and all forward chords within the run are positive sums of edge vectors in its sector.

Use the first half of this chain as the anchors and the other half as $`X`$. Moving along the chain strictly increases distance from an earlier point and strictly decreases distance to a later point, since the dot products of forward chords are positive. Thus Section 1 applies. Write $`b=c d^{-3}`$ for a sufficiently small absolute $`c>0`$.

If any of the triples in (2) is not congruent to $`T_0`$, at least $`bm`$ points of $`Q`$ lie on one conic or a line. A union of at most two lines contains at most four of these vertices. A quadratic with a finite real zero set has at most one real zero. For an irreducible noncircular conic, [Pach and de Zeeuw, Theorem 1.1](https://arxiv.org/abs/1308.0177v4) gives $`D\gg (bm)^{4/3}`$, impossible since $`bm\gg n^{1-4/4096}`$. This leaves a circle.

Otherwise (2) supplies a set $`G`$ of $`M\ge bm`$ distinct isometries, all with the same orientation sign, with

```math
 U_g=Q\cap g^{-1}Q,\qquad |U_g|\ge bm .
```

Indeed the maps send $`T_0`$ to disjoint triples. We used the larger orientation class and absorbed constant factors into $`c`$.

Here is the motion argument in detail. No nonzero translation can take three points of $`Q`$ back into $`Q`$. For three segments with the same directed vector, coincident supporting lines would give three collinear vertices. Otherwise interpolate the two outer parallel segments onto the middle line. The interpolated segment has the same length as the middle one and lies in the hull. Each endpoint of the middle segment must be an extreme point of the hull on that line, so the two segments must coincide. This represents each middle endpoint as a proper convex combination of two other vertices, a contradiction.

By Cauchy–Schwarz on $`Q`$,

```math
 \sum_{h,g\in G}|U_h\cap U_g|\ge b^2mM^2 .
```

Count this sum by $`h`$ and the image point in $`Q`$ under $`g`$. Squaring and applying Cauchy–Schwarz on those at most $`mM`$ choices gives

```math
 \sum_{h,g,g'\in G}|gU_h\cap g'U_h\cap Q|
 \ge b^4mM^3.
```

The terms with $`g=g'`$ cost at most $`mM^2`$, negligible since $`b^4M\to\infty`$. Fix distinct $`g,g'`$ with sum over $`h`$ at least $`b^4mM/2`$. At least $`b^4M/4`$ choices of $`h`$ have an intersection of size at least $`b^4m/4`$. Thus $`k=(g')^{-1}g`$ takes that many points from $`U_h`$ back into $`U_h`$. It preserves orientation and is neither the identity nor a translation. It is a rotation about a point $`w`$.

For these $`h`$, the conjugates $`hkh^{-1}`$ have the same rotation angle, since the signs of $`h`$ agree. Each takes at least $`b^4m/4`$ points of $`Q`$ into $`Q`$. Two distinct such rotations have matched domains in $`Q`$ intersecting in at most two points, since composing one with the inverse of the other gives a nonzero translation on the images of the common points. There are only $`O(b^{-4})`$ distinct conjugates. Otherwise select $`\lceil 8b^{-4}\rceil`$ of them. Their domains have union of size at least $`2m-O(b^{-8})>m`$, as $`b^8m\to\infty`$.

It follows that $`\gg b^8M`$ maps $`h`$ take $`w`$ to the same point, the center of this common conjugate. Averaging their matches on $`Q\setminus\{w\}`$ gives a point having $`\gg b^9M`$ images in $`Q`$. These images are distinct since an isometry of given sign is fixed by its action on two distinct points. They lie on one circle.

We have proved in either case that some circle of positive radius about $`o`$ contains $`L`$ points, where

```math
 L\gg b^{10}m\gg n^{1-31/4096}\ge n^{1-1/100}.
 \tag{3}
```

## 3. Comparing different pairs of radii

Call the points at a given positive radius from $`o`$ a shell. For a pair of radii $`a,b`$ (possibly equal), a distance between the shells has the form

```math
 (a^2+b^2-2ab\cos x)^{1/2},\qquad 0\le x\le\pi .
```

We use a translation argument twice, first to bound the number of shells and then to control overlaps between **all** their distance sets.

Suppose two different unordered radius pairs $`\{a,b\},\{a',b'\}`$, with repetitions retained, give $`T`$ common distances. The corresponding pairs of principal angles satisfy

```math
 \cos y=A+B\cos x,\qquad
 A=\frac{(a')^2+(b')^2-a^2-b^2}{2a'b'},\qquad
 B=\frac{ab}{a'b'}>0 .
```

Here $`(A,B)\ne(0,1)`$, since the sum of the squares and product determine the unordered positive pair. On the interior, $`y`$ is a function of $`x`$ whose second derivative has the sign of

```math
 (1-A^2-B^2)\cos x-AB(1+\cos^2 x).
```

This polynomial in $`\cos x`$ is not identically zero. Apart from a bounded number of points the graph thus splits into a bounded number of strictly convex or strictly concave arcs.

On any one arc, allow also a fixed sign and translation in each coordinate. Suppose that translating the selected points together with that arc by $`H`$ distinct vectors puts all the translated points into a grid of at most $`M`$ points. If there were $`t`$ selected points on the arc, then

```math
 tH\ll (MH)^{2/3}+M+H .
 \tag{4}
```

Indeed two different translates of the arc meet at most once, by strict monotonicity of its derivative. Join consecutive selected points on each translated arc. This gives a simple graph with at most $`M`$ vertices, at least $`tH-H`$ edges and at most $`H^2`$ crossings. One can subdivide at any additional grid points on the arcs first, thus avoiding edges through vertices while retaining simplicity. For completeness, if the resulting number of edges $`e`$ exceeds $`4M`$, sample vertices independently with probability $`p=4M/e`$. Crossing edges have four distinct endpoints. Deleting one edge per crossing gives a planar graph, so $`p^2 e\le 3pM+p^4H^2`$ in expectation. This proves (4).

**Number of shells.** Take $`U\subset[0,2\pi)`$ to be the $`L`$ angles of the circle in (3). We have $`|U-U|\le 4D+1`$, since each cosine gives at most four possible ordinary differences. From each nonempty shell take one fixed pin and measure its distances to the $`L`$ points. This gives at least $`(L-1)/2`$ positive distances per pin. The radius pairs used by different pins are distinct.

For two such pins compare their distance lists by (4). Each principal angle is the signed difference between a point angle and a fixed pin angle, modulo $`2\pi`$. After a bounded number of choices of signs and shifts the coordinates are point angles in $`U`$. Translating by $`(-U)\times(-U)`$ gives $`H=L^2`$, $`M\ll n^2`$. Thus the pairwise overlap is

```math
 O\big(1+n^{4/3}L^{-2/3}+n^2L^{-2}\big).
```

If there were at least $`\lceil 4(C+1)n/L\rceil`$ shells, use this many pins. The sum of the sizes of their lists exceeds $`(C+1)n`$ for large $`n`$, and the sum of their pairwise overlaps is $`o(n)`$ by (3). This contradicts $`D\le Cn`$. In particular, with $`\alpha=1/100`$,

```math
 r\ll n/L\ll n^\alpha .
 \tag{5}
```

**Entire distance sets.** Let $`S`$ now contain all distinct point angles from all positive shells. We have

```math
 n^{1-\alpha}\ll L\le |S|\le n,\qquad
 |S-S|\le 4r^2(D+1)\ll n^{1+2\alpha}.
```

Indeed for any two fixed shells a length, including zero, determines the cosine of an angle difference. Put $`K=|S-S|/|S|`$. We use

```math
 |S-S-S|\le K^3|S|\ll n^{1+8\alpha}.
 \tag{6}
```

Here is a short proof using the minimal growth argument of Petridis. Choose a nonempty $`X\subseteq S`$ minimizing $`\lambda=|X-S|/|X|\le K`$. For every finite $`Z`$,

```math
 |X+Z-S|\le\lambda|X+Z| .
```

Add the elements $`z`$ of $`Z`$ one at a time. If $`Y\subseteq X`$ consists of those $`x`$ whose $`x+z`$ was already present, at most $`|X-S|-|Y-S|\le\lambda(|X|-|Y|)`$ new elements enter the left side, while $`|X|-|Y|`$ enter $`X+Z`$. Use $`Z=-S`$ to get $`|X-S-S|\le K^2|X|`$. Finally $`|S-S-S||X|\le |S-X||X-S-S|`$ by choosing one representation $`u=s-t`$ with $`t\in S+S`$ per $`u`$ and injecting $`(u,x)`$ into $`(s-x,x-t)`$. This proves (6), whose last estimate uses $`|S-S|^3/|S|^2`$.

Write $`D_{ij}`$ for the **set** of positive distances determined across shells $`i,j`$, including $`i=j`$. For any two different unordered index pairs, their common distances now give angle pairs with coordinates in $`S-S`$ up to signs and shifts. Split into the bounded number of choices and use (4) with translations by $`(-S)\times(-S)`$. By (6),

```math
 H=|S|^2\gg n^{2-2\alpha},\qquad
 M\le |S-S-S|^2\ll n^{2+16\alpha}.
```

Thus any two lists have intersection of size

```math
 O\big(1+n^{2/3+34\alpha/3}+n^{18\alpha}\big).
```

Summing over $`O(r^4)`$ choices gives $`o(n)`$, since $`2/3+34\alpha/3+4\alpha=0.82`$.

## 4. From overlaps to the inverse theorem

For $`i\lt j`$, fixing a point on shell $`j`$ gives $`|D_{ij}|\ge m_i/2`$, as at most two points on shell $`i`$ have any one distance from it. For $`i=j`$ the same argument gives $`|D_{ii}|\ge(m_i-1)/2`$. Summing and subtracting the total overlap bound just obtained,

```math
 D\ \ge\ \frac12\sum_{i=1}^r(r+1-i)m_i-\frac r2-o(n)
 \ \ge\ \frac{r+1}{4}(n-1)-o(n).
```

The last inequality pairs two decreasing lists, the weights and the populations. Their average product is at least the product of the averages, as seen by summing the nonnegative products of pairwise differences. The populations sum to at least $`n-1`$.

Hence $`r=O_C(1)`$. This improves $`|S-S|`$ to $`O_C(n)`$, and $`|S|\gg n`$ since there is a shell of linear size. Repeating the entire-list estimate with these bounds gives total pairwise overlap $`O_C(n^{2/3})`$. This proves (1) and finishes the inverse theorem. A possible point at $`o`$ was never needed for these lower bounds.

## 5. The two possible configurations near the threshold

Now take $`P`$ itself in convex position and suppose

```math
 D\le \lfloor 3N/2\rfloor-1,\qquad N=\lceil n/2\rceil .
 \tag{7}
```

Apply the inverse theorem with $`C=1`$. By (1) there are at most two nonempty positive shells for large $`n`$. If the center $`o`$ is a vertex, a strictly supporting line there puts all the other points in an open half-plane. The angles of each shell then fit in an open semicircle. From its first point in that order all the distances within the shell are distinct, so $`|D_{ii}|\ge m_i-1`$. The sum over the shells, less their $`O(n^{2/3})`$ overlap, already contradicts (7). Thus $`o\notin P`$.

**One circle.** Measure angles in turns, as elements of $`\mathbb R/\mathbb Z`$, with angle set $`A`$. Write $`A-A`$ in this group. Then $`D=\lfloor |A-A|/2\rfloor`$ because differences of opposite signs give the same chord, with just zero and a possible half-turn fixed by negation.

If every pair of angles differs by a rational number of turns, a common denominator shows regular containment. Otherwise partition $`A`$ by its images in $`\mathbb R/\mathbb Q`$. This is a vector space over $`\mathbb Q`$. A rational linear functional on the finite-dimensional span distinguishes the finitely many distinct images, since a finite union of proper hyperplanes cannot cover a rational vector space. Order the classes by this functional. Let their sizes be $`s_1,\ldots,s_k`$, where $`k\ge2`$.

The differences within a largest class give at least $`\max s_i`$ elements with functional value zero. Between class 1 and class $`i>1`$, differences in one direction give at least $`\max(s_1,s_i)`$ elements, with distinct positive functional values as $`i`$ varies. Include their negatives. If $`k=2`$ this gives $`|A-A|\ge 3\max(s_1,s_2)\ge 3N`$. For $`k\ge3`$ we have

```math
 |A-A|\ge\max\big(2n-s_1,(2k-1)s_1\big)
          \ge (2-1/k)n\ge 5n/3 .
```

Either bound contradicts (7) for large $`n`$. Consequently the one-circle case forces regular containment.

**Two circles.** Denote the two angle sets by $`A,B`$, with sizes $`a\ge b`$, so $`a+b=n`$. The three sets of positive lengths have sizes at least $`(a-1)/2,(b-1)/2,a/2`$. Their sum is at most $`3n/4+O(n^{2/3})`$ by (7) and the overlap estimate. It follows that

```math
 a,b=n/2+O(n^{2/3}),\qquad
 |A-A|,\ |B-B|,\ |A-B|\le n/2+O(n^{2/3})
 \tag{8}
```

in turns modulo one. Indeed the lower bounds force $`a\le n/2+O(n^{2/3})`$, and each individual excess above its lower bound is then $`O(n^{2/3})`$. Each distance gives at most two differences modulo one.

For a finite nonempty subset $`Y`$ of an abelian group with $`|Y-Y|\lt 3|Y|/2`$, the set $`Y-Y`$ is a subgroup. For $`h=u-v`$ with $`u,v\in Y`$, the sets $`Y-u,Y-v`$ have intersection of size greater than $`|Y|/2`$. Thus more than half the points of $`Y`$ are starts of a step $`h`$ in $`Y`$. Two steps have a common start, so their difference belongs to $`Y-Y`$, proving the assertion.

Apply this with $`Y=A`$, obtaining a finite subgroup $`H=A-A`$ of order $`m=n/2+O(n^{2/3})`$. Such a subgroup consists of all multiples of $`1/m`$ modulo one. The angles in $`A`$ lie in a single coset. So do those in $`B`$, for if $`B`$ met two cosets then $`|A-B|\ge 2a`$, contradicting (8). Both sets occupy more than half their respective cosets, so $`B-B=H`$ and $`A-B`$ is a full coset of $`H`$, by intersection of any two subsets of a coset larger than half its size. If that last coset were disjoint from its negative, all its $`m`$ differences would give distinct cross distances. This contradicts the upper bound $`n/4+O(n^{2/3})`$ for the cross list obtained above.

The offsets between the two cosets are therefore zero or one half-step modulo $`1/m`$. The outer shell misses $`o(m)`$ vertices of its regular $`m`$-gon, so it surrounds $`o`$ in the interior of its hull. Indeed a closed semicircle contains at most $`\lfloor m/2\rfloor+1`$ vertices. Zero offset would put an inner point on the ray of an outer point, strictly inside the hull. The offset is a half-step.

Rescale the outer radius to one and denote the inner radius by $`\rho`$. Some inner vertex has both flanking outer vertices present, since only $`o(m)`$ positions are missing in each coset. If $`\theta=\pi/m`$, their chord meets the inner vertex's ray at radius $`\cos\theta`$. Extremality gives

```math
 \cos\theta\lt \rho\lt 1 .
 \tag{9}
```

## 6. The interwoven rings

For $`m\ge4`$ and (9), full difference cosets give the following three lists, even if some vertices were deleted.

```math
 \begin{aligned}
 O_i&=2\sin(i\theta),\qquad I_i=\rho O_i,
      &&1\le i\le\lfloor m/2\rfloor,
 \\ C_j&=\sqrt{1+\rho^2-2\rho\cos((2j+1)\theta)},
      &&0\le j\le\lfloor(m-1)/2\rfloor .
 \end{aligned}
```

Here $`O,I,C`$ are outer, inner and cross lengths. Each list is strictly increasing. Write $`O_0=0`$. We have $`O_{i-1}\lt I_i\lt O_i`$, since $`\sin((i-1)\theta)\le\cos\theta\sin(i\theta)`$.

Put $`c=\cos\theta`$, $`s=\sin\theta`$, and use $`C_j(t)`$ for the cross length at ratio $`t`$. The function $`C_j(t)`$ is strictly increasing for $`t\ge c`$ because $`\cos((2j+1)\theta)\le c`$. Also $`C_j(t)/t=C_j(1/t)`$ decreases for $`c\le t\le1`$. Direct expansion gives

```math
 \begin{aligned}
 C_j(c)^2-O_j^2&=s\big(2\sin((2j+1)\theta)-s\big),
 \\ C_j(c)^2-c^2O_{j+1}^2&=s\big(s-2c\sin((2j+2)\theta)\big)
 \end{aligned}
 \tag{10}
```

where the second comparison is used when $`j+1\le\lfloor m/2\rfloor`$. Before the last index of the cross list, both sines on the right are at least $`s`$ and $`2c>1`$. Hence $`O_j\lt C_j\lt I_{j+1}`$ at every such index.

* If $`m=2k`$, the last index is $`j=k-1`$. The first comparison still gives $`C_j>O_j`$, while $`C_j\lt C_j(1)\lt O_k`$. The only possible coincidence is with $`I_k`$. It occurs for a unique $`\rho\in(c,1)`$, since $`C_j(c)>cO_k`$ by the second identity in (10), $`C_j(1)\lt O_k`$, and $`C_j(t)/t`$ strictly decreases.
* If $`m=2k+1`$, the last cross length is $`C_k=1+\rho>I_k`$. It can coincide only with $`O_k`$. This occurs for a unique $`\rho\in(c,1)`$, since $`C_k(c)\lt O_k`$ by (10) and $`C_k(1)>O_k`$.

There are $`2\lfloor m/2\rfloor+\lceil m/2\rceil=\lfloor 3m/2\rfloor`$ entries with at most one coincidence. As $`m\ge N`$, the two-shell case gives $`D\ge\lfloor 3N/2\rfloor-1`$.

## 7. Sharpness and conclusion

For the upper example use Fishburn's two interwoven regular $`N`$-gons, with the half-step offset and the ratio from Section 6 giving exactly one coincidence. Every outer point is exposed by its outward radial direction. So is each inner point, since all outer points have projection at most $`\cos(\pi/N)\lt\rho`$ in that direction. Thus the configuration is in convex position. For odd $`n`$ remove one vertex. The difference cosets remain full since each population is larger than $`N/2`$. There are still at least three points on one circle and a point off it, precluding regular containment. Hence $`D=\lfloor 3N/2\rfloor-1`$ in both parities.

By Section 5 a configuration satisfying (7) that fails regular containment has two shells, and Section 6 proves the matching lower bound. In fact equality outside regular containment forces $`m=N`$, since $`\lfloor 3m/2\rfloor`$ is strictly increasing. Consequently these examples, up to similarity and the choice of a deleted vertex, exhaust the extremizers for all sufficiently large $`n`$. Subtracting one from the first number of distances allowing a counterexample, then subtracting $`\lfloor n/2\rfloor`$, proves the formula for $`f(n)`$.
