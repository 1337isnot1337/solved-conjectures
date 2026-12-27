# Planar unit distances with few primes in each denominator

OpenAI Codex and Cinna Davis, 26 December 2026

## Abstract

Among $`n`$ points in the plane, count the unit segments whose displacement has rational coordinates and whose least common denominator has at most $`r`$ distinct prime factors. For fixed $`r`$ the maximum is of order $`n(\log n)^r`$. The primes can change from segment to segment, with no bound on their exponents. For coordinates in a fixed number field $`F\subset\mathbb R`$ of degree $`d`$ with $`k`$ pairs of nonreal embeddings, the exponent of $`\log n`$ becomes $`dr+k`$. Counting conjugate pairs of prime ideals of $`F(i)`$ instead gives exponent $`r+k`$. In particular the maximum on $`\mathcal O_F^2`$ has order $`n(\log n)^k`$. We prove a uniform upper bound by cutting nested congruence classes and comparing the finite and infinite factors of one field norm. A common bound on the number of halvings across the cuts also gives a near-linear estimate at polynomial coordinate height.

## 1. Which segments count?

Identify the plane with $`\mathbb C`$. A unit edge is an unordered pair of distinct points at Euclidean distance one. Its direction is either choice of the difference $`z`$ of its endpoints. All the conditions below are unchanged by $`z\mapsto-z`$. Write $`\omega(q)`$ for the number of **distinct rational primes** dividing a positive integer $`q`$, with $`\omega(1)=0`$. Logarithms are natural unless marked otherwise.

Fix a number field $`F`$ with a specified embedding in $`\mathbb R`$. Write

```math
 d=[F:\mathbb Q],\qquad k=r_2(F),\qquad
 L=F(i),\qquad D=[L:\mathbb Q]=2d .
```

Here $`k`$ counts pairs of conjugate nonreal embeddings of $`F`$. Complex conjugation in the given plane induces the nonidentity automorphism $`c`$ of $`L/F`$. For $`z=u+iv\in L`$ with $`u,v\in F`$, let
```math
 q_F(z)=\min\{q\in\mathbb Z_{>0}:qu,qv\in\mathcal O_F\}.
```
Thus $`q_F`$ clears the two Cartesian coordinates. Write $`v_P`$ for the integer-normalized valuation at a nonzero prime ideal $`P`$ of $`\mathcal O_L`$. For a unit direction in $`L`$ we have $`z\,c(z)=1`$ and
```math
 v_{cP}(z)=-v_P(z).
```
Let $`\rho(z)`$ count the two-element orbits $`\{P,cP\}`$ with nonzero valuations. Each such orbit contains exactly one pole. A prime fixed by $`c`$ contributes nothing.

**Theorem 1.** For fixed $`F`$ and a fixed nonnegative integer $`r`$, the following orders hold as $`n\to\infty`$. In the first two rows maximize the number of qualifying unit edges over all $`n`$ distinct points of the real plane. The last row counts every unit edge of the indicated point sets.

| Restriction | Maximum up to positive constant factors |
| --- | --- |
| $`z\in L`$ and $`\omega(q_F(z))\le r`$ | $`\Theta_{F,r}(n(\log n)^{dr+k})`$ |
| $`z\in L`$ and $`\rho(z)\le r`$ | $`\Theta_{F,r}(n(\log n)^{r+k})`$ |
| All points in $`\mathcal O_F^2`$ | $`\Theta_F(n(\log n)^k)`$ |

In either of the first two rows the order persists if one counts edges with equality in the restriction. The lower examples lie in $`F^2`$ and **every** unit edge in them satisfies the corresponding inequality. In particular the same orders hold for the total unit count under that requirement. We impose no condition on pairs at other distances.

For $`F=\mathbb Q`$ the first two rows coincide. Write $`U_r(n)`$ for this maximum. We obtain
```math
 U_r(n)=\Theta_r\bigl(n(\log n)^r\bigr).
```
The proof also gives, for each fixed $`0<\eta<1`$, uniformly for integers $`1\le r\le(\log n)^{1-\eta}`$,
```math
 \log\bigl(U_r(n)/n\bigr)=(1+o(1))\,r\log\bigl((\log n)/r\bigr).
 \tag{1}
```
This last equivalence is on the logarithmic scale. All lower estimates hold for every sufficiently large $`n`$. At $`n=0,1`$ every count is zero.

### Relation to the planar problem

Erdős asked for estimates of the maximum multiplicity of one distance [1]. Scaling reduces the unrestricted planar question to unit edges. Such scaling can change the arithmetic restrictions here. The construction of OpenAI [2] gives a fixed power gain over linear growth along a sequence of sizes, disproving the historical near-linear prediction for arbitrary real points. It uses fields of growing degree. The unrestricted growth problem remains open.

In the discussion of Erdős problem 90, Will Sawin described the fixed-field case as open and Thomas Bloom suggested the bound $`n^{1+C\log(2d)/\log\log n}`$ for coordinates in a common field of degree $`d`$ [3]. Bloom also observed that the subgroup theorem [4] gives a near-linear bound on rings of integers. We introduce the per-edge prime restriction here. Theorem 1 gives the exact logarithmic power on each fixed ring of integers. Section 7 gives a weaker rate than Bloom's proposal under a polynomial height hypothesis. The question for unrestricted denominators over a fixed field remains open.

Schwartz [4] proved that for each $`\varepsilon>0`$ and all sufficiently large $`n`$, directions in one multiplicative subgroup of rank less than $`c_\varepsilon\log n`$ account for at most $`n^{1+\varepsilon}`$ unit edges. See also Schwartz and Solymosi [4]. A common finite list of allowed primes in a fixed field leads to a finite-rank group by the valuation map and Dirichlet's unit theorem. A separate limit on the number of primes in each direction allows quite different sets of edges.

For instance, take the origin and the directions $`\pi_j/\overline{\pi_j}`$, where the Gaussian primes $`\pi_j`$ lie above distinct primes $`p_j\equiv1\bmod 4`$. Valuations give one independent direction for each $`j`$. Every spoke has denominator $`p_j`$. Two tips at distance one would give an equilateral triangle of side one with rational vertices, impossible since its area would be both rational and $`\sqrt3/4`$. Thus even requiring every unit edge to have just one denominator prime leaves the rank unbounded. In the other direction a single generator can involve arbitrarily many primes. The rational-angle condition in [5] and the sparse rational sum-product estimate in [6] concern different restrictions or different counts.

## 2. A uniform bound for prime ideals

We allow a common shift of the valuations. Fix a finitely supported integer family $`h=(h_P)`$ with $`h_{cP}=-h_P`$. It need not come from an element of $`L`$. A pair $`\{P,cP\}`$ is **active** on $`z`$ if $`v_P(z)\ne h_P`$. Its **deficient prime** is the unique member with $`v_P(z)<h_P`$. For $`h=0`$ the number of active pairs is $`\rho(z)`$. Write $`E_s(h)`$ for the number of edges with direction in $`L`$ and exactly $`s`$ active pairs in a given set of $`n`$ points. One may also restrict throughout to any marked subset of these edges.

**Theorem 2.** Put $`H=\lfloor\log_2 n\rfloor`$ for $`n\ge2`$. Both $`s^s/s!`$ and its reciprocal mean $`1`$ at $`s=0`$. Then
```math
 E_s(h)\le
 100^D n\,5^{s+k}2^k
 \binom{H+s+k}{s+k}\frac{s^s}{s!}.
 \tag{2}
```
For totally real $`F`$ one can replace $`100^D`$ by $`3^D`$. More generally the bound with $`k=0`$ and $`3^D`$ holds directly for any CM field $`L`$ of degree $`D`$ with its complex conjugation $`c`$. In this version every embedding $`\sigma`$ satisfies $`\sigma c=\overline\sigma`$.

Summing (2) gives
```math
 \sum_{s=0}^r E_s(h)\le
 2\cdot100^D n\,10^k(5e)^r
 \binom{H+r+k}{r+k}.
 \tag{3}
```
Indeed $`s^s/s!\le e^s`$, the binomial coefficient increases with $`s`$, and the geometric sum costs at most twice its last term. The same improvement of the constant applies in the CM case.

We prove (2) in Sections 3–5. Each edge will be described from one endpoint by a list of cuts in $`s+k`$ trees. There can be arbitrarily many valuation levels. We encode a separating cut by the number of earlier cuts that kept both endpoints together. The sum of these numbers over all trees is at most $`H`$. For edges having the same description at a point, a norm estimate limits the number of directions.

## 3. Trees for the finite and infinite places

Fix the exact value $`s`$ first. In each connected component choose a vertex $`x_0`$ and replace every vertex $`x`$ by $`x-x_0`$. Every point of the translated component belongs to $`L`$ by summing differences along a path. Count the components separately even if the translated sets overlap. We use $`H`$ for the original $`n`$ in every component and omit isolated vertices.

### 3.1. One deficient prime in each color

For $`s>0`$, color the finite union of active pairs independently and uniformly with $`s`$ colors, giving both members of each pair the same color. Retain an edge if its $`s`$ active pairs have different colors. The probability is $`s!/s^s`$ for each edge. For $`s=0`$ use no colors and keep all edges at this step.

Fix an order of colors and an order of all primes in each color. For each color we will need a rooted tree on a subset $`X`$ of the component. Starting with one cell $`X`$, process the primes in order. For each $`P`$, refine every current cell successively by
```math
 x\sim_j y\quad\Longleftrightarrow\quad v_P(x-y)\ge j,
 \qquad v_P(0)=+\infty .
```
Start at the minimum of $`h_P`$ and all valuations on distinct pairs of $`X`$ and increase the integer $`j`$ through $`h_P`$. For a singleton use one leaf. The ultrametric inequality makes each relation an equivalence relation, including at negative levels. Omit steps that do not split a cell. Label a branching vertex by $`(P,j)`$ if the cell agrees through level $`j`$ and splits at $`j+1`$. Points in different children have difference of valuation exactly $`j<h_P`$. Finish processing each prime before starting the next. A final leaf may contain several points.

For a retained edge in $`X`$, only one prime of this color is deficient. All earlier primes have kept its endpoints together through their final thresholds. Consequently the lowest common ancestor of its leaves is labeled by the deficient prime and its exact valuation. The leaves are distinct.

### 3.2. One square tree per pair of nonreal embeddings of the base field

Pair the $`D`$ embeddings of $`L`$ as $`\{\sigma,\sigma c\}`$ over the embeddings of $`F`$. Over a real embedding of $`F`$, the two embeddings are complex conjugate and both send every unit direction to the unit circle. The inclusion and $`c`$ are one such pair, called the distinguished pair.

For each pair of conjugate nonreal embeddings of $`F`$, choose an extension $`\sigma`$ of one and use $`\overline\sigma`$ over the other. The two pairs $`\{\sigma,\sigma c\}`$ and $`\{\overline\sigma,\overline\sigma c\}`$ contribute identical absolute products to any field norm. We use one tree for them and give its gap double weight below. There are $`k`$ such trees. In the CM version there are none.

On the image of the entire component under each chosen $`\sigma`$, take a dyadic grid of half-open squares with top side $`M`$ greater than $`100`$ times the image diameter. Use a single translation uniform in $`[0,M)^2`$ for the whole nested grid. Take independent translations for different trees, independent of the coloring. Subdivide until the side is less than the smallest distinct image distance divided by $`\sqrt2`$. The terminal occupied squares are then singletons.

Require all points to lie in one top square. For a given edge with image length $`\lambda=|\sigma(z)|>0`$, also require its endpoints to lie in one square at the unique side in $`[8\lambda,16\lambda)`$. This level exists between the top and terminal scales. A top grid line crosses the coordinate range with probability at most $`2/100`$ over the two axes. The shift is uniform modulo the specified side, so the second requirement fails with probability at most $`2/8`$. Their union has probability below $`1/2`$. If the top requirement fails, discard the component's edges for this draw. The probability that a given edge survives all conditions is at least
```math
 2^{-k}\frac{s!}{s^s}.
 \tag{4}
```
We need no independence between levels or between edges.

Use the occupied squares ordered by inclusion as a tree. Restrict the same grids to every subsequent subset. For a retained edge the lowest common ancestor square still has its original side $`R`$ when other points are removed. With $`\lambda`$ as above,
```math
 R/16\le\lambda\le\sqrt2\,R .
 \tag{5}
```
Indeed the ancestor lies inside or equals the square at the specified level, and contains both points. Keep the actual side labels if paths with only one child are contracted.

## 4. Balanced cuts and their description

Give a leaf weight equal to its number of points and every internal vertex weight zero. In any connected piece with at least two positive leaves, choose a vertex whose removal leaves each remaining component with at most half the weight of the piece. To find one, move toward a component of more than half the weight whenever one exists. The reverse side after such a move has less than half, so the walk never retraces a step and must stop. Fix deterministic choices throughout. Discard pieces of weight zero. A cut at a weighted leaf removes all its points.

For two distinct leaves, follow the piece containing both until the first cut that separates them, counting removal of either leaf as separation. This cut exists by halving. Each connected piece contains the whole original tree path between any two of its vertices. Hence the separating vertex $`v`$ is on the original path between the leaves. It is their lowest common ancestor, or it is strictly below that ancestor on the path to one leaf. In the latter case one endpoint $`u`$ lies outside the subtree rooted at $`v`$ and the other lies inside, possibly at $`v`$ itself. Ancestors and subtrees always refer to the rooted tree before any balanced cuts.

### 4.1. Gaps

In a finite-prime tree there are three cases.

1. **Fixed.** The cut is the lowest common ancestor. Its label $`(P,j)`$ specifies the deficient prime and valuation. The gap is zero.
2. **Earlier prime.** There is an outside endpoint $`u`$. The lowest common ancestor of its leaf and $`v`$ has label $`(P,j)`$. The cut $`v`$ is a leaf or is labeled by a later prime. Put $`\ell=h_P`$.
3. **Same prime.** Again the outside endpoint $`u`$ and $`v`$ give the ancestor label $`(P,j)`$, but $`v`$ itself has label $`(P,\ell)`$. The nested splits imply $`\ell>j`$.

In cases 2 and 3 assign to $`u`$ the positive gap
```math
 g=(\ell-j)\log N(P),\qquad N(P)=|\mathcal O_L/P|.
```
In case 2 the whole deficit is used. In case 3 only the difference between the two levels is used. In both cases every two points inside the subtree of $`v`$ agree to valuation at least $`\ell`$ at $`P`$, by completion of the earlier prime or by the label of $`v`$. Fixing $`u`$, the cut and the case determines $`P,j,\ell`$ and $`g`$ without specifying the inside point.

In a square tree write $`S`$ for the side of the cut square. If the cut is the lowest common ancestor, use the fixed case with zero gap and $`R=S`$. Otherwise the outside endpoint and the cut determine the side $`R`$ of their common ancestor. Assign to that endpoint the gap
```math
 g=2\log(R/S).
```
The factor two accounts for the conjugate pair of base embeddings using the same tree.

### 4.2. One bound on the total number of halvings

For each retained edge start with the whole component $`X_1`$. In a fixed sequence of the $`s`$ colors followed by the $`k`$ square grids, build tree $`i`$ on the current set $`X_i`$. Let $`d_i`$ count the cuts at which both endpoints stayed together before the separating cut. Take as $`X_{i+1}`$ **all points of the piece immediately before the separating cut**. In particular, retain the points of a leaf about to be removed. Each of the preceding $`d_i`$ cuts at least halved the weight, so $`|X_{i+1}|\le 2^{-d_i}|X_i|`$. Both endpoints are still available, and for $`m=s+k`$,
```math
 2\le |X_{m+1}|
 \le n\,2^{-\sum_{i=1}^m d_i}.
```
Thus $`\sum_i d_i\le H`$ suffices. There are at most $`\binom{H+m}{m}`$ nonnegative lists by adding a slack variable. For $`m=0`$ use one empty list.

Given either endpoint and the list, reconstruct the cuts successively. Follow that endpoint through $`d_i`$ cuts. None removes it. The resulting piece determines both the next cut vertex and the set $`X_{i+1}`$. This works when $`d_i=0`$ as well. In particular two edges at the same endpoint with the same list use identical cut vertices in identical trees, even though the trees were constructed on successive subsets.

Charge each retained edge to an endpoint $`x`$ with the larger sum of assigned gaps, resolving ties once. Write $`y`$ for the other endpoint. Record the list and, in each finite tree, the fixed case or one of the two other cases with a choice of outside endpoint $`x`$ or $`y`$. A square tree uses just the fixed case and the two choices of outside endpoint. There are at most
```math
 5^{s+k}\binom{H+s+k}{s+k}
 \tag{6}
```
records at $`x`$. The labels and gap values themselves are not part of the record.

## 5. How many directions can share a record?

Take two distinct edges charged to $`x`$ in the same record. Put
```math
 z=y-x,\qquad z'=y'-x,\qquad t=z/z'.
```
We have $`t\ne1`$ and $`c(t)=1/t`$. Write $`A_f,A_\infty`$ for the sums assigned to $`x`$ in the finite and square trees. They agree for the two edges by the reconstruction and the outside-endpoint rule. Write $`B_f,B_\infty`$ and $`B'_f,B'_\infty`$ for the two opposite sums. Charging gives
```math
 B_f+B_\infty\le A_f+A_\infty,\qquad
 B'_f+B'_\infty\le A_f+A_\infty .
 \tag{7}
```
Only the **total** gaps are compared in (7).

### 5.1. Finite factors

The log absolute field norm of $`t-1`$ is $`\sum_P v_P(t-1)\log N(P)`$. In a color assigned to $`x`$ the two directions have valuation $`j`$ at the same deficient prime $`P`$, and the two opposite endpoints lie inside the cut subtree. Hence
```math
 v_P(t)=0,\qquad
 v_P(t-1)=v_P(y-y')-j\ge\ell-j.
```
Conjugation gives $`v_{cP}(t-1)=v_P((1-t)/t)=v_P(t-1)`$. The two primes have equal norm. These distinct pairs across colors therefore contribute at least $`2A_f`$ to the positive part of the log norm.

For a negative valuation of $`t`$, subtracting one preserves the valuation. At every other prime $`t-1`$ is integral locally. The cost of a pair $`\{P,cP\}`$ in the negative part, taken positively, is exactly
```math
 |v_P(z)-v_P(z')|\log N(P)
```
with **one** representative $`P`$. The two valuations of $`t`$ are opposites. Fixed colors and colors assigned to $`x`$ have identical valuation lists for the two directions, since the single deficiency determines the excess and all other entries equal $`h`$. Uncolored primes also have matching valuations.

In an earlier-prime color assigned to the other endpoint, choose one representative per pair and subtract $`h`$ from the corresponding valuations. For either edge there is just one nonzero entry, of weighted absolute value its full gap. The triangle inequality bounds the cost for the whole color by the sum of the gaps, even if the two deficiencies are at opposite members of the same pair. In a same-prime color assigned to the other endpoint, the common cut fixes $`(P,\ell)`$. The cost is $`|j-j'|\log N(P)`$, the absolute difference of the two gaps. This too is at most their sum. Thus
```math
 \exp(2A_f-B_f-B'_f)\le |N_{L/\mathbb Q}(t-1)|.
 \tag{8}
```

### 5.2. Infinite factors

In the CM case there are no square trees. By (7) and (8) the norm has absolute value at least one. Since $`|\sigma(z')|=1`$ for every embedding, $`|\sigma(z)-\sigma(z')|\ge1`$ for at least one embedding. Keep one representative of each conjugate pair and use the maximum of the complex moduli on $`\mathbb C^{D/2}`$. The direction vectors have norm one and mutual distance at least one. The open balls of radius $`1/2`$ around them are disjoint inside the ball of radius $`3/2`$. Comparing real $`D`$-dimensional volumes bounds their number by $`3^D`$. This also covers $`s=0`$, when the valuation lists agree everywhere.

For general $`F`$ the distinguished pair contributes $`|z-z'|^2`$ to the absolute norm. Each other pair over a real embedding contributes at most $`4`$. For one nonreal embedding and the extension chosen in Section 3.2, the exact factor is
```math
 |\sigma(t-1)|\,|\sigma c(t-1)|
 =\frac{|\sigma(z-z')|^2}{|\sigma(z)|\,|\sigma(z')|}.
 \tag{9}
```
Its conjugate base embedding gives the same factor a second time.

Let $`S`$ be the common cut side. In the fixed case or when $`x`$ is outside, $`y,y'`$ are in the cut square in these coordinates and the two ancestor sides coincide. Set $`a=\log(R/S)`$, zero in the fixed case. By (5) the right side of (9) is at most $`2S^2/(R/16)^2=512e^{-2a}`$. If the other endpoints are outside, put $`a=\log(R/S)`$ and $`a'=\log(R'/S)`$. Then $`|\sigma(z-z')|\le\sqrt2(R+R')`$ and (9) is at most
```math
 512(R/R'+2+R'/R)\le2048e^{a+a'}.
```
Squaring for the conjugate base embedding turns $`2a,2a'`$ into exactly the gap weights used in Section 4.1. Multiplication over the $`D/2`$ pairs yields
```math
 |N_{L/\mathbb Q}(t-1)|
 \le |z-z'|^2\,2048^{D/2}
 \exp(B_\infty+B'_\infty-2A_\infty).
```
Combining with (7) and (8) gives $`|z-z'|\ge2048^{-D/4}`$. On the distinguished unit circle consecutive arcs have length at least the corresponding chord. There are at most $`2\pi\,2048^{D/4}\le100^D`$ such directions, including the singleton case.

Each direction $`y-x`$ specifies a unique other endpoint. Multiply the bound per record by (6) and sum over $`x`$ and the disjoint components. Each surviving edge has one charge. Taking expectation and using (4) proves (2).

## 6. Sharp orders and lower examples

### 6.1. From poles to Cartesian denominators

Use $`h=0`$ throughout this section. The integers clearing both coordinates of $`z`$ form the ideal $`q_F(z)\mathbb Z`$. Put $`R_0=\mathcal O_F[i]`$. Then
```math
 2\mathcal O_L\subseteq R_0\subseteq\mathcal O_L ,
```
since for $`w=u+iv\in\mathcal O_L`$ we have $`2u=w+cw`$ and $`2v=(w-cw)/i`$ in $`\mathcal O_L\cap F=\mathcal O_F`$. In particular $`q_F(z)z\in\mathcal O_L`$. Every pole of $`z`$ lies over a rational prime dividing $`q_F(z)`$. There are at most $`2d`$ primes above a given rational prime and at most $`d`$ two-element orbits, so
```math
 \rho(z)\le d\,\omega(q_F(z)).
 \tag{10}
```
We need only this implication. Integrality in $`\mathcal O_L`$ alone need not clear both coordinates in $`\mathcal O_F`$.

For $`F=\mathbb Q`$ the order is all of $`\mathbb Z[i]`$. Inert primes and the ramified prime above $`2`$ are fixed by $`c`$. At a split prime $`p`$ the two valuations are opposite and $`v_P(p)=1`$ on each side. The exponent in $`q_{\mathbb Q}(z)`$ is exactly $`|v_P(z)|`$ at such a prime. Thus $`\rho(z)=\omega(q_{\mathbb Q}(z))`$ and the denominator is odd.

By (3) a fixed bound $`r`$ on $`\rho`$ gives the upper exponent $`r+k`$. Equation (10) gives $`dr+k`$ for the Cartesian version. Every unit difference from $`\mathcal O_F^2`$ belongs to $`\mathcal O_L`$ and its inverse is its conjugate there, so $`\rho=0`$. This proves all upper estimates of Theorem 1.

### 6.2. A rational square patch

Take $`r\ge1`$ and the first $`r`$ primes $`p_j\equiv1\bmod4`$. Write $`p_j=\pi_j\overline{\pi_j}`$ in $`\mathbb Z[i]`$. Put
```math
 m=\lfloor\sqrt n\rfloor,\qquad P_*=\prod_{j=1}^r p_j,\qquad
 a=\left\lfloor\frac{\log(m/2)}{\log P_*}\right\rfloor,\qquad Q=P_*^a .
```
Use $`n`$ large enough that $`a\ge1`$. Divide the integer square $`\{0,\ldots,m-1\}^2`$ by $`Q`$ and pad to $`n`$ distinct points in $`Q^{-1}\mathbb Z[i]`$. Every difference has denominator dividing $`Q`$. The directions
```math
 z=\prod_{j=1}^r(\pi_j/\overline{\pi_j})^{e_j},
 \qquad 1\le e_j\le a,
```
have precisely $`r`$ denominator primes and are distinct even modulo sign by their valuations. For $`Qz=u+iv`$ we have $`u,v\in\mathbb Z`$ and $`|u|,|v|\le Q\le m/2`$. There are $`(m-|u|)(m-|v|)\ge m^2/4`$ starting points in the square for this shift. A nonzero shift has only one start on each unordered edge it produces, and no opposite shift is on our list. This yields at least $`m^2a^r/4`$ edges. For fixed $`r`$, $`a\sim\log n/(2\log P_*)`$. For $`r=0`$ use $`n`$ consecutive integers, giving $`n-1`$ edges. The lattice method goes back to Erdős [1,4].

For the range in (1), the prime number theorem in the fixed progression gives $`p_r=O(r\log(2r))`$ [7]. Hence $`\log P_*=O(r\log(2r))`$ and $`a\gg\log n/(r\log(2r))`$ uniformly, since the latter quotient tends uniformly to infinity. Taking logs of the lower bound gives
```math
 \log(U_r(n)/n)\ge r\log((\log n)/r)-O\bigl(r(1+\log\log(3r))\bigr).
```
The upper bound (3) and $`\binom{H+r}{r}\le(e(H+r)/r)^r`$ give the same main term with upper error $`O(r)`$. Since $`\log((\log n)/r)\ge\eta\log\log n`$, both errors are negligible relative to the main term. This proves (1).

### 6.3. An integral box and norm-one units

The units of $`\mathcal O_L`$ mapping to $`1`$ under $`N_{L/F}`$ have free rank $`k`$. Indeed the unit ranks of $`L`$ and $`F`$ are $`d-1`$ and $`d-k-1`$ by Dirichlet's unit theorem [8]. The image contains the squares of all $`F`$-units, hence has full rank in that group. Choose multiplicatively independent kernel units $`\varepsilon_1,\ldots,\varepsilon_k`$.

Here is the box argument used twice below. In a fixed $`\mathbb Z`$-basis of $`\mathcal O_L`$ or $`R_0`$, take coefficients in $`\{0,\ldots,M-1\}`$ with $`M=\lfloor n^{1/D}\rfloor`$ and divide the resulting points by a common nonzero $`Q\in L`$. The basis has $`D`$ elements. Its coefficient vectors give distinct points in the chosen plane, and $`M^D\asymp_F n`$. Pad to $`n`$ in the same divided additive group. Suppose for $`a=\lfloor\delta\log n\rfloor`$ each desired direction has an integral shift $`Qz`$ in the chosen group before division, with all coefficients bounded by $`C^a`$, $`C>1`$ fixed. Taking $`0<\delta<1/(D\log C)`$ makes $`C^a\le M/2`$ eventually. Each shift then has at least $`(M/2)^D`$ starts in the box, by multiplying the allowed counts in each coordinate. As in Section 6.2 it suffices to distinguish directions up to sign.

### 6.4. Exactly $`s`$ active ideal pairs

Fix $`s\ge0`$. Choose $`s`$ distinct two-element orbits, with representatives $`P_j`$. For example choose one prime above each of $`s`$ distinct rational primes congruent to $`1`$ modulo $`4`$. Its restriction to $`\mathbb Q(i)`$ is exchanged with the other prime, so $`cP_j\ne P_j`$. By finiteness of the ideal class group [8] choose $`\alpha_j`$ with $`(\alpha_j)=P_j^{b_j}`$, $`b_j\ge1`$. Take
```math
 Q=\prod_{j=1}^s\alpha_j^a,\qquad
 z=\prod_{j=1}^s(c\alpha_j/\alpha_j)^{e_j}
       \prod_{\nu=1}^k\varepsilon_\nu^{f_\nu},
 \qquad 1\le e_j,f_\nu\le a .
 \tag{11}
```
An empty list of exponents contributes one choice. All these elements have relative norm one. Their valuations at $`P_j`$ are $`-b_je_j`$, with no other poles. They are distinct up to sign, since valuations recover every $`e_j`$ and then squaring any equality up to sign recovers every $`f_\nu`$ by independence.

Use the box in $`\mathcal O_L`$. In $`Qz`$ each prime contributes $`\alpha_j^{a-e_j}(c\alpha_j)^{e_j}`$. Together with the unit powers this uses at most $`(s+k)a`$ factors from a fixed finite set of algebraic integers. Their multiplication matrices in the integral basis have bounded absolute row sums. Applying the matrices to the coordinates of $`1`$ bounds the coefficients of $`Qz`$ by $`C^a`$. Every unit difference in the padded set has poles only at the selected $`P_j`$. The $`a^{s+k}`$ directions in (11) give $`\gg_{F,s} n(\log n)^{s+k}`$ edges with exactly $`s`$ active pairs.

### 6.5. Exactly $`r`$ rational primes and the integral plane

Choose $`r`$ distinct odd rational primes splitting completely in the normal closure of $`L`$ [8]. Each splits completely in $`L`$ and has $`d`$ two-element orbits. Indeed a fixed prime would induce the identity action of $`c`$ on its prime residue field, although it sends $`i`$ to $`-i`$ and these reductions differ in odd characteristic.

Use all $`s=dr`$ orbits in (11). Replace the $`\alpha_j`$ and $`\varepsilon_\nu`$ by positive powers congruent to $`1`$ modulo $`2\mathcal O_L`$. Their images in this finite quotient are invertible since the selected ideals are prime to $`2`$. Independence persists. Use $`b_j`$ for the exponents after replacement. Keep the directions in (11) but change the divisor to the odd rational integer
```math
 Q=\prod_{p\ {\rm selected}}p^{Ka},
 \qquad K\ge\max\bigl(\{1\}\cup\{b_j\}_j\bigr)
```
with $`K`$ a fixed integer. Complete splitting implies $`Qz\in\mathcal O_L`$ at every prime. To reduce this element modulo $`2\mathcal O_L`$, multiply by $`\prod_j\alpha_j^{e_j}`$, which is $`1`$ in the quotient. The resulting product of $`Q`$, conjugate powers and unit powers is also $`1`$ there. Thus $`Qz\in 1+2\mathcal O_L\subset R_0`$.

For every embedding $`\sigma`$, $`|\sigma(Qz)|\le C_0^a`$ by the fixed factors in the formula for $`Q`$ and $`z`$. The matrix of all embeddings on the chosen basis of $`R_0`$ is invertible since the basis is a $`\mathbb Q`$-basis of the separable field $`L`$. Its fixed inverse bounds every coefficient by $`C^a`$ for a suitable $`C>1`$ and $`a\ge1`$. Apply the box argument in $`R_0`$. Every difference in the padded set has $`q_F`$ dividing $`Q`$. Each chosen direction has a pole above every selected prime, so its $`q_F`$ has exactly those $`r`$ prime divisors. This gives $`\gg_{F,r}n(\log n)^{dr+k}`$ edges.

For $`r=0`$ we have $`Q=1`$, and the box and padding lie in $`R_0=\mathcal O_F+i\mathcal O_F`$. This gives the lower bound literally in $`\mathcal O_F^2`$, including when $`k=0`$ and the sole chosen direction is $`1`$. Theorem 1 follows.

## 7. Varying support and height

The bounds below concern sequences of sets as $`n\to\infty`$. All support and height bounds are uniform over the relevant edges or coordinates at that size. Put $`b=r+k`$. For $`b\ge1`$,
```math
 \log\binom{H+b}{b}\le b\bigl(1+\log(1+H/b)\bigr).
 \tag{12}
```
For $`b=0`$ the logarithm is zero. Since $`u\log(1+1/u)\to0`$ as $`u\downarrow0`$, (3) bounds the count by $`n^{1+o(1)}`$ whenever $`D+r=o(\log n)`$ for the **active ideal pairs**. The bound is uniform in $`h`$, $`F`$, prime sizes and exponents. By (10), a sufficient condition on **rational denominator primes** at $`h=0`$ is
```math
 d\bigl(1+\max_z\omega(q_F(z))\bigr)=o(\log n).
```
Here and below empty edge families need no estimate. Separate little-oh bounds on degree and rational prime count do not imply this product bound.

If $`q`$ has $`w`$ distinct prime factors, the $`j`$-th smallest is at least $`j+1`$. Thus $`q\ge(w+1)!`$ even for $`q=1`$, and $`\log q\ge(w/2)\log(w/2)`$ for $`w\ge2`$. For fixed $`F`$, $`\max_z\log q_F(z)=o(\log n\log\log n)`$ implies $`\max_z\omega(q_F(z))=o(\log n)`$ by this bound. This gives a near-linear estimate without a common denominator for the configuration.

**Polynomial coordinate height.** For fixed $`F`$ and $`C\ge0`$, suppose every Cartesian coordinate $`u\in F`$ of the $`n`$ points has absolute multiplicative Weil height $`\mathcal H(u)\le n^C`$. In our convention
```math
 \mathcal H(u)^d=
 \prod_{\tau:F\hookrightarrow\mathbb C}\max(1,|\tau(u)|)
 \prod_{\mathfrak p} N(\mathfrak p)^{\max(0,-v_{\mathfrak p}(u))}.
```
Here $`\mathfrak p`$ runs over prime ideals of $`\mathcal O_F`$, and the finite factor for zero is one. That product is the norm of $`I_u=\{a\in\mathcal O_F:au\in\mathcal O_F\}`$. The additive group $`\mathcal O_F/I_u`$ has order $`N(I_u)`$, which annihilates the class of $`1`$. Thus $`N(I_u)\le n^{Cd}`$ is a positive integer clearing $`u`$. For an edge, the product of the four endpoint coordinate clearers clears both differences. In particular $`q_F(z)\le n^{4Cd}`$.

Consequently $`\omega(q_F(z))=O_{F,C}(\log n/\log\log n)`$. In (3) we can take $`b=O_{F,C}(\log n/\log\log n)`$ after (10). The right side of (12) increases with $`b>0`$, so evaluating at a bound of this size gives the unit count
```math
 \le n^{\,1+O_{F,C}(\log\log\log n/\log\log n)}.
 \tag{13}
```
For rational points it suffices that each reduced coordinate denominator be at most $`n^C`$. The four denominators already give the required clearer. For fixed $`F`$, (12) gives an exponent $`1+O(1/\log\log n)`$ if $`r+k=O(\log n/(\log\log n\,\log\log\log n))`$ in the ideal-pair convention. Estimate (13) retains an extra iterated logarithm in the general polynomial-height range.

**Distance from prescribed valuation lists.** Fix $`\varepsilon>0`$ and suppose $`D=o(\log n)`$. Let $`B`$ be the right side of (3) with $`r=\lfloor c_0\log n\rfloor`$. By (12), $`\log(B/n)`$ is at most
```math
 \left[c_0\log(5e)+c_0\bigl(1+\log(1+1/(c_0\log 2))\bigr)+o(1)\right]\log n.
```
Choose $`c_0=c_0(\varepsilon)>0`$ small enough that the bracket is eventually below $`\varepsilon/2`$. For any list of at most $`n^{\varepsilon/4}`$ baselines, the edges differing from at least one of them in at most $`r`$ pairs number at most $`n^{1+3\varepsilon/4}`$. In a family of at least $`n^{1+\varepsilon}`$ edges with directions in $`L`$ this is a fraction at most $`n^{-\varepsilon/4}`$. The exceptional edges may depend on the list. For a norm-one center $`z_0\in L`$, taking $`h_P=v_P(z_0)`$ measures $`\rho(z/z_0)`$. Over $`\mathbb Q(i)`$ the factorial bound then forces $`\log q_{\mathbb Q}(z/z_0)\gg_\varepsilon\log n\log\log n`$ outside that neighborhood.

## 8. Two extensions of the upper bound

### 8.1. Primes with proportional valuations

Partition the nonfixed conjugate pairs into disjoint finite groups $`G`$. In each group select one representative $`P`$ of each pair and a positive integer $`a_P`$. Suppose every eligible direction satisfies
```math
 v_P(z)=h_P+a_P t_G(z)
```
on these representatives, with one integer $`t_G(z)`$ per group. Allow coordinates that always equal $`h_P`$ to be omitted. The conjugates carry the opposite values. In (2) and (3) we may count groups with $`t_G(z)\ne0`$ in place of active pairs, with the same constants. This allows a single active group to contain arbitrarily many primes.

Only finitely many groups are active on at least one marked edge of the chosen stratum. Color those groups as units. Process two coordinates per group, one for its representatives and one for their conjugates. In the first coordinate refine simultaneously by
```math
 v_P(x-y)\ge h_P+a_P j\qquad(P\text{ a representative in }G)
```
as $`j`$ increases from a sufficiently small integer to zero. In the other coordinate replace each $`P`$ by $`cP`$ with the same $`a_P`$. The intersections are equivalence relations. On a retained edge the deficient coordinate splits at $`j+1`$ for $`j=-|t_G|`$. Every valuation on that side equals its threshold at $`j`$, by the profile hypothesis on the edge.

Use the weight $`W_G=\sum_P a_P\log N(P)`$ over the representatives. For an earlier coordinate take $`\ell=0`$, and for a cut within the same coordinate take its label $`\ell`$. The gap is $`(\ell-j)W_G`$. When $`x`$ is outside, the simultaneous congruences give at least $`(\ell-j)a_P`$ in the valuation of $`t-1`$ at each deficient prime, doubled across conjugates as before. The denominator cost on a group is $`|t_G(z)-t_G(z')|W_G`$. For earlier coordinates sum the full gaps, allowing different groups or orientations. For the same coordinate the sign agrees and the cost is the absolute gap difference. This proves (8) with the new gaps. The cut count, square trees and packing are unchanged.

### 8.2. Subgroups of the rational unit circle

Let $`\Gamma\subset\{z\in\mathbb Q(i):z\bar z=1\}`$ be a multiplicative subgroup of free rank two. Count an unordered edge if either orientation belongs to $`\Gamma`$. The count is $`O(n(\log n)^2)`$ with an absolute constant, and for each fixed $`\Gamma`$ the maximum is $`\Theta_\Gamma(n(\log n)^2)`$.

For the upper bound adjoin $`-1`$ if necessary. The map recording one valuation per split pair has kernel contained in the four Gaussian units. Its image spans a two-dimensional rational vector space $`V`$ with finite support, since a rational basis of the image span has finite support. Consider the nonzero coordinate forms on $`V`$.

If they form two proportionality classes, the integral vectors in each class lie on one rational line. Dividing an integral vector on that line by the gcd of its entries gives a primitive integral profile. Bézout's identity shows that every integral vector on the line is an integer multiple of this profile. Interchange representatives with their conjugates where needed to make all entries positive. Section 8.1 applies with at most two groups and $`h=0`$.

Otherwise take three pairwise nonproportional forms. Translate components as in Section 3. For each of these three primes form a full residue tree on each component, continuing past the largest valuation of any distinct pair, including positive levels. At each branching node choose one largest child by number of points. Every other child has at most half the parent's points. On a root-to-leaf path there are at most $`H`$ steps into such other children.

At the separating node for an edge in each tree, at least one endpoint takes such a step. Some endpoint does so in at least two trees. Assign the edge to it, recording two tree names and the ordinal numbers of these steps on its paths. The two node labels recover two independent valuations, hence the whole vector in $`V`$. At most four directions have that vector. The count in this case is at most $`12nH^2`$.

For the lower bound choose independent $`\gamma_1,\gamma_2\in\Gamma`$ and an integer $`B\ge2`$ clearing both in $`\mathbb Z[i]`$. Use the directions $`\gamma_1^u\gamma_2^v`$ for $`1\le u,v\le a`$. They are distinct modulo sign by independence after squaring. Each becomes integral on multiplication by $`Q=B^{2a}`$ and then has modulus $`Q`$. Take $`a=\lfloor\delta\log n\rfloor`$ with $`2\delta\log B<1/2`$. The square patch in Section 6.2 gives the lower bound for these counted edges. Other unit edges in this example need not belong to the subgroup.

The three-tree argument has a higher-rank version under an additional hypothesis. Suppose $`\dim V=R\ge1`$ and the nonzero coordinate forms in $`V^*`$ cannot be covered by two proper linear subspaces. Select at most $`R(R+1)/2`$ forms whose symmetric squares span the squares of all forms in the list. If the selected forms lay in the union of two hyperplanes with equations $`f=0`$, $`g=0`$, the linear functional on symmetric squares taking $`\ell^2`$ to $`f(\ell)g(\ell)`$ would vanish on every coordinate square. This would cover the original list by the same hyperplanes. Now assign each selected separating step to an endpoint taking a child other than the chosen largest. One endpoint's assigned forms span $`V^*`$, since otherwise the two spans would be a forbidden cover. Record a basis and its $`R`$ step numbers. This gives at most
```math
 4\binom{R(R+1)/2}{R}nH^R
```
edges under the stated hypothesis. In higher rank the forms may lie in two proper subspaces without forming disjoint proportional groups. This argument gives no general rank-$`R`$ conclusion in that case.

## 9. Scope and sources

The estimates concern genuine unit displacements. Large common denominator factors can be introduced by rotating a rational configuration by a unit direction supported at a fresh split prime. This preserves its graph. Conversely, a short sum can lose a denominator prime even without a vanishing subsum, as in
```math
 \frac{3+4i}{5}+\frac{56+33i}{65}=\frac{19+17i}{13}.
```
Both summands have modulus one. The cut count in (2) pays for every active pair, and its exponential factors alone can cost a power of $`n`$ when $`s`$ is comparable to $`\log n`$. Controlling many varying primes at unrestricted height remains an obstacle.

OpenAI Codex developed the arguments and reviewed their source proofs in separate sessions. This manuscript combines those arguments. No priority claim or formal verification is made.

1. P. Erdős, *On sets of distances of $`n`$ points*, §3 and Theorem 2, <https://www.renyi.hu/~p_erdos/1946-03.pdf#page=1> and <https://www.renyi.hu/~p_erdos/1946-03.pdf#page=2>. See also *On some problems of elementary and combinatorial geometry*, p. 103, (3), <https://www.renyi.hu/~p_erdos/1975-25.pdf#page=5>, and the planar part of <https://www.erdosproblems.com/1085>.
2. OpenAI, *Planar Point Sets with Many Unit Distances*, <https://cdn.openai.com/pdf/74c24085-19b0-4534-9c90-465b8e29ad73/unit-distance-proof.pdf#page=1>. N. Alon, T. F. Bloom, W. T. Gowers, D. Litt, W. Sawin, A. Shankar, J. Tsimerman, V. Wang and M. Matchett Wood, *Remarks on the disproof of the unit distance conjecture*, Theorem 1.1 and the discussion of bounded degree, <https://arxiv.org/pdf/2605.20695#page=1> and <https://arxiv.org/pdf/2605.20695#page=16>.
3. Historical question, <https://www.erdosproblems.com/90>. W. Sawin, <https://www.erdosproblems.com/forum/thread/90#post-7789>. T. Bloom, <https://www.erdosproblems.com/forum/thread/90#post-7793>.
4. R. Schwartz, *Using the subspace theorem to bound unit distances*, Theorem 2, <https://arxiv.org/pdf/1211.4948v2#page=2>, and the grid discussion, <https://arxiv.org/pdf/1211.4948v2#page=5>. R. Schwartz and J. Solymosi, *Combinatorial Applications of the Subspace Theorem*, Theorem 9, <https://arxiv.org/pdf/1311.3743#page=9>. For discussion of multiplicative rank see also J. Solymosi, §5.2, <https://arxiv.org/pdf/2609.17453#page=5>.
5. R. Schwartz, J. Solymosi and F. de Zeeuw, *Rational Distances with Rational Angles*, Theorem 2.1, <https://arxiv.org/pdf/1008.3671#page=3>. Rational angle in units of $`\pi`$ forces a root of unity. Among rational unit directions only the four Gaussian units qualify.
6. R. Agrawal, T. F. Bloom and G. Petridis, *More on the sum-product problem for integers with few prime factors*, Theorem 4, <https://arxiv.org/pdf/2512.04931#page=3>. It bounds the size of $`A+AA`$ for a rational set with restrictions on prime factors of numerators and denominators.
7. A. V. Sutherland, MIT 18.785, Fall 2019, Lecture 18, statement of the prime number theorem for arithmetic progressions, <https://math.mit.edu/classes/18.785/2019fa/LectureNotes18.pdf#page=3>.
8. A. V. Sutherland, same course, ideal class finiteness, Corollary 14.21, <https://math.mit.edu/classes/18.785/2019fa/LectureNotes14.pdf#page=8>, Dirichlet's unit theorem, Theorem 15.12, <https://math.mit.edu/classes/18.785/2019fa/LectureNotes15.pdf#page=8>, and positive density of completely split primes, Theorem 21.15 and Corollary 21.16, <https://math.mit.edu/classes/18.785/2019fa/LectureNotes21.pdf#page=8>.
