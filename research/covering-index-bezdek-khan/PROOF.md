# Three problems of Bezdek and Khan on the covering index

## 1. Statements

For a convex body $`K\subset\mathbb R^d`$ (compact, convex, with interior points) and $`0<\lambda\le1`$ let $`N_\lambda(K)`$ be the least number of translates of $`\lambda K`$ whose union contains $`K`$. The *covering index* of Bezdek and Khan is

```math
\mathop{\mathrm{coin}}(K)=\inf_{0<\lambda\le1/2}\frac{N_\lambda(K)}{1-\lambda}.
```

It is invariant under invertible affine maps. A translate of $`\lambda K`$ lies in a translate of $`\lambda'K`$ if $`\lambda\le\lambda'`$, so $`N_\lambda(K)`$ does not increase with $`\lambda`$. Write $`B^d`$ for the Euclidean unit ball, $`D=B^2`$, and $`Q^m=[-1,1]^m`$, where $`Q^0`$ is a point. For $`0<s<1/21`$ put

```math
H=\{x\in\mathbb R^3:\ x_1+x_2+x_3=0,\ |x_i|\le1\},\qquad
K_s=\{x\in\mathbb R^3:\ x_1+x_2+x_3=0,\ -1-s\le x_i\le1-s\}.
```

These are planar convex bodies in the plane $`E=\{x_1+x_2+x_3=0\}`$. $`H`$ is an affine regular hexagon, the central section of the cube $`Q^3`$, and $`K_s`$ is a translate of the parallel section $`Q^3\cap\{x_1+x_2+x_3=3s\}`$.

**Theorem 1.** Let $`d\ge2`$, $`m=d-2`$ and $`0<s<1/21`$. Then $`\mathop{\mathrm{coin}}(H\times Q^m)\le12\cdot2^m`$, but $`\mathop{\mathrm{coin}}(K_s\times Q^m)\ge\frac{49}4\cdot2^m`$. Consequently:

1. $`\mathop{\mathrm{coin}}`$ is not upper semicontinuous on the space of $`d`$-dimensional convex bodies, for every $`d\ge2`$.
2. For every $`d\ge2`$ there are $`d`$-dimensional convex bodies $`K_1,K_2`$ with $`\mathop{\mathrm{coin}}(K_1+K_2)<\min\{\mathop{\mathrm{coin}}(K_1),\mathop{\mathrm{coin}}(K_2)\}`$. One can take $`K_2=-K_1`$, so $`\mathop{\mathrm{coin}}(K)\le\mathop{\mathrm{coin}}(K-K)`$ is false in general as well. The same holds for every number $`n\ge2`$ of summands.

**Theorem 2.** For $`k\ge2`$ we have $`\mathop{\mathrm{coin}}(D^k)=2\cdot7^k`$ and $`\mathop{\mathrm{coin}}(D^k\times[-1,1])=4\cdot7^k`$. For every $`d\ge26`$ the ball does not maximize the covering index: $`\mathop{\mathrm{coin}}(B^d)<\mathop{\mathrm{coin}}(D^{d/2})`$ for even $`d`$ and $`\mathop{\mathrm{coin}}(B^d)<\mathop{\mathrm{coin}}(D^{(d-1)/2}\times[-1,1])`$ for odd $`d`$. The quotient of the two sides grows at least like $`(\sqrt7/2-o(1))^d`$.

Part 1 of Theorem 1 answers Problem 1 of Bezdek and Khan. Part 2 refutes both inequalities in their Problem 2, the one with the maximum and the weaker one with the minimum. Theorem 2 refutes the inequality $`\mathop{\mathrm{coin}}(K)\le\mathop{\mathrm{coin}}(B^d)`$ of their Problem 3. It holds for $`d=2`$ by their work. For $`3\le d\le25`$ this text decides nothing.

## 2. The hexagons

All vectors below lie in $`E`$, and indices are taken modulo 3. Since $`(1-s)H\subset K_s\subset(1+s)H`$, the bodies $`K_s`$ converge to $`H`$ in the Banach–Mazur distance as $`s\to0`$.

The boundary of $`K_s`$ consists of six edges:

- $`A_i`$, where $`x_i=-1-s`$ and the other two coordinates run through $`[2s,1-s]`$ with sum $`1+s`$;
- $`B_i`$, where $`x_i=1-s`$ and the other two coordinates run through $`[-1-s,2s]`$ with sum $`-(1-s)`$.

We measure length on an edge by the change of either of its two varying coordinates. So $`A_i`$ has length $`1-3s`$ and $`B_i`$ has length $`1+3s`$, and the total length of the boundary is $`6`$. The edges $`A_i`$ and $`B_j`$ with $`i\ne j`$ share a vertex. No other pairs of edges meet.

A translate $`c+\lambda K_s`$, $`c\in E`$, is the set of $`x\in E`$ with

```math
c_i-\lambda(1+s)\le x_i\le c_i+\lambda(1-s)\qquad(i=1,2,3).\tag{1}
```

In particular **two points of one translate of $`\lambda K_s`$ differ by at most $`2\lambda`$ in every coordinate.**

**Lemma 1.** $`N_{1/2}(H)\le6`$, so $`\mathop{\mathrm{coin}}(H)\le12`$.

*Proof.* Let $`v`$ be one of the six vertices of $`H`$, the permutations of $`(1,-1,0)`$. The copy $`\frac12v+\frac12H`$ contains the centre $`0=\frac12v+\frac12(-v)`$ and, for each of the two neighbouring vertices $`w`$, the half edge from $`v=\frac12v+\frac12v`$ to $`\frac12v+\frac12w`$. So the six copies contain the whole boundary of $`H`$. Each is convex and contains $`0`$, so their union contains every segment from $`0`$ to the boundary, that is, $`H`$. ∎

**Lemma 2.** $`N_{1/2}(K_s)\ge7`$ for $`0<s<1/21`$.

*Proof.* For $`u\in I=[2s,1-s]`$ let $`X_u`$ be the set of the six boundary points

```math
a_i(u)\in A_i:\ x_i=-1-s,\ x_{i+1}=u,\ x_{i+2}=1+s-u;\qquad
b_i(u)\in B_i:\ x_i=1-s,\ x_{i-1}=u-1,\ x_{i+1}=s-u .
```

They lie on these edges because $`u,1+s-u\in[2s,1-s]`$ and $`u-1,s-u\in[-1+2s,-s]\subset[-1-s,2s]`$.

*Claim. A translate $`T`$ of $`\frac12K_s`$ contains at most one point of $`X_u`$ for all but finitely many $`u\in I`$.* Two points of $`T`$ differ by at most $`1`$ in each coordinate. We compare the points of $`X_u`$ for $`2s<u<1-s`$.

- $`a_i(u)`$ and $`a_j(u)`$, $`i\ne j`$: in coordinate $`i`$ they differ by at least $`2s-(-1-s)>1`$.
- $`a_i(u)`$ and $`b_i(u)`$: in coordinate $`i`$ they differ by $`2`$.
- $`b_i(u)`$ and $`b_{i+1}(u)`$: coordinate $`i`$ is $`1-s`$ and $`u-1`$, with difference $`2-s-u>1`$. Every pair of different $`b`$-points has this form.
- $`a_i(u)`$ and $`b_{i+1}(u)`$: coordinate $`i+2`$ is $`1+s-u`$ and $`s-u`$, with difference exactly $`1`$. If $`T`$ contains both, then the range of coordinate $`i+2`$ on $`T`$, which has length $`1`$ by (1), is $`[s-u,1+s-u]`$. So $`T`$ determines $`u`$.
- $`a_i(u)`$ and $`b_{i-1}(u)`$: coordinate $`i+1`$ is $`u`$ and $`u-1`$ (the coordinate $`(i-1)-1`$ of $`b_{i-1}`$), again with difference exactly $`1`$, so $`T`$ determines $`u`$.

So $`T`$ contains two points of $`X_u`$ for at most six values $`u\in(2s,1-s)`$. This proves the claim.

Now suppose that six translates of $`\frac12K_s`$ cover $`K_s`$. By the claim, for all but finitely many $`u\in I`$ each of them contains exactly one point of $`X_u`$. Let $`T=c+\frac12K_s`$ be one of the six that contains $`0`$. A point $`a_i(u)`$ has coordinate $`x_i=-1-s`$, so it differs from $`0`$ by more than $`1`$ there and is not in $`T`$. So for almost every $`u\in I`$ some $`b_i(u)`$ is in $`T`$.

The index $`i`$ does not depend on $`u`$. Indeed let $`b_i(u),b_{i+1}(u')\in T`$ with $`u,u'\in I`$. Coordinate $`i`$ gives $`(1-s)-(u'-1)\le1`$, so $`u'\ge1-s`$. Coordinate $`i+1`$ gives $`(1-s)-(s-u)\le1`$, so $`u\le2s`$. So if $`T`$ contained points $`b_i(u)`$ for two different indices $`i`$, it would contain points $`b_i(u)`$ only for the two end points $`u`$ of $`I`$, which contradicts the previous paragraph.

So for one index, say $`i=1`$, $`T`$ contains $`b_1(u)`$ for almost every $`u\in I`$. As $`T`$ is closed and convex, it contains a segment of length $`|I|=1-3s`$ on the edge $`B_1`$. On the other hand, on $`B_1`$ we have $`x_2+x_3=-(1-s)`$, and in $`T`$ we have $`x_j\ge c_j-\frac12(1+s)`$ for $`j=2,3`$. So on $`T\cap B_1`$ the coordinate $`x_2`$ runs through an interval of length at most

```math
-(1-s)-c_2-c_3+(1+s)=c_1+2s .
```

Since $`0\in T`$, (1) gives $`c_1\le\frac12(1+s)`$. So $`1-3s\le\frac12+\frac52s`$, that is $`s\ge\frac1{11}`$, a contradiction. ∎

**Lemma 3.** If $`0<s<1/21`$ and $`0<\lambda\le3/7`$, then $`N_\lambda(K_s)\ge3/\lambda`$.

*Proof.* Let $`T`$ be a translate of $`\lambda K_s`$. We show that $`T`$ covers at most the length $`2\lambda`$ of the boundary. The total length is $`6`$, so this gives the lemma. Note $`2\lambda\le\frac67<1-3s`$.

$`T`$ cannot meet two edges that do not share a vertex: for $`A_i,A_j`$ and for $`A_i,B_i`$ coordinate $`i`$ differs by at least $`1+3s`$, and for $`B_i,B_j`$ it differs by at least $`(1-s)-2s=1-3s`$. Three edges are never pairwise adjacent, so $`T`$ meets one edge or two adjacent edges. If it meets one edge, it covers at most $`2\lambda`$ of it. Suppose it meets $`A_i`$ and $`B_j`$ and let $`l`$ be the third index. The common vertex has $`x_l=2s`$. On $`A_i`$ we have $`x_l\ge2s`$ and on $`B_j`$ we have $`x_l\le2s`$. So a point of $`A_i`$ at distance $`p`$ from the vertex has $`x_l=2s+p`$, and a point of $`B_j`$ at distance $`q`$ from it has $`x_l=2s-q`$. So $`p+q\le2\lambda`$ for all points of $`T`$ on these edges, and the covered length is at most $`2\lambda`$. ∎

**Proposition 4.** $`\mathop{\mathrm{coin}}(K_s)\ge\frac{49}4`$ for $`0<s<1/21`$. More generally $`N_\lambda(K_s)\ge\frac{49}4(1-\lambda)`$ for all $`0<\lambda\le\frac12`$.

*Proof.* For $`\frac37\le\lambda\le\frac12`$ Lemma 2 and monotonicity give $`N_\lambda(K_s)\ge7=\frac{49}4\cdot\frac47\ge\frac{49}4(1-\lambda)`$. For $`\lambda\le\frac37`$ Lemma 3 gives $`N_\lambda(K_s)/(1-\lambda)\ge3/(\lambda(1-\lambda))\ge3/(\frac37\cdot\frac47)=\frac{49}4`$, because $`\lambda(1-\lambda)`$ increases on $`[0,\frac12]`$. ∎

**Lemma 5.** For a convex body $`K`$ and $`0<\lambda<1`$ we have $`N_\lambda(K\times Q^m)\ge2^mN_\lambda(K)`$, and $`N_{1/2}(K\times Q^m)\le2^mN_{1/2}(K)`$.

*Proof.* A translate of $`\lambda(K\times Q^m)`$ is a product $`T\times T'`$ with a translate $`T`$ of $`\lambda K`$ and a cube $`T'`$ of side $`2\lambda<2`$. So it meets $`K\times\{v\}`$ for at most one of the $`2^m`$ vertices $`v`$ of $`Q^m`$. Covering one set $`K\times\{v\}`$ takes at least $`N_\lambda(K)`$ translates. The second inequality follows by taking products of the translates in a covering of $`K`$ with the $`2^m`$ half-size cubes that tile $`Q^m`$. ∎

**Proof of Theorem 1.** By Lemmas 1 and 5, $`\mathop{\mathrm{coin}}(H\times Q^m)\le2\cdot2^m\cdot6`$. By Proposition 4 and Lemma 5, $`\mathop{\mathrm{coin}}(K_s\times Q^m)\ge2^m\cdot\frac{49}4`$.

For part 1 let $`s\to0`$. Then $`K_s\times Q^m\to H\times Q^m`$ in the Banach–Mazur distance, because $`(1-s)(H\times Q^m)\subset K_s\times Q^m\subset(1+s)(H\times Q^m)`$. But $`\limsup\mathop{\mathrm{coin}}(K_s\times Q^m)\ge\frac{49}4\cdot2^m>12\cdot2^m\ge\mathop{\mathrm{coin}}(H\times Q^m)`$.

For part 2 let $`K_1=K_s\times Q^m`$ and $`K_2=-K_1=(-K_s)\times Q^m`$. The index is affine invariant, so both have covering index at least $`\frac{49}4\cdot2^m`$. The hexagon $`K_s`$ has the six outer normals of $`H`$, and in the directions $`x_i`$ and $`-x_i`$ its support numbers are $`1-s`$ and $`1+s`$. The Minkowski sum of two polygons with these outer normals has the same outer normals, and support numbers add, so $`K_s+(-K_s)=2H`$. So $`K_1+K_2=2(H\times Q^m)`$ and $`\mathop{\mathrm{coin}}(K_1+K_2)\le12\cdot2^m`$. For $`n>2`$ summands replace $`K_1`$ by $`n-1`$ copies of $`\frac1{n-1}K_1`$. ∎

## 3. Powers of the disc

**Lemma 6.** For $`0<\lambda\le\frac12`$, $`k\ge1`$ and $`r\in\{0,1\}`$,

```math
N_\lambda(D^k\times[-1,1]^r)\ge2^r\Bigl(1+\frac{\pi}{\arcsin\lambda}\Bigr)^k .
```

*Proof.* Let $`\mu`$ be the measure on $`D`$ that has mass $`1`$ at the centre and total mass $`\pi/\arcsin\lambda`$ spread uniformly over the unit circle. Let $`T`$ be a disc of radius $`\lambda`$. If $`T`$ contains the centre, then its points have norm at most $`2\lambda\le1`$, with norm $`1`$ for at most one point. So $`\mu(T)=1`$. If $`T`$ does not contain the centre, then it meets the circle in an arc (or not at all). If this arc had angle $`\pi`$ or more, then $`T`$ would contain the centre by convexity. Its end points have distance at most $`2\lambda`$, so its angle is at most $`2\arcsin\lambda`$, and $`\mu(T)\le\frac{2\arcsin\lambda}{2\pi}\cdot\frac{\pi}{\arcsin\lambda}=1`$.

Let $`\nu`$ be the measure with mass $`1`$ at each of $`\pm1`$. An interval of length $`2\lambda<2`$ has $`\nu`$-measure at most $`1`$. A translate of $`\lambda(D^k\times[-1,1]^r)`$ is a product of discs of radius $`\lambda`$ and at most one such interval. So its measure under the product of $`k`$ copies of $`\mu`$ and $`r`$ copies of $`\nu`$ is at most $`1`$, while the measure of the whole body is the right-hand side. ∎

**Proposition 7.** For $`k\ge2`$ and $`r\in\{0,1\}`$, $`\mathop{\mathrm{coin}}(D^k\times[-1,1]^r)=2^{r+1}\cdot7^k`$.

*Proof.* The disc is covered by seven discs of radius $`\frac12`$: one at the centre and six with centres $`\frac{\sqrt3}2e^{ij\pi/3}`$. (This is also Lemma 8 below for $`d=2`$.) With products and with two half-size intervals, $`N_{1/2}\le2^r7^k`$, which gives "$`\le`$".

For the other direction, $`\arcsin`$ is convex on $`[0,\frac12]`$ with $`\arcsin0=0`$ and $`\arcsin\frac12=\frac\pi6`$, so $`\arcsin\lambda\le\frac\pi3\lambda`$ and $`1+\pi/\arcsin\lambda\ge1+3/\lambda\ge7`$. The function $`(1+3/\lambda)^2`$ is convex, with value $`49`$ and derivative $`-168`$ at $`\lambda=\frac12`$. So

```math
(1+3/\lambda)^2\ge49+168(\tfrac12-\lambda)\ge49+98(\tfrac12-\lambda)=98(1-\lambda)\qquad(0<\lambda\le\tfrac12).
```

Together with Lemma 6, $`N_\lambda(D^k\times[-1,1]^r)\ge2^r\cdot7^{k-2}\cdot98(1-\lambda)=2^{r+1}7^k(1-\lambda)`$. ∎

## 4. The ball

Let $`d\ge3`$, let $`\sigma`$ be the normalized surface measure on $`S^{d-1}`$, and let $`\Omega(\theta)`$ be the measure of a closed cap of angular radius $`\theta`$. Let $`C`$ be the least number of closed caps of angular radius $`\frac\pi6`$ that cover $`S^{d-1}`$.

**Lemma 8.** $`N_{1/2}(B^d)\le1+C`$ for every $`d\ge2`$.

*Proof.* Take the ball of radius $`\frac12`$ about $`0`$ and the balls of radius $`\frac12`$ about $`\frac{\sqrt3}2u`$ for the centres $`u`$ of the caps. A point of $`B^d`$ with norm greater than $`\frac12`$ is $`tu'`$ with $`\frac12<t\le1`$ and $`|u'|=1`$, and $`u'`$ has angle at most $`\frac\pi6`$ with some centre $`u`$. Then

```math
\bigl|tu'-\tfrac{\sqrt3}2u\bigr|^2\le t^2-\tfrac32t+\tfrac34=\tfrac14+(t-1)(t-\tfrac12)\le\tfrac14 .\qquad∎
```

**Lemma 9.** For $`0<\eta<\frac\pi6`$ with $`2\eta\le\frac\pi6`$ and $`\varphi=\frac\pi6-\eta`$,

```math
C\le1+\frac1{\Omega(\varphi)}\Bigl(1+\ln\frac{\Omega(\varphi)}{\Omega(\eta)}\Bigr).
```

*Proof.* Let $`N=\lceil\Omega(\varphi)^{-1}\ln(\Omega(\varphi)/\Omega(\eta))\rceil`$. For $`N`$ independent uniform centres, the expected measure of the set not covered by the caps of radius $`\varphi`$ is $`(1-\Omega(\varphi))^N\le e^{-N\Omega(\varphi)}\le\Omega(\eta)/\Omega(\varphi)`$. Fix centres for which the uncovered set $`V`$ has at most this measure. Choose a maximal family of pairwise disjoint closed caps of radius $`\eta`$ contained in $`V`$. It has at most $`\sigma(V)/\Omega(\eta)\le1/\Omega(\varphi)`$ members. Add their centres to the $`N`$ centres. Now the caps of radius $`\frac\pi6`$ cover the sphere: let $`x\in S^{d-1}`$. If the cap of radius $`\eta`$ about $`x`$ is not contained in $`V`$, it has a point in a cap of radius $`\varphi`$ about one of the first $`N`$ centres, and $`x`$ has angle at most $`\varphi+\eta=\frac\pi6`$ with this centre. Otherwise it meets a member of the family, and $`x`$ has angle at most $`2\eta\le\frac\pi6`$ with its centre. ∎

**Lemma 10.** For $`d\ge3`$ and $`0<\eta\le\varphi\le\frac\pi2`$,

```math
\Omega(\varphi)\ge\frac{\sin^{d-1}\varphi}{\sqrt{2\pi(d+1)}},\qquad
\frac{\Omega(\varphi)}{\Omega(\eta)}\le\Bigl(\frac\varphi\eta\Bigr)^{d-1}.
```

*Proof.* We have $`\Omega(\theta)=\int_0^\theta\sin^{d-2}t\,dt\,/\,W_{d-2}`$ with $`W_n=\int_0^\pi\sin^nt\,dt`$. From $`W_nW_{n-1}=2\pi/n`$ and $`W_n<W_{n-1}`$ we get $`W_n<\sqrt{2\pi/n}`$ for $`n\ge1`$. Also $`\int_0^\varphi\sin^{d-2}t\,dt\ge\int_0^\varphi\sin^{d-2}t\cos t\,dt=\sin^{d-1}\varphi/(d-1)`$. Finally $`(d-1)^2/(d-2)\le d+1`$ for $`d\ge3`$. This gives the first inequality. For the second put $`c=\varphi/\eta\ge1`$. Since $`\sin`$ is concave on $`[0,\frac\pi2]`$ and vanishes at $`0`$, $`\sin(ct)\le c\sin t`$ for $`0\le t\le\eta`$. So $`\int_0^\varphi\sin^{d-2}=c\int_0^\eta\sin^{d-2}(ct)\,dt\le c^{d-1}\int_0^\eta\sin^{d-2}t\,dt`$. ∎

**Proposition 11.** For $`d\ge26`$,

```math
\mathop{\mathrm{coin}}(B^d)\le U(d):=4+1.576\cdot2^d\sqrt{2\pi(d+1)}\,\bigl(1+(d-1)\ln(2d-1)\bigr)<4\cdot7^{(d-1)/2}.
```

*Proof.* Take $`\eta=\frac\pi{12d}`$ in Lemma 9, so $`\varphi=(2d-1)\eta`$. By Lemmas 8, 9 and 10,

```math
\mathop{\mathrm{coin}}(B^d)\le2N_{1/2}(B^d)\le4+2\,\frac{\sqrt{2\pi(d+1)}}{\sin^{d-1}\varphi}\bigl(1+(d-1)\ln(2d-1)\bigr).
```

Here $`2\sin\varphi=\cos\eta-\sqrt3\sin\eta\ge1-y`$ with $`y=\sqrt3\eta+\frac12\eta^2`$. Now $`\sqrt3\,\pi/12<0.45346`$ and $`\frac12(\pi/12)^2/26<0.00133`$, so $`y<0.4548/d`$ for $`d\ge26`$. From $`-\ln(1-y)\le y/(1-y)`$,

```math
-(d-1)\ln(1-y)\le\frac{0.4548\,(d-1)}{d-0.4548}<0.4548 .
```

So $`\sin^{-(d-1)}\varphi<2^{d-1}e^{0.4548}<1.576\cdot2^{d-1}`$. This is the first inequality.

For the second inequality at $`d=26`$: $`1.576\cdot2^{26}<1.0577\cdot10^8`$, $`\sqrt{54\pi}<13.03`$ and $`1+25\ln51<99.30`$. So $`U(26)<1.369\cdot10^{11}`$, while $`4\cdot7^{12.5}>1.464\cdot10^{11}`$. From $`d`$ to $`d+1`$ the right-hand side grows by the factor $`\sqrt7>2.64`$. The left-hand side grows by less than $`2.2`$: the constant $`4`$ does not grow, $`2^d`$ doubles, the root grows by $`\sqrt{(d+2)/(d+1)}\le\sqrt{28/27}<1.019`$, and the last factor by less than $`1.051`$, because

```math
\frac{1+d\ln(2d+1)}{1+(d-1)\ln(2d-1)}\le\frac d{d-1}\cdot\frac{\ln(2d+1)}{\ln(2d-1)}\le\frac d{d-1}\Bigl(1+\frac2{(2d-1)\ln(2d-1)}\Bigr)\le\frac{26}{25}\Bigl(1+\frac2{51\ln51}\Bigr)<1.0504,
```

and $`2\cdot1.019\cdot1.051<2.2`$. ∎

**Proof of Theorem 2.** The values are Proposition 7. For even $`d\ge26`$, $`\mathop{\mathrm{coin}}(D^{d/2})=2\cdot7^{d/2}=2\sqrt7\cdot7^{(d-1)/2}>4\cdot7^{(d-1)/2}`$. For odd $`d`$, $`\mathop{\mathrm{coin}}(D^{(d-1)/2}\times[-1,1])=4\cdot7^{(d-1)/2}`$. Both exceed $`\mathop{\mathrm{coin}}(B^d)`$ by Proposition 11, and $`U(d)=2^{d+o(d)}`$. ∎

## 5. Remarks

- $`\mathop{\mathrm{coin}}(H)=12`$ exactly, by Bezdek and Khan. Only the upper bound is used here.
- Part 2 of Theorem 1 uses two summands. Since $`K_2=-K_1`$, it also shows that a non-symmetric body can have a larger covering index than its difference body. So the reduction of the supremum of $`\mathop{\mathrm{coin}}`$ to symmetric bodies that Bezdek and Khan proposed cannot be obtained in this way.
- Problem 3 was motivated by the illumination number, because an affirmative answer would have given a bound $`2^{d+o(d)}`$. Theorem 2 closes this route. It says nothing against the illumination conjecture. A bound $`2^{d+o(d)}`$ for the illumination number of all convex bodies was proved by other means in arXiv:2609.23913.
