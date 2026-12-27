# Exposed faces and projection counts of convex lattice sets

27 December 2026. A second reader, the campaign coordinator, read Sections 1 to 4 of commit 4c6ff47a by inspection and found no gap. The scripts and the external sources were not part of that reading. Partial results on Problem 5.3 of Gardner, Gronchi and Zong (2005), https://doi.org/10.1007/s00454-005-1169-z . The problem itself remains open. No Lean verification.

## Results

A *convex lattice set* is a finite set $`K\subset\mathbb Z^n`$ with $`K=\mathrm{conv}(K)\cap\mathbb Z^n`$. Two such sets have *equal projection counts* if $`|K|u^\perp|=|L|u^\perp|`$ for every $`u\in\mathbb Z^n`$.

**Theorem 1 (planar classification).** Let $`X\ne Y`$ be convex lattice sets in $`\mathbb Z^2`$ whose union is not contained in a line. Suppose that every $`u\in\mathbb Z^2\setminus 2\mathbb Z^2`$ has the same number of representations $`u=x+x'`$ with $`x,x'\in X`$ as with $`x,x'\in Y`$. Then, up to exchanging $`X`$ and $`Y`$ and up to an affine unimodular map, there are vectors $`g_1,\dots,g_N`$ with

```math
X+Y=\prod_{i}(1+z^{g_i}),\qquad X-Y=\prod_i(1-z^{g_i})
```

as generating polynomials, where $`(g_i)`$ is one of

- $`N=2`$: two linearly independent vectors. Here $`X`$ and $`Y`$ are the two pairs of opposite vertices of a parallelogram.
- $`N=3`$: $`e,\ f,\ f-e`$ for a basis $`e,f`$. Here $`|X|=|Y|=4`$.
- $`N=4`$: $`e,\ f,\ f+e,\ f-e`$ for a basis $`e,f`$. Here $`|X|=|Y|=8`$.

Conversely $`X^2-Y^2=\prod_i(1-z^{2g_i})`$ has only even exponents, so each of these pairs satisfies the condition on representations. For $`N=3,4`$ the sets are convex lattice sets. For $`N=2`$ they are convex lattice sets exactly when $`g_1+g_2`$ and $`g_1-g_2`$ are primitive.

**Theorem 2 (exposed faces).** Let $`K,L\subset\mathbb Z^n`$ be full-dimensional origin-symmetric convex lattice sets with equal projection counts and $`D=\mathrm{conv}(K\cup L)`$. Let $`F`$ be a face of $`D`$ of dimension 1 or 2 whose height $`h_F`$ (defined in Section 1) is a power of two. Then $`K\cap F=L\cap F`$, or

- $`\dim F=1`$, one endpoint of $`F`$ is the only point of $`K`$ on $`F`$ and the other endpoint is the only point of $`L`$ on $`F`$, or
- $`\dim F=2`$ and $`(K\cap F,\ L\cap F)`$ is one of the pairs in Theorem 1.

For $`u\in\mathbb Z^n`$ let $`g_K(u)=|K\cap(K+u)|`$.

**Theorem 3 (vectors outside $`2\mathbb Z^n`$).** Let $`K,L\subset\mathbb Z^n`$ be nonempty centrally symmetric convex lattice sets with $`|K|=|L|`$ and $`g_K(u)=g_L(u)`$ for every $`u\in\mathbb Z^n\setminus2\mathbb Z^n`$. Then $`L`$ is a translate of $`K`$.

**Corollary.** Let $`n\ge2`$ and let $`A,B\subset\mathbb Z^n`$ be centrally symmetric convex lattice sets with equal projection counts. If neither set contains four collinear points, then $`B`$ is a translate of $`A`$.

**Theorem 4 (three consecutive hyperplanes).** Let $`n\ge2`$ and let $`A,B\subset\mathbb Z^n`$ be centrally symmetric full-dimensional convex lattice sets with equal projection counts. Suppose that, for one primitive integer functional $`\ell`$, each of $`A`$ and $`B`$ lies in three consecutive hyperplanes $`\ell=j-1,j,j+1`$ (the value of $`j`$ may differ). Then $`B`$ is a translate of $`A`$.

Equal projection counts give $`g_A(u)=g_B(u)`$ only for primitive $`u`$ (Section 1). Theorem 3 says that the odd nonprimitive vectors are the whole difficulty in Problem 5.3. Theorem 4 answers the question for sets of lattice width at most two in a common direction, in every dimension. The size of the sets is not restricted in Theorems 3 and 4.

## 1. Preliminaries

**Counts.** For primitive $`u`$, $`|K|u^\perp|=|K|-g_K(u)`$ with $`g_K(u)=|K\cap(K+u)|`$ (Lemma 5.1 of the source). For $`n\ge2`$ the size $`|K|`$ is the largest count, so equal projection counts mean $`|K|=|L|`$ and $`g_K(u)=g_L(u)`$ for all primitive $`u`$.

**Centres.** Let $`K`$ have centre $`c\in\frac12\mathbb Z^n`$ and let $`u`$ be primitive. The involution $`(x,y)\mapsto(2c-y,2c-x)`$ acts on the pairs in $`K`$ with $`x-y=u`$. Its only possible fixed pair is $`x=c+u/2`$, $`y=c-u/2`$. So

```math
g_K(u)\text{ is odd}\iff c+u/2\in K. \tag{1}
```

If $`c`$ is integral, every $`g_K(u)`$ is even, since $`u/2`$ is not integral. If $`c`$ is not integral, take $`x\in K`$ and write $`2(x-c)=mu`$ with $`u`$ primitive. Then $`m`$ is odd and $`c+u/2`$ is a lattice point of the segment from $`2c-x`$ to $`x`$, so $`g_K(u)`$ is odd, and every such $`u`$ is congruent to $`2c`$ modulo 2. Hence the counts determine $`2c`$ modulo $`2\mathbb Z^n`$. After a lattice translation $`K`$ and $`L`$ have the same centre.

With a common centre, use centred coordinates. By symmetry $`g_K(u)`$ is the number $`r_K(u)`$ of pairs $`(x,x')\in K^2`$ with $`x+x'=u`$. So

```math
r_K(u)=r_L(u)\quad\text{for all primitive }u. \tag{2}
```

**Faces.** Let $`F`$ be a proper face of $`D=\mathrm{conv}(K\cup L)`$. If $`u/2\in F`$ and $`u=x+x'`$ with $`x,x'\in D`$, then $`x,x'\in F`$. So $`r_{K\cap F}(u)=r_{L\cap F}(u)`$ for primitive $`u`$ with $`u/2\in F`$. Suppose the centre is the origin. Let $`v\in F`$ be a lattice point and let $`\Lambda`$ be the lattice of integer vectors parallel to $`F`$. The *height* $`h_F`$ is the largest integer dividing the image of $`v`$ in the free group $`\mathbb Z^n/\Lambda`$. The sums are $`u=2v+\lambda`$ with $`\lambda\in\Lambda`$. An odd prime dividing $`u`$ divides $`h_F`$, and $`2\mid u`$ if and only if $`\lambda\in2\Lambda`$. If $`h_F`$ is a power of two, the nonprimitive sums are therefore exactly those with $`\lambda\in2\Lambda`$. In coordinates on $`F`$ this is the hypothesis of Theorem 1 for $`X=K\cap F`$ and $`Y=L\cap F`$.

**Lemma 1 (edges).** Let $`X,Y\subset\mathbb Z`$ be sets of consecutive integers (possibly empty) with $`r_X(s)=r_Y(s)`$ for every odd $`s`$. Then $`X=Y`$ or $`|X|,|Y|\le1`$.

*Proof.* If $`X=[i,j]`$ with $`i<j`$, the least and greatest odd $`s`$ with $`r_X(s)\ne0`$ are $`2i+1`$ and $`2j-1`$. If $`|X|\le1`$ there are none. $`\square`$

If $`E`$ is an edge of $`\mathrm{conv}(X\cup Y)`$ and $`X\cap E\ne Y\cap E`$, each endpoint lies in $`X\cup Y`$, so one endpoint is all of $`X\cap E`$ and the other is all of $`Y\cap E`$. Call such an edge *alternating*. This proves the case $`\dim F=1`$ of Theorem 2, and Theorem 1 gives the case $`\dim F=2`$.

## 2. Proof of Theorem 1

Let $`E=\mathrm{conv}(X\cup Y)`$, a polygon. By Lemma 1 each edge is alternating or has all its lattice points in $`X\cap Y`$. If one edge alternates, its endpoints belong to one set each, so the neighbouring edges alternate, and so do all edges. If none does, all vertices of $`E`$ lie in $`X\cap Y`$ and $`X=Y`$. So every edge alternates.

**Rows.** Choose coordinates in which $`E`$ lies on one side of an edge. Write $`(x,j)`$ for the point with abscissa $`x`$ at depth $`j\ge0`$ below the edge, and $`X_j,Y_j`$ for the rows at depth $`j`$. They are intervals of integers, possibly empty. After a reflection and a translation

```math
X_0=\{0\},\qquad Y_0=\{k\},\qquad k\ge1.
```

I identify a set with its generating polynomial in $`x`$. The hypothesis says that

```math
\sum_{i+j=t}X_iX_j\quad\text{and}\quad\sum_{i+j=t}Y_iY_j \tag{3}
```

agree in all coefficients when $`t`$ is odd, and in the coefficients of odd powers when $`t`$ is even. For $`t=1`$ this gives $`Y_1=x^{-k}X_1`$. "By convexity of $`X`$" means that the lattice points of $`\mathrm{conv}(X)`$ belong to $`X`$.

### 2.1. At most one point next to the edge

Suppose $`|X_1|\le1`$. Let $`d\ge1`$ be the least positive depth with $`X_d\cup Y_d\ne\emptyset`$.

*Row $`d`$.* If $`d\ge2`$ and $`X_d`$ had two consecutive points, they would form with $`(0,0)`$ a triangle of area $`d/2>1/2`$. It would contain another lattice point, and by the choice of $`d`$ there is none. So $`|X_d|\le1`$, and likewise $`|Y_d|\le1`$. If $`p\in X_d`$, then $`\gcd(p,d)=1`$. If $`q\in Y_d`$, then $`\gcd(q-k,d)=1`$. Equation (3) for $`t=d`$ gives $`s\in X_d\iff s-k\in Y_d`$, for all $`s`$ if $`d`$ is odd and for odd $`s`$ if $`d`$ is even. In the second case $`p`$ and $`q+k`$ are odd anyway. So

```math
X_d=\{p\},\quad Y_d=\{p-k\},\quad \gcd(p,d)=\gcd(p-2k,d)=1.
```

If there are no further rows, $`X=\{(0,0),(p,d)\}`$ and $`Y=\{(k,0),(p-k,d)\}`$. This is the case $`N=2`$ with $`g_1=(k,0)`$ and $`g_2=(p-k,d)`$.

*The next row.* Suppose there are further points and let $`t>d`$ be the next depth with $`X_t\cup Y_t\neq\emptyset`$. If $`s\in X_t`$, the triangle $`(0,0),(p,d),(s,t)`$ has no lattice points besides its vertices, or it is degenerate. In the degenerate case $`(s,t)=2(p,d)`$, because $`(p,d)`$ is primitive and $`2(p,d)`$ then lies in $`X`$. So

```math
\delta:=sd-pt\in\{-1,0,1\},\ \text{ and }\ \delta=0\text{ only if }(s,t)=2(p,d).
```

For $`q\in Y_t`$ put $`s=q+k`$. Measured from $`(k,0)`$ the same argument gives $`\delta+2k(t-d)\in\{-1,0,1\}`$, with $`0`$ only if $`(q-k,t)=2(p-2k,d)`$.

In (3) for this $`t`$ the only products not involving row 0 are $`X_d^2`$ and $`Y_d^2`$ when $`t=2d`$, and these are even powers. So $`s\in X_t\iff s-k\in Y_t`$ for all $`s`$ if $`t`$ is odd, and for odd $`s`$ if $`t`$ is even.

- If $`s\in X_t`$ and $`s-k\in Y_t`$, then $`2k(t-d)\le2`$. So $`k=1`$, $`t=d+1`$ and $`\delta=-1`$.
- If only one of the two holds, then $`t`$ and $`s`$ are even. The corresponding determinant is even, so it is $`0`$. Thus $`t=2d`$, and the point is $`2p\in X_{2d}`$ or $`2p-3k\in Y_{2d}`$.

*The second possibility is impossible.* In (3) for $`t=3d`$ the only rows that contribute besides row $`0`$ are $`d`$ and $`2d`$. The exponents $`3p`$ and $`3p-4k`$ are odd if $`d`$ is even. Suppose $`2p\in X_{2d}`$. The coefficient of $`x^{3p}`$ is at least one on the side of $`X`$. The product $`Y_dY_{2d}`$ does not contain $`x^{3p}`$, since $`2p+k\notin Y_{2d}`$ by the two bullets. So $`3p-k\in Y_{3d}`$. The segment from $`(k,0)`$ to $`(3p-k,3d)`$ has abscissa $`p+k/3`$ at depth $`d`$. As $`p+k/3\ge(p-k)+1`$, convexity of $`Y`$ gives $`p-k+1\in Y_d`$, a contradiction. Suppose $`2p-3k\in Y_{2d}`$. The coefficient of $`x^{3p-4k}`$ is at least one on the side of $`Y`$, and $`2p-4k\notin X_{2d}`$ by the two bullets. So $`3p-4k\in X_{3d}`$. The segment from $`(0,0)`$ has abscissa $`p-4k/3\le p-1`$ at depth $`d`$, so $`p-1\in X_d`$, a contradiction.

*The first possibility is impossible.* Now $`k=1`$, $`X_{d+1}=\{s\}`$ and $`Y_{d+1}=\{s-1\}`$ with $`sd=p(d+1)-1`$. In (3) for $`t=2d+1`$ only the rows $`d,d+1`$ contribute besides row $`0`$, so

```math
X_{2d+1}+x^{p+s}=x\,Y_{2d+1}+x^{p+s-2}.
```

Hence $`p+s-1\in Y_{2d+1}`$. The segment from $`(1,0)`$ to $`(p+s-1,2d+1)`$ has abscissa

```math
1+\frac{(p+s-2)d}{2d+1}=1+\frac{p(2d+1)-1-2d}{2d+1}=p
```

at depth $`d`$. So $`p\in Y_d=\{p-1\}`$, a contradiction. This finishes the case $`|X_1|\le1`$.

### 2.2. At least two points next to the edge

Suppose $`|X_1|=\ell+1\ge2`$. A shear gives $`X_1=[0,\ell]`$ and $`Y_1=[-k,\ell-k]`$.

*$`k=1`$.* In (3) for $`t=2`$ take the exponent $`1-2k`$. It has coefficient $`2`$ in $`Y_1^2`$ and $`0`$ in $`X_1^2`$. So $`1-2k\in X_2`$. If $`k\ge2`$, convexity of $`X`$ with $`(0,0)`$ and $`(0,1)`$ puts $`-1`$ into $`X_1`$, a contradiction.

*Reflection.* The map $`\rho(x,j)=(1-x+j(\ell-2),\,j)`$ takes $`X_0,X_1`$ to $`Y_0,Y_1`$ and conversely. So $`(\rho Y,\rho X)`$ satisfies the same assumptions as $`(X,Y)`$. I call the resulting statements mirror statements.

*Row 2.* With $`k=1`$ the exponent $`-1`$ gives $`-1\in X_2`$ and $`-2\notin Y_2`$. Also $`-2\notin X_2`$, since otherwise $`-1\in X_1`$. With the mirror statements,

```math
X_2=[-1,\delta],\quad Y_2=[\gamma,2\ell-2],\quad \delta\le2\ell-2,\quad\gamma\ge-1.
```

The exponent $`1`$ in (3) for $`t=2`$ gives

```math
[1\in X_2]-[0\in Y_2]=-1,\ 0,\ 1\quad\text{for }\ell=1,\ \ell=2,\ \ell\ge3. \tag{4}
```

For $`t=3`$, (3) reads

```math
X_3-xY_3=X_1\,(x^{-1}Y_2-X_2). \tag{5}
```

All coefficients on the left are in $`\{-1,0,1\}`$.

*$`\gamma\le1`$ and $`\delta\ge2\ell-4`$.* Suppose $`\gamma\ge2`$. If $`\delta\ge0`$, the coefficient of $`x^0`$ on the right of (5) is $`-2`$, a contradiction. If $`\delta=-1`$, then (4) leaves only $`\ell=2`$ and $`\gamma=2`$. The right side of (5) is then $`x^3+x^2-1-x^{-1}`$, so $`3\in X_3`$. With $`2\in X_1`$ this gives $`2\in X_2`$, a contradiction. The bound on $`\delta`$ is the mirror statement.

*$`\ell\ge3`$ is impossible.* By (4), $`0\notin Y_2`$, so $`\gamma=1`$, and the mirror statement is $`\delta=2\ell-4`$. Then the right side of (5) is $`[2\ell-3,3\ell-3]-[-1,\ell-1]`$, and these intervals are disjoint. So $`3\ell-3\in X_3`$. With $`\ell\in X_1`$ this gives $`2\ell-2\in X_2`$, a contradiction.

**The case $`\ell=2`$.** Here $`X_1=[0,2]`$, $`Y_1=[-1,1]`$, $`X_2=[-1,\delta]`$ and $`Y_2=[\gamma,2]`$ with $`\gamma\in\{-1,0,1\}`$ and $`\delta\in\{0,1,2\}`$. By (4), $`\delta\ge1\iff\gamma\le0`$.

- $`(\gamma,\delta)=(1,0)`$. By (5), $`3\in X_3`$, so $`2\in X_2`$, a contradiction.
- $`(0,2)`$. By (5), $`X_3-xY_3=-[2,4]`$. If $`5\in xY_3`$, then $`5\in X_3`$ and $`3\in X_2`$, a contradiction. If the least element $`\sigma`$ of $`xY_3`$ were at most $`0`$, then $`-1\in Y_1`$ would give $`-1\in Y_2`$, a contradiction. So $`\sigma\in\{1,2\}`$. In (3) for $`t=4`$ consider the exponent $`3`$. The squares $`X_2^2`$ and $`Y_2^2`$ have the same coefficient $`2`$. For $`\sigma=2`$ we have $`X_3=\emptyset`$, $`Y_3=[1,3]`$ and $`[3\in X_4]-[2\in Y_4]=2`$, a contradiction. For $`\sigma=1`$ we have $`X_3=\{1\}`$, $`Y_3=[0,3]`$ and $`[3\in X_4]-[2\in Y_4]=2-1=1`$. So $`3\in X_4`$, and $`2\in X_2`$ gives $`2\in X_3`$, a contradiction.
- $`(-1,1)`$ is the mirror case of $`(0,2)`$.
- $`(-1,2)`$. By (5), $`X_3-xY_3=[-2,0]-[2,4]`$. So $`X_3=[-2,\tau]`$ and $`xY_3=[2-\tau,4]`$ with $`\tau\in\{0,1\}`$. Here $`X_2=Y_2`$. In (3) for $`t=4`$ and $`\tau=0`$ the exponent $`-1`$ gives $`[-1\in X_4]-[-2\in Y_4]=-2`$, a contradiction. For $`\tau=1`$ the exponent $`3`$ gives $`3\in X_4`$. With $`2\in X_2`$ this gives $`2\in X_3`$, a contradiction.
- $`(0,1)`$. By (5), $`X_3=xY_3`$. If $`X_3`$ had an element at least $`2`$, then $`2\in X_1`$ would give $`2\in X_2`$. If $`Y_3`$ had an element at most $`-1`$, then $`-1\in Y_1`$ would give $`-1\in Y_2`$. So $`X_3\subset\{1\}`$.
  - If $`X_3=Y_3=\emptyset`$, there are no further rows. A point at depth $`m\ge4`$ together with $`[-1,1]`$ at depth 2 gives a segment of length $`2(m-3)/(m-2)\ge1`$ at depth 3, which contains an integer. The same holds for $`Y`$. So depth 2 is an edge of $`E`$ with $`X_2\ne Y_2`$ and three points in each, which contradicts Lemma 1.
  - If $`X_3=\{1\}`$ and $`Y_3=\{0\}`$, suppose $`(q,m)\in X`$ with $`m\ge4`$. Joining it to $`(-1,2)`$ gives $`0\in X_3`$ unless $`q>m-3`$. Joining it to $`(2,1)`$ gives $`2\in X_3`$ unless $`q<2`$. Both together are impossible. The mirror argument applies to $`Y`$. So

    $`\displaystyle X=1+(1+x+x^2)w+(x^{-1}+1+x)w^2+xw^3,\quad Y=x+(x^{-1}+1+x)w+(1+x+x^2)w^2+w^3,`$

  where $`w`$ records the depth. Then $`X\pm Y=(1\pm x)(1\pm w)(1\pm xw)(1\pm x^{-1}w)`$. This is $`N=4`$.

**The case $`\ell=1`$.** Here $`X_1=[0,1]`$, $`Y_1=[-1,0]`$, $`X_2=[-1,\delta]`$ and $`Y_2=[\gamma,0]`$ with $`\gamma,\delta\in\{-1,0\}`$.

- $`(\gamma,\delta)=(0,0)`$. By (5), $`X_3-xY_3=-1-x`$. So $`-1\in Y_3`$, and $`-1\in Y_1`$ gives $`-1\in Y_2`$, a contradiction. The case $`(-1,-1)`$ is its mirror.
- $`(0,-1)`$. By (5), $`X_3=xY_3`$. If $`X_3`$ had an element at least $`-1`$, then $`1\in X_1`$ would give $`0\in X_2`$. If $`Y_3`$ had an element at most $`-1`$, then $`-1\in Y_1`$ would give $`-1\in Y_2`$. So $`X_3=Y_3=\emptyset`$. Suppose $`(q,m)\in X`$ with $`m\ge4`$. Joining it to $`(1,1)`$ gives $`0\in X_2`$ unless $`q\le1-m`$. Joining it to $`(0,0)`$ gives $`-1\in X_1`$ unless $`q>-m`$. So $`q=1-m`$, and the segment from $`(0,1)`$ contains $`(-2,3)`$, a contradiction. The mirror argument applies to $`Y`$. So

    $`\displaystyle X=1+(1+x)w+x^{-1}w^2,\quad Y=x+(x^{-1}+1)w+w^2,\quad X\pm Y=(1\pm x)(1\pm w)(1\pm x^{-1}w).`$

  This is $`N=3`$.
- $`(-1,0)`$. Here $`X_2=Y_2=[-1,0]`$. By (5), $`X_3=[-2,-1]`$ and $`Y_3=[-1,0]`$. For $`t=4`$ the products $`X_1X_3`$ and $`Y_1Y_3`$ agree, so $`s\in X_4\iff s-1\in Y_4`$ for odd $`s`$. An element of $`X_4`$ at least $`0`$ would give $`0\in X_3`$ (use $`0\in X_2`$), and one at most $`-4`$ would give $`-3\in X_3`$ (use $`(0,0)`$). An element of $`Y_4`$ at most $`-3`$ would give $`-2\in Y_3`$ (use $`-1\in Y_2`$), and one at least $`1`$ would give $`1\in Y_1`$ (use $`(1,0)`$). The odd exponents $`-3`$ and $`1`$ then give $`X_4,Y_4\subset\{-2,-1\}`$. Put $`a=[-2\in X_4]`$, $`b=[-1\in X_4]=[-2\in Y_4]`$ and $`c=[-1\in Y_4]`$. For $`t=5`$, (3) gives

    $`\displaystyle X_5-xY_5=(b-1)x^{-3}+(b+c-a-1)x^{-2}+(c-a-b+1)x^{-1}+(1-b).`$

  If $`b=0`$, then $`0\in X_5`$, and $`0\in X_2`$ gives $`0\in X_3`$, a contradiction. So $`b=1`$ and $`X_5-xY_5=(c-a)(x^{-2}+x^{-1})`$. If $`c>a`$, then $`-2\in X_5`$ and $`-2\in X_3`$ give $`a=1`$, a contradiction. If $`a>c`$, then $`-2\in Y_5`$ and $`0\in Y_3`$ give $`c=1`$, a contradiction. So $`a=c`$ and $`X_5=xY_5`$.
  - $`a=c=0`$. Then $`X_4=\{-1\}`$ and $`Y_4=\{-2\}`$. An element of $`X_5`$ at least $`0`$ would give $`0\in X_3`$, and one at most $`-2`$ would give $`-2\in X_4`$. An element of $`Y_5`$ at least $`-2`$ would give $`-1\in Y_4`$. So $`X_5\subset\{-1\}`$, $`xY_5`$ has only elements at most $`-2`$, and both are empty. Suppose $`(q,m)\in X`$ with $`m\ge6`$. Joining it to $`(-2,3)`$ gives $`-2\in X_4`$ unless $`q\ge-1`$. Joining it to $`(0,2)`$ gives $`0\in X_3`$ unless $`q\le-1`$. So $`q=-1`$, and $`-1\in X_4`$ gives $`-1\in X_5`$, a contradiction. Suppose $`(q,m)\in Y`$ with $`m\ge6`$. Joining it to $`(0,3)`$ gives $`-1\in Y_4`$ unless $`q\le-(m-2)`$. Joining it to $`(-1,2)`$ gives $`-2\in Y_3`$ unless $`q\ge-(m-2)`$. So $`q=-(m-2)`$, and the segment from $`(0,2)`$ contains $`(-3,5)`$, a contradiction. The resulting pair satisfies

    $`\displaystyle X\pm Y=(1\pm x)(1\pm w)(1\pm x^{-1}w)(1\pm x^{-1}w^2).`$

    With the basis $`e'=(-1,1)`$, $`f'=(0,1)`$ of the lattice, in coordinates $`(x,\text{depth})`$, the four vectors are $`f'-e'`$, $`f'`$, $`e'`$ and $`e'+f'`$. This is again $`N=4`$.
  - $`a=c=1`$. Then $`X_4=Y_4=[-2,-1]`$. An element of $`X_5`$ at least $`0`$ would give $`0\in X_3`$. An element of $`Y_5`$ at most $`-3`$ would give $`-2\in Y_3`$ (use $`-1\in Y_1`$). So $`X_5\subset\{-1\}`$. For $`t=6`$ the exponent $`-1`$ gives $`[-1\in X_6]+[-1\in X_5]=[-2\in Y_6]+1`$. If $`X_5=\emptyset`$, then $`-1\in X_6`$, and $`-1\in X_4`$ gives $`-1\in X_5`$, a contradiction. So $`X_5=\{-1\}`$ and $`Y_5=\{-2\}`$. For $`t=7`$ the coefficient of $`x^{-2}`$ gives

    $`\displaystyle [-2\in X_7]-[-3\in Y_7]=1+[-1\in Y_6]+[-2\in Y_6]-[-2\in X_6]-[-3\in X_6].`$

    An element of $`X_6`$ at most $`-2`$ would give $`-2\in X_5`$ (use $`-2\in X_4`$). So the last two terms vanish and $`-2\in X_7`$. With $`-2\in X_4`$ this gives $`-2\in X_5`$, a contradiction. $`\square`$

## 3. Proof of Theorem 3 and its corollary

**Conventions.** A finite set is identified with its generating polynomial in $`R=\mathbb Q[z_1^{\pm1},\dots,z_n^{\pm1}]`$. This is a unique factorization domain with units $`\kappa z^a`$. $`N(f)`$ is the Newton polytope of $`f`$, so $`N(fg)=N(f)+N(g)`$. For a linear functional $`w`$, $`f_w`$ is the part of $`f`$ on which $`w`$ is largest, so $`(fg)_w=f_wg_w`$. Given a face $`\tau`$ of a polytope, a *generic* $`w`$ for $`\tau`$ is a functional in the relative interior of the normal cone of $`\tau`$ that vanishes on a difference of two exponents of the polynomials in question only if this difference is parallel to $`\tau`$. For $`\varepsilon\in\{\pm1\}^n`$ put $`f^\varepsilon(z)=f(\varepsilon_1z_1,\dots,\varepsilon_nz_n)`$ and $`\varepsilon^x=\prod\varepsilon_i^{x_i}`$.

**Reduction.** Let $`K,L`$ be as in Theorem 3. By Section 1 we may translate $`L`$ so that both sets have the same centre $`c`$. The involution in Section 1 shows that (1) holds for every $`u\in\mathbb Z^n`$. If $`c\notin\mathbb Z^n`$ and $`x\in\mathbb Z^n`$, then $`u=2(x-c)`$ is not in $`2\mathbb Z^n`$, and by (1) $`x\in K\iff g_K(u)`$ is odd $`\iff x\in L`$. So $`K=L`$.

Let $`c`$ be integral, without loss of generality $`c=0`$. Then $`0\in K\cap L`$ and $`|K|=|L|`$ is odd. Suppose $`K\ne L`$. Put

```math
D=K-L,\qquad S=K+L,\qquad F=DS=K^2-L^2 .
```

By symmetry $`K^2=\sum_ug_K(u)z^u`$, so by hypothesis $`F`$ has only exponents in $`2\mathbb Z^n`$. Let $`E=\mathrm{conv}(K\cup L)`$. Its dimension is at least one.

**Step 1 (edges).** The sums of two points of an edge or a 2-face $`\Phi`$ of $`E`$ lie on the face $`2\Phi`$ of $`2E`$. So $`K\cap\Phi`$ and $`L\cap\Phi`$ have equally many representations of every vector outside $`2\mathbb Z^n`$. As in Section 2, Lemma 1 and the connectedness of the graph of $`E`$ show that every edge of $`E`$ alternates: one endpoint is its only point of $`K`$ and the other is its only point of $`L`$. Hence $`N(D)=E`$, and if $`w`$ is generic for an edge with primitive direction $`d`$ and lattice length $`k`$, then $`D_w`$ is $`1-t^k`$ up to a unit, where $`t=z^d`$. By Theorem 1, applied in the lattice plane of $`\Phi`$ with a lattice point of $`\Phi`$ as origin,

```math
\text{no 2-face of }E\text{ has two nonparallel edges of even lattice length.} \tag{7}
```

Indeed, for $`N=3,4`$ all edges have length one, and for $`N=2`$ the vector $`g_1+g_2`$ is primitive.

**Step 2 (sign vectors).** For every $`\varepsilon\in\{\pm1\}^n`$,

```math
D(\varepsilon)=0,\qquad S(\varepsilon)\ne0. \tag{8}
```

Since $`F`$ has even exponents, $`K(\varepsilon)^2-L(\varepsilon)^2=F(\varepsilon)=F(1)=|K|^2-|L|^2=0`$. So $`K(\varepsilon)=\pm L(\varepsilon)`$. Pairing $`x`$ with $`-x`$ gives $`K(\varepsilon)=1+2\sum\varepsilon^x`$ over one point $`x`$ from each antipodal pair, so $`K(\varepsilon)\equiv|K|\pmod 4`$. In the same way $`L(\varepsilon)\equiv|L|=|K|\pmod4`$. These numbers are odd, so the minus sign is impossible. Thus $`K(\varepsilon)=L(\varepsilon)\neq0`$.

**Step 3 (factors of $`D`$ that vanish at $`1`$).** Let $`f`$ be an irreducible factor of $`D`$ with $`f(1)=0`$. For each $`\varepsilon`$ the polynomial $`f^\varepsilon`$ is irreducible and divides $`D^\varepsilon S^\varepsilon=F^\varepsilon=F=DS`$. If it divided $`S`$, then $`S(\varepsilon)`$ would be a multiple of $`f^\varepsilon(\varepsilon)=f(1)=0`$, against (8). So $`f^\varepsilon`$ divides $`D`$ for every $`\varepsilon`$.

Since $`f(1)=0`$, $`f`$ is not a unit times a monomial, so $`N(f)`$ has an edge. Let $`d`$ be the primitive direction of an edge of $`N(f)`$ and let $`w`$ be generic for it. As $`N(f)`$ is a summand of $`N(D)=E`$, the face $`E_w`$ is an edge of $`E`$ parallel to $`d`$. Let $`k`$ be its lattice length. I claim that

```math
k\text{ is even.} \tag{9}
```

Up to units, $`f_w`$ is a nonconstant polynomial $`\varphi(t)`$ in $`t=z^d`$ which divides $`1-t^k`$. Choose $`\varepsilon`$ with $`\varepsilon^d=-1`$. Then $`(f^\varepsilon)_w`$ is $`\varphi(-t)`$ up to a unit. If $`f^\varepsilon`$ and $`f`$ are associated, the roots of $`\varphi`$ are closed under $`\zeta\mapsto-\zeta`$. If they are not associated, $`ff^\varepsilon`$ divides $`D`$ and $`\varphi(t)\varphi(-t)`$ divides $`1-t^k`$. In both cases there is a $`\zeta`$ with $`\zeta^k=(-\zeta)^k=1`$, so $`k`$ is even.

**Step 4 (there is only one such factor).** Suppose $`\dim N(f)\ge2`$. Let $`w'`$ be generic for a 2-face $`\tau`$ of $`N(f)`$ (possibly $`N(f)`$ itself). Then $`E_{w'}`$ is a 2-face of $`E`$, or $`E`$ itself if $`\dim E=2`$, and $`\tau`$ is a summand of it. For two nonparallel edges of $`\tau`$, small generic perturbations of $`w'`$ select these edges of $`\tau`$ and edges of $`E_{w'}`$ parallel to them. By (9) both have even length, against (7).

So $`N(f)`$ is a segment, and up to a unit $`f`$ is an irreducible polynomial in $`z^d`$ that vanishes at $`1`$. Hence $`f=1-z^d`$ up to a unit. If $`1-z^{d'}`$ with $`d'\neq\pm d`$ primitive were another factor of $`D`$, then $`[0,d]+[0,d']`$ would be a summand of $`E`$. For $`w'`$ generic for this parallelogram, $`E_{w'}`$ is two-dimensional and has edges parallel to $`d`$ and $`d'`$. Both have even length by (9), against (7). Finally $`(1-z^d)^2`$ does not divide $`D`$, since $`D_w=1-t^k`$ has no multiple factor. By (8), $`D(1)=0`$, so there is at least one such factor. Therefore

```math
D=(1-z^d)\,G,\qquad G(1)\ne0 .
```

**Step 5 (symmetry).** Both $`K`$ and $`L`$ are symmetric about the origin, so $`D(z^{-1})=D(z)`$. Since $`1-z^{-d}=-z^{-d}(1-z^d)`$, this gives $`G(z^{-1})=-z^{d}G(z)`$. At $`z=1`$ this says $`G(1)=-G(1)`$, so $`G(1)=0`$, a contradiction. Hence $`K=L`$. $`\square`$

**Proof of the corollary.** Equal projection counts give $`|A|=|B|`$ and $`g_A(u)=g_B(u)`$ for primitive $`u`$. Let $`u\notin2\mathbb Z^n`$ be nonprimitive. Then $`u=qv`$ with $`v\in\mathbb Z^n`$ and an odd $`q\ge3`$. If $`x`$ and $`x+u`$ belong to $`A`$, so do the four collinear points $`x,x+v,x+2v,x+3v`$. So $`g_A(u)=0`$, and likewise $`g_B(u)=0`$. Theorem 3 applies. $`\square`$

## 4. Proof of Theorem 4

Let $`m=n-1`$. By Section 1 we may assume that $`A`$ and $`B`$ have the same centre $`c`$, and we may take $`\ell`$ to be the last coordinate. Each set is symmetric under $`x\mapsto2c-x`$, so its levels are symmetric about $`\ell(c)`$. Use centred coordinates and write $`A_i,B_i`$ for the layers at height $`i`$ relative to $`c`$, as polynomials in the first $`m`$ coordinates. All $`u`$ with $`\ell(u)=1`$ are primitive.

**Two levels.** If $`\ell(c)`$ is not an integer, only the heights $`\pm\frac12`$ occur. By (2) for $`\ell(u)=1`$, $`A_{1/2}^2=B_{1/2}^2`$. The coefficients are nonnegative, so $`A_{1/2}=B_{1/2}`$, and $`A=B`$ by symmetry.

**Three levels.** Let $`\ell(c)`$ be an integer. The heights are $`-1,0,1`$. Put $`P=A_0`$, $`Q=A_1`$, $`P'=B_0`$, $`Q'=B_1`$. By full dimension $`Q`$ and $`Q'`$ are nonempty. By (2) for $`\ell(u)=1`$,

```math
PQ=P'Q'. \tag{10}
```

If $`Q=Q'`$, then $`P=P'`$ and $`A=B`$. Suppose $`Q\neq Q'`$.

*The centre is not integral.* For a lattice point $`x`$ at height $`1`$ the vector $`2(x-c)=(u',2)`$ has $`u'\notin2\mathbb Z^m`$. So it is primitive, and by (1) it determines whether $`x`$ lies in $`A`$. The same holds for $`B`$. Hence $`Q=Q'`$, a contradiction.

*The centre is integral.* Take $`c=0`$. The vectors $`u`$ with $`\ell(u)=2`$ are nonprimitive exactly when their first $`m`$ coordinates are all even. So (2) says that $`Q`$ and $`Q'`$ have equally many representations of every sum outside $`2\mathbb Z^m`$. As in Step 1 of Section 3, $`E=\mathrm{conv}(Q\cup Q')`$ has dimension at least one and all its edges alternate.

*$`Q`$ and $`Q'`$ are coprime.* Let $`H`$ be a common factor and suppose that $`N(H)`$ has an edge. Let $`w`$ be generic for it. Then $`N(Q)_w`$ and $`N(Q')_w`$ are parallel segments of positive length. So $`E_w`$ is an edge of $`E`$ that contains at least two points of $`Q`$ or at least two points of $`Q'`$, and it does not alternate. This is a contradiction, so $`H`$ is a unit.

*Both are symmetric about one lattice point.* Write $`f^*(z)=f(z^{-1})`$. The layers $`P`$ and $`P'`$ are symmetric about the origin, so (10) also gives $`PQ^*=P'Q'^*`$. With (10) this yields $`Q\,Q'^*=Q'\,Q^*`$. As $`Q`$ and $`Q'`$ are coprime, $`Q`$ divides $`Q^*`$, and since $`N(Q^*)=-N(Q)`$ the quotient is a unit. The coefficients are nonnegative with the same sum, so $`Q^*=z^{-a}Q`$ for some $`a\in\mathbb Z^m`$, and then $`Q'^*=z^{-a}Q'`$. So $`Q`$ and $`Q'`$ are symmetric about $`a/2`$.

By (10) and coprimality, $`P=Q'T`$ and $`P'=QT`$ with $`T\in R`$. As $`Q'`$ has coefficients $`0`$ and $`1`$, $`T`$ has integer coefficients by Gauss's lemma. The set $`P`$ is symmetric and contains the origin, so $`|P|=|Q'|\,T(1)`$ is odd. In the same way $`|P'|=|Q|\,T(1)`$ is odd. So $`|Q|`$, $`|Q'|`$ and $`T(1)`$ are odd. A finite set of odd size that is symmetric about $`a/2`$ contains $`a/2`$, so $`a/2\in\mathbb Z^m`$.

*Conclusion.* From $`|A|=|B|`$ we get $`|Q'|T(1)+2|Q|=|Q|T(1)+2|Q'|`$, that is, $`(|Q'|-|Q|)(T(1)-2)=0`$. As $`T(1)`$ is odd, $`|Q|=|Q'|`$. For $`u\in\mathbb Z^m\setminus2\mathbb Z^m`$ the vector $`u+a`$ is not in $`2\mathbb Z^m`$, and by symmetry about $`a/2`$ the number of representations of $`u+a`$ in $`Q`$ is $`g_Q(u)`$. The same holds for $`Q'`$. So $`g_Q(u)=g_{Q'}(u)`$ for all these $`u`$, and Theorem 3 in $`\mathbb Z^m`$ says that $`Q'`$ is a translate of $`Q`$. Both have centre $`a/2`$, so $`Q=Q'`$, a contradiction. $`\square`$

## 5. What remains

- Problem 5.3 is open. By Theorem 3, two sets that answer it negatively must have different covariograms at some odd multiple $`qv`$, $`q\ge3`$, of a lattice vector $`v`$. In the plane this happens for the known 11-point sets, for example at multiples of 3.
- Theorem 4 uses that the only nonprimitive sums in the top layer are the even ones. At heights divisible by an odd prime there are further exceptional pairs. An example is $`X=\{(0,0),(1,0),(2,0),(0,1)\}`$ and $`Y=\{(0,0),(1,0),(2,0),(1,1)\}`$ in a plane at height 3, with the origin of the plane coordinates congruent to $`(0,1)`$ modulo 3. These come from a finite search and are not classified here. The argument in Step 3 uses that $`F`$ is invariant under all sign changes, and there is no such invariance for the full set of nonprimitive vectors.
- The pairs in Theorem 1 are an obstruction to recovering an exposed face from the counts on that face alone.

## 6. Checks and sources

- `check_thm1.py` compares all 349,895 convex lattice subsets of a $`6\times6`$ grid, including the empty set. The pairs that satisfy the hypothesis of Theorem 1 are 1,311 of type $`N=2`$, 64 of type $`N=3`$ and 33 of type $`N=4`$, and there are no others. The script also checks the converse for $`N=3,4`$ and the example at height 3.
- `check_even.py` checks Theorem 3 for all origin-symmetric convex lattice sets in the boxes $`[-3,3]\times[-2,2]`$ (523 sets), $`[-1,1]^3`$ (1,687 sets) and $`[-2,2]\times[-1,1]^2`$ (32,695 sets). There is no coincidence. With primitive vectors only, the same code finds the known 11-point sets in the plane.
- These are finite checks and not part of the proofs.
- The planar problem ($`n=2`$) is settled by Liu and Zhang, https://arxiv.org/abs/2612.38112 (23 December 2026). Their Section 2 treats three rows in the plane, which is the case $`n=2`$, integral centre, of Theorem 4.
- Ryabogin, Yaskin and Zhang, https://doi.org/10.1007/s00454-016-9823-1 , prove uniqueness in $`\mathbb Z^3`$ from the numbers of boundary points of the projected hulls, which is different data.
- Large dilates of a fixed polytope: https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/discrete-geometry-and-tilings/s1195-gardner-gronchi-zong-discrete-projection/PROOF.md (17 December 2026).
- Forward citations of the 2005 paper from OpenCitations and Semantic Scholar were read by title, and the closest ones by abstract, on 27 December 2026. None treats full projection counts for $`n\ge3`$. Two sources could not be read: N. Zhang's thesis, https://doi.org/10.7939/R38G8FX53 , and the full text of Chu and Si, https://doi.org/10.1007/s41980-024-00876-x .
