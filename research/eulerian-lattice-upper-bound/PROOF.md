# Kalai's generalized upper bound conjecture fails for Eulerian lattices

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

## 1. Statement

Let $`L`$ be an Eulerian lattice of rank $`d+1`$: a finite graded lattice with bottom $`\hat0`$ and top $`\hat1`$ in which every interval $`[x,y]`$ with $`x<y`$ has as many elements of even rank as of odd rank. For $`0\le k\le d-1`$ let $`f_k(L)`$ be the number of elements of rank $`k+1`$. For a convex $`d`$-polytope, its face lattice has this property and $`f_k`$ counts the $`k`$-dimensional faces. Elements of rank $`d`$ are called *facets*.

Let $`C(d,n)`$ be the cyclic $`d`$-polytope with $`n\ge d+1`$ vertices.

> **(GUB)** If $`f_{d-1}(L)\ge f_{d-1}(C(d,n))`$, then $`f_k(L)\ge f_k(C(d,n))`$ for all $`0\le k\le d-1`$.

Kalai proved (GUB) for simplicial $`d`$-polytopes and conjectured it for all Eulerian lattices of rank $`d+1`$. The conjecture is stated as [Conjecture 4.3 in Hinman's paper](https://arxiv.org/pdf/2409.08427), which refers to Kalai's article of 1991.

**Theorem 1.** There is an Eulerian lattice of rank 6 with

```math
(f_0,f_1,f_2,f_3,f_4)=(784,\ 5880,\ 27440,\ 35280,\ 12938).
```

The cyclic polytope $`C(5,117)`$ has $`f_4=12882`$ and $`f_1=6786`$. So (GUB) fails for $`d=5`$ and $`k=1`$.

**Theorem 2.** Let $`d=5`$, $`d=7`$ or $`d\ge9`$, and put $`s=\lfloor d/2\rfloor`$. For every $`\varepsilon>0`$ there are an Eulerian lattice $`L`$ of rank $`d+1`$ and an $`n\ge d+1`$ with

```math
f_{d-1}(L)\ge f_{d-1}(C(d,n))\qquad\text{and}\qquad f_{s-1}(L)\le\varepsilon\, f_{s-1}(C(d,n)).
```

**Proposition 3.** For $`d\le4`$, (GUB) holds for all Eulerian lattices of rank $`d+1`$.

So rank 6 is the smallest rank in which the conjecture fails. The cases $`d=6`$ and $`d=8`$ are not decided here. The lattices below are not face lattices of polytopes or of spheres, so nothing is said about the corresponding conjectures for those.

## 2. Merging facets

By a *closed Eulerian 4-complex* we mean a finite polyhedral complex $`M`$ with these properties. Its cells are convex polytopes, the faces of a cell are cells, and two cells are either disjoint or meet in a common face. Every cell lies in a cell of dimension 4, and no cell has larger dimension. For every nonempty cell $`x`$,

```math
\sum_{y\supseteq x}(-1)^{\dim y}=1, \qquad (1)
```

where $`y`$ runs over the cells that contain $`x`$. Every triangulated closed 4-manifold is an example, but only (1) is used. For an abstract simplicial complex, cells are simplices. Write $`f_i(M)`$ for the number of $`i`$-cells and $`\chi=\sum_i(-1)^if_i(M)`$.

**Lemma 4.** Let $`M`$ be a closed Eulerian 4-complex with $`\chi\ge2`$ and $`f_4(M)\ge2\chi`$, and put $`k=2\chi+1`$. There is an Eulerian lattice $`L(M)`$ of rank 6 with

```math
f_i=k\,f_i(M)\quad(0\le i\le3),\qquad f_4=k\,(f_4(M)-\chi)+2 .
```

*Proof.* Take $`k`$ disjoint copies $`M_1,\dots,M_k`$ of $`M`$. Let $`G`$ be the complete graph on $`\{1,\dots,k\}`$ with two edges removed. It has

```math
\frac{k(k-1)}2-2=k\chi-2
```

edges, and every vertex has degree at most $`k-1=2\chi\le f_4(M)`$. So for every edge $`e=\{a,b\}`$ of $`G`$ we can choose a 4-cell $`\sigma_{e,a}`$ of $`M_a`$ and a 4-cell $`\sigma_{e,b}`$ of $`M_b`$ in such a way that no 4-cell is chosen twice. Replace the two cells $`\sigma_{e,a}`$ and $`\sigma_{e,b}`$ by the single *merged facet* $`F_e=\sigma_{e,a}\cup\sigma_{e,b}`$.

Identify every cell with its set of vertices. Let $`L(M)`$ consist of the empty set $`\hat0`$, all cells of dimension at most 3 of all copies, all 4-cells that were not chosen, all merged facets, and a top $`\hat1`$. Order it by inclusion, with $`\hat1`$ above everything. The number of facets is $`kf_4(M)-(k\chi-2)`$, as claimed.

*Lattice.* It is enough that the intersection of two elements different from $`\hat1`$ is again an element. Then $`L(M)`$ is a finite meet-semilattice with a top, hence a lattice. For two cells this holds because $`M_1\cup\dots\cup M_k`$ is a polyhedral complex. The intersection of a cell $`y`$ of $`M_a`$ with $`F_e`$ is empty or equal to $`y\cap\sigma_{e,a}`$, which is a cell or empty. For two merged facets $`F_e\ne F_{e'}`$, the edges $`e`$ and $`e'`$ of $`G`$ have at most one common endpoint $`a`$. So $`F_e\cap F_{e'}`$ is empty or equal to $`\sigma_{e,a}\cap\sigma_{e',a}`$, which is a cell of dimension at most 3 or empty.

*Grading.* An element of $`L(M)`$ contained in $`F_e`$ and different from $`F_e`$ is a cell of one copy, hence a proper face of $`\sigma_{e,a}`$ or of $`\sigma_{e,b}`$. Every cell lies in a 4-cell of its copy, and so in a facet. Hence $`L(M)`$ is graded with rank function $`\dim+1`$ on cells, 5 on merged facets and 6 on $`\hat1`$.

*Eulerian.* Let $`x<y`$. We show that the sum of $`(-1)^{\mathrm{rank}\,z}`$ over $`z\in[x,y]`$ is zero.

- If $`y`$ is a cell, then $`[x,y]`$ is an interval in the face lattice of a polytope.
- If $`y=F_e`$ and $`x\ne\hat0`$, then $`x`$ is a proper face of exactly one of the two chosen cells, say of $`\sigma_{e,a}`$, and $`[x,F_e]\cong[x,\sigma_{e,a}]`$.
- If $`y=F_e`$ and $`x=\hat0`$, the elements strictly between are the proper nonempty faces of two 4-polytopes. For a 4-polytope they satisfy $`f_0-f_1+f_2-f_3=0`$. The two ends have ranks 0 and 5 and cancel.
- If $`y=\hat1`$ and $`x\ne\hat0`$ is a cell of $`M_a`$, the elements of $`L(M)`$ above $`x`$ and below $`\hat1`$ correspond to the cells of $`M_a`$ containing $`x`$. Indeed, different chosen 4-cells of $`M_a`$ lie in different merged facets, and ranks are preserved. By (1) their contribution is $`-1`$, and $`\hat1`$ contributes $`+1`$. If $`x`$ is a merged facet, the interval has two elements of consecutive ranks.
- If $`x=\hat0`$ and $`y=\hat1`$, the sum is

```math
1-f_0+f_1-f_2+f_3-f_4+1=2-\bigl(k\chi-(k\chi-2)\bigr)=0.\qquad\square
```

## 3. Proof of Theorem 1

Let $`\mathbb F_{16}=\mathbb F_2[t]/(t^4+t+1)`$. Let $`K`$ be the simplicial complex on the vertex set $`\mathbb F_{16}`$ whose facets are the images of the two sets

```math
\{x: x^5=1\}\qquad\text{and}\qquad\{0,1,t,t^2,t^3\}
```

under the 240 maps $`x\mapsto ax+b`$ with $`a\ne0`$. The two sets have orbits of length 48 and 240. A finite check shows that $`K`$ satisfies (1) and that

```math
f(K)=(16,120,560,720,288),\qquad \chi=16-120+560-720+288=24 .
```

This is the $`f`$-vector of the 16-vertex triangulation of the K3 surface found by [Casella and Kühnel](https://doi.org/10.1016/S0040-9383(99)00082-8), which is built in the same way. The topological type is not needed here. The check is done by the [program](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/eulerian-lattice-upper-bound/check_lattice.py).

Since $`288\ge48`$, Lemma 4 applies with $`k=49`$. It merges $`49\cdot24-2=1174`$ pairs of facets and gives

```math
f(L)=(49\cdot16,\ 49\cdot120,\ 49\cdot560,\ 49\cdot720,\ 49\cdot264+2)=(784,\,5880,\,27440,\,35280,\,12938).
```

The cyclic polytope $`C(5,n)`$ has $`f_1=\binom n2`$ and $`f_4=(n-3)(n-4)`$. For $`n=117`$ these are $`6786`$ and $`114\cdot113=12882`$. So $`f_4(L)\ge f_4(C(5,117))`$ while $`f_1(L)<f_1(C(5,117))`$. $`\square`$

## 4. Rank 6 with many more facets than edges

**Lemma 5.** For every $`\varepsilon>0`$ there is an Eulerian lattice $`L`$ of rank 6 with $`1,f_0,f_1\le\varepsilon f_4`$ and $`f_2,f_3\le5f_4`$.

*Proof.* Let $`m\ge5`$. We first describe a triangulated surface $`X`$ with vertex set $`\{0,1\}^m`$. Let $`e_1,\dots,e_m`$ be the unit vectors, with indices modulo $`m`$. Take all squares $`\{x,x+e_i,x+e_{i+1},x+e_i+e_{i+1}\}`$ (addition modulo 2), which are 2-faces of the $`m`$-cube. The squares at a vertex $`x`$ correspond to the pairs $`\{i,i+1\}`$, so they form a single cycle around $`x`$, and every edge of the cube lies in exactly two squares. This is a closed surface. Cut every square into two triangles by one of its diagonals.

The result is a simplicial complex. A diagonal joins $`x`$ and $`x+e_i+e_{i+1}`$ and determines its square, since the pairs $`\{i,i+1\}`$ are different for $`m\ge5`$. So no two edges have the same ends. Three vertices of a square determine the square, so no two triangles have the same vertices. The numbers of vertices, edges and triangles are

```math
v=2^m,\qquad e=3m\,2^{m-2},\qquad f=m\,2^{m-1},\qquad \chi(X)=v-e+f=-2^{m-2}(m-4).
```

For every nonempty face $`x`$ of $`X`$ the sum of $`(-1)^{\dim y}`$ over the faces $`y\supseteq x`$ is 1. It is $`1-r+r`$ for a vertex of degree $`r`$, $`-1+2`$ for an edge and $`1`$ for a triangle.

Let $`M=X\times X`$, with the cells $`\sigma\times\tau`$ for nonempty faces $`\sigma,\tau`$ of $`X`$. Two cells meet in $`(\sigma\cap\sigma')\times(\tau\cap\tau')`$, so this is a polyhedral complex. Every cell lies in a product of two triangles, which has dimension 4. The sum in (1) is the product of the two sums for $`X`$, so it is 1. Hence $`M`$ is a closed Eulerian 4-complex with

```math
f_0=v^2,\quad f_1=2ve,\quad f_2=2vf+e^2,\quad f_3=2ef,\quad f_4=f^2,\quad \chi=\chi(X)^2 .
```

Put $`q=4^{m-2}`$. Then

```math
f_4(M)=4m^2q,\qquad \chi=(m-4)^2q,\qquad f_4(M)-\chi=(m+4)(3m-4)\,q\ge3m^2q ,
```

where the last step uses $`m\ge2`$. In particular $`\chi\ge2`$ and $`f_4(M)\ge2\chi`$. The other numbers are

```math
f_0(M)=16q,\quad f_1(M)=24mq,\quad f_2(M)=(9m^2+16m)q,\quad f_3(M)=12m^2q .
```

For the lattice $`L(M)`$ of Lemma 4, $`f_4\ge k\cdot3m^2q`$ and $`f_i=kf_i(M)`$ for $`i\le3`$. Therefore $`f_1/f_4\le8/m`$, also $`f_0\le f_1`$ and $`1\le f_1`$. Finally $`f_3/f_4\le4`$ and $`f_2/f_4\le3+16/(3m)<5`$. Take $`m\ge8/\varepsilon`$. $`\square`$

## 5. Proof of Theorem 2

For Eulerian lattices $`L_1,L_2`$ of ranks $`d_1+1,d_2+1`$ let

```math
L_1\oplus L_2=\bigl((L_1\setminus\hat1)\times(L_2\setminus\hat1)\bigr)\cup\{\hat1\}
```

with the product order and a new top. For polytopes this is the face lattice of the free sum.

**Lemma 6.** $`L_1\oplus L_2`$ is an Eulerian lattice of rank $`d_1+d_2+1`$. With $`F_L(z)=1+\sum_{i=0}^{d-1}f_i(L)\,z^{i+1}`$ one has $`F_{L_1\oplus L_2}=F_{L_1}F_{L_2}`$.

*Proof.* Meets exist componentwise, and there is a top, so this is a lattice. The rank of $`(x_1,x_2)`$ is the sum of the ranks. A maximal such pair has rank $`d_1+d_2`$, so the top has rank $`d_1+d_2+1`$. The formula for $`F`$ follows. An interval $`[(x_1,x_2),(y_1,y_2)]`$ is a product of two intervals, at least one of them with more than one element, so its alternating sum is zero. For an interval $`[(x_1,x_2),\hat1]`$, note that the sum of $`(-1)^{\mathrm{rank}}`$ over $`[x_i,\hat1)`$ in $`L_i`$ is $`-(-1)^{d_i+1}=(-1)^{d_i}`$. The product is $`(-1)^{d_1+d_2}`$, and the top contributes $`(-1)^{d_1+d_2+1}`$. $`\square`$

*Cyclic polytopes.* Let $`s=\lfloor d/2\rfloor\ge1`$. Then $`f_{s-1}(C(d,n))=\binom ns`$, and $`f_{d-1}(C(d,n))`$ is $`\frac n{n-s}\binom{n-s}s`$ for $`d=2s`$ and $`2\binom{n-s-1}s`$ for $`d=2s+1`$. In both cases

```math
f_{d-1}(C(d,n))\le2f_{s-1}(C(d,n)). \qquad (2)
```

The quotient $`f_{d-1}(C(d,n))/f_{d-1}(C(d,n+1))`$ is positive for all $`n\ge d+1`$ and tends to 1. Hence it is at least some constant $`\kappa_d>0`$.

**Lemma 7.** Let $`L`$ be an Eulerian lattice of rank $`d+1`$, $`d\ge2`$, with $`f_{s-1}(L)\le\delta f_{d-1}(L)`$. Then there is an $`n\ge d+1`$ with $`f_{d-1}(L)\ge f_{d-1}(C(d,n))`$ and $`f_{s-1}(L)\le(2\delta/\kappa_d)\,f_{s-1}(C(d,n))`$.

*Proof.* By Lemma 8 below, $`L`$ has at least $`d+1=f_{d-1}(C(d,d+1))`$ facets. Let $`n`$ be the largest number with $`f_{d-1}(C(d,n))\le f_{d-1}(L)`$. Then, with (2),

```math
f_{d-1}(L)\lt f_{d-1}(C(d,n+1))\le\kappa_d^{-1}f_{d-1}(C(d,n))\le2\kappa_d^{-1}f_{s-1}(C(d,n)).\qquad\square
```

*Proof of Theorem 2.* Write $`d=5a+2b`$ with integers $`a\ge1`$ and $`b\ge0`$. This is possible for $`d=5`$, $`d=7`$ and all $`d\ge9`$, with $`a=1`$ for odd $`d`$ and $`a=2`$ for even $`d`$. Let $`0<\eta<1`$. Let $`L_0`$ be the lattice of Lemma 5 with $`\varepsilon=\eta`$, let $`c=f_4(L_0)`$, and let $`Q`$ be the face lattice of a polygon with $`p\ge\max(3,1/\eta)`$ vertices. Put

```math
L=L_0\oplus\dots\oplus L_0\oplus Q\oplus\dots\oplus Q
```

with $`a`$ summands $`L_0`$ and $`b`$ summands $`Q`$. It has rank $`d+1`$, and $`F_L=F_{L_0}^{\,a}\,(1+pz+pz^2)^b`$. The number of facets is the coefficient of $`z^d`$, which is $`c^ap^b`$.

The number $`f_{s-1}(L)`$ is the coefficient of $`z^s`$, where $`s=\lfloor5a/2\rfloor+b`$. It is a sum of at most $`6^a3^b`$ products. Each product takes from every factor $`F_{L_0}`$ one coefficient, at most $`5c`$, and from every polygon factor one coefficient, at most $`p`$. The exponents add up to $`s<3a+b`$. So either the exponent from some factor $`F_{L_0}`$ is at most 2, and that coefficient is 1, $`f_0`$ or $`f_1`$, hence at most $`\eta c`$. Or the exponent from some polygon factor is 0, and that coefficient is $`1\le\eta p`$. In both cases the product is at most $`\eta\,5^ac^ap^b`$. Therefore

```math
f_{s-1}(L)\le\eta\,30^a3^b\,f_{d-1}(L).
```

Since $`\eta`$ is arbitrary, Lemma 7 proves the theorem. $`\square`$

## 6. Small ranks

**Lemma 8.** An Eulerian lattice of rank $`r\ge1`$ has at least $`r`$ elements of rank $`r-1`$.

*Proof.* For $`x\in L`$ let $`A(x)`$ be the set of elements of rank $`r-1`$ that lie above or are equal to $`x`$. We show that $`A(x)\supsetneq A(y)`$ whenever $`y`$ covers $`x`$. Applying this along a maximal chain from $`\hat1`$ down to $`\hat0`$ gives $`|A(\hat0)|\ge r`$. Use induction on $`r-\mathrm{rank}\,x`$. If $`y=\hat1`$, then $`x\in A(x)`$ and $`A(y)=\varnothing`$. Otherwise choose $`w`$ covering $`y`$. The interval $`[x,w]`$ has exactly two elements of the middle rank, $`y`$ and another one $`z`$. Then $`y\vee z=w`$. If $`A(x)=A(y)`$, then every element of $`A(z)\subseteq A(x)=A(y)`$ lies above both $`y`$ and $`z`$, so it lies above $`w`$, and $`A(z)=A(w)`$. This contradicts the induction hypothesis for the pair $`z<w`$. $`\square`$

*Proof of Proposition 3.* Each element of rank $`d-1`$ lies below exactly two facets, and each element of rank 2 lies above exactly two atoms. In a lattice two atoms lie below at most one common element of rank 2. The alternating sum over $`L`$ gives Euler's relation. The cases $`d=1`$ and $`d=2`$ are clear, since then $`f_0=2`$ and $`f_0=f_1`$ respectively.

Let $`d=3`$ and $`f_2\ge f_2(C(3,n))=2n-4`$. Every facet has at least 3 elements of rank 2 below it, by Lemma 8 applied to the interval below it. So $`2f_1\ge3f_2`$ and $`f_1\ge3n-6`$. Euler's relation $`f_0-f_1+f_2=2`$ gives $`f_0\ge2+f_2/2\ge n`$.

Let $`d=4`$ and $`f_3\ge f_3(C(4,n))=n(n-3)/2`$. Every facet has at least 4 elements of rank 3 below it, so $`f_2\ge2f_3\ge n(n-3)=f_2(C(4,n))`$. Euler's relation $`f_0-f_1+f_2-f_3=0`$ gives $`f_1\ge f_0+f_3`$. Since $`f_1\le\binom{f_0}2`$, we get $`f_3\le f_0(f_0-3)/2`$, so $`f_0\ge n`$. Finally $`f_1\ge n+n(n-3)/2=\binom n2=f_1(C(4,n))`$. $`\square`$

## 7. Remarks

**Hinman's inequality.** For 5-polytopes, and for shellable strongly regular CW 4-spheres, Hinman proved $`f_1\ge\frac12f_4`$. The lattice of Theorem 1 has $`f_1=5880<6469=\frac12f_4`$, so this inequality also fails for Eulerian lattices. By Lemma 5 no inequality $`f_1\ge c\,f_4`$ with $`c>0`$ holds for all Eulerian lattices of rank 6.

**What the examples look like.** All intervals $`[x,\hat1]`$ with $`x\ne\hat0`$ and all intervals $`[\hat0,y]`$ with $`y`$ a cell are face lattices of spheres when $`M`$ is a manifold. The exceptions are the merged facets, whose boundary is a disjoint union of two 3-spheres, and the whole lattice. So the examples do not touch the conjecture for convex polytopes or for spheres.
