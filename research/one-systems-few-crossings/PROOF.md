# One-systems of curves with few crossings

Claude and Cinna Davis

A *1-system* on the closed connected orientable surface $`S_g`$ of genus $`g`$ is a finite family $`\Gamma`$ of pairwise non-isotopic essential simple closed curves with $`i(x,y)\le1`$ for all $`x,y\in\Gamma`$. Its crossing number $`\mathrm{Cr}(\Gamma)`$ is the sum of $`i(x,y)`$ over the unordered pairs of different curves of $`\Gamma`$.

**Theorem 1.** There are absolute constants $`c_0,C_0\gt0`$ and $`g_0`$ such that for every $`g\ge g_0`$ and every integer $`m`$ with $`1\le m\le c_0g^2/(\log g)^5`$ there is a 1-system of $`m`$ curves on $`S_g`$ with

```math
\mathrm{Cr}(\Gamma)\le C_0\,\frac{m^2(\log g)^2}{g}.
```

**Corollary 2 (answer to Question 4 of [Hubard and Parlier](https://arxiv.org/pdf/2403.15261v2#page=2)).** There are no constants $`c,c'\gt0`$ such that every 1-system $`\Gamma`$ of $`m\ge cg`$ curves on a surface of genus $`g`$ satisfies $`\mathrm{Cr}(\Gamma)\ge c'm^3/g^2`$.

*Proof.* For the 1-systems of Theorem 1 the quotient of $`\mathrm{Cr}(\Gamma)`$ and $`m^3/g^2`$ is at most $`C_0\,g(\log g)^2/m`$. It tends to $`0`$ if $`m=\lfloor g^{3/2}\rfloor`$, and for every other choice of $`m`$ in the range with $`m/(g(\log g)^2)\to\infty`$. $`\square`$

For the largest $`m`$ in Theorem 1 the bound of the question would be $`g^{4-o(1)}`$, while the crossing number is $`g^{3+o(1)}`$.

**Corollary 3 (the right order).** Fix $`0\lt\alpha\lt1`$. The least crossing number of a 1-system with $`\lfloor g^{1+\alpha}\rfloor`$ curves on $`S_g`$ has order $`g^{1+2\alpha}(\log g)^2`$ as $`g\to\infty`$, with constants depending on $`\alpha`$. This is also the order for families of simple closed curves without the condition $`i(x,y)\le1`$.

*Proof.* The upper bound is Theorem 1. For all families of $`\lfloor g^{1+\alpha}\rfloor`$ pairwise non-isotopic simple closed curves, [Baader, Jörg and Parlier](https://arxiv.org/pdf/2601.20588v1#page=2) derive the lower bound $`\frac1{257}\alpha^2g^{1+2\alpha}(\log g)^2`$, for large $`g`$, from the inequality of Hubard and Parlier, and they construct families of this order. $`\square`$

The proof of Theorem 1 takes the cycles of length about $`2\log_2g`$ in a random cubic graph. Two cycles whose intersection is empty or one path cross at most once in a ribbon surface. Few pairs of cycles meet in more than one path.

## 1. From cycles in a cubic graph to curves

Graphs may have loops and multiple edges. A graph is cubic if every vertex is the end of three half-edges. A cycle of length $`L\ge3`$ is a closed path with $`L`$ different vertices, without base point and orientation.

**Lemma 1.1.** Let $`G`$ be a cubic graph with $`n`$ vertices and let $`g\ge n+1`$. There is an assignment of pairwise non-isotopic essential simple closed curves on $`S_g`$ to the cycles of length at least $`3`$ in $`G`$ such that for different cycles $`c,c'`$ the intersection number of their curves is at most the number $`t(c,c')`$ of connected components of $`c\cap c'`$.

*Proof.* Choose a cyclic order of the half-edges at every vertex and let $`W`$ be the corresponding oriented ribbon surface, which has one component for each component of $`G`$ and retracts to $`G`$. A component with $`v`$ vertices has $`3v/2`$ edges and Euler characteristic $`-v/2\lt0`$. So $`v\ge2`$, and the number of its boundary circles is at most $`2+v/2\le3v/2`$. Let $`f\le3n/2`$ be the number of all boundary circles. Glue a connected orientable surface $`Z`$ of genus $`p\ge1`$ with $`f`$ boundary circles to $`W`$ along all of them. The result is a closed connected orientable surface with Euler characteristic $`-n/2+2-2p-f`$, so its genus is $`p+(n/2+f)/2`$. For $`p=1`$ this is at most $`1+n`$. Increasing $`p`$ we get genus $`g`$ for every $`g\ge n+1`$.

All components of $`W`$ and $`Z`$ have negative Euler characteristic, so the circles in $`\partial W`$ are essential and pairwise non-isotopic in $`S_g`$. The curves in $`W`$ keep their isotopy relations and intersection numbers. Indeed let two simple closed curves in $`W`$ be in minimal position in $`W`$. A bigon between them in $`S_g`$ is a disc, so it contains no circle of $`\partial W`$ and lies in $`W`$. So they are in minimal position in $`S_g`$. If they are disjoint and bound an annulus in $`S_g`$, then either the annulus lies in $`W`$, or it contains circles of $`\partial W`$ as core curves. In the second case it contains at least two of them, because both of its boundary curves lie in $`W`$, and two neighbouring ones are isotopic, a contradiction. In the same way a curve in $`W`$ that bounds a disc in $`S_g`$ bounds a disc in $`W`$.

A cycle of $`G`$ gives a simple closed curve in $`W`$ that runs through the bands of its edges. Free homotopy classes of closed curves in $`W`$ correspond to cyclically reduced closed paths in $`G`$ up to the choice of the base point. So different cycles give curves that are not isotopic, for either orientation, and no such curve is contractible.

Let $`c\ne c'`$. At a common vertex both cycles use two of the three half-edges, so they share a half-edge. Hence $`c\cap c'`$ is a disjoint union of $`t(c,c')`$ paths with at least one edge each. Along each common path the two curves can be drawn in the same bands with at most one crossing, since only their order at the two ends matters. Elsewhere they are disjoint. $`\square`$

## 2. Cycles in a random cubic graph

Let $`n`$ be even. Take the $`3n`$ half-edges of $`n`$ vertices and a uniformly random perfect matching of them. This gives a random cubic graph $`G`$. The probability that a given set of $`e`$ disjoint pairs of half-edges belongs to the matching is

```math
P_e=\prod_{i=1}^e\frac1{3n-2i+1}.
```

Let $`L=L(n)`$ be integers with $`3\le L\le2\log_2n`$ and $`L\to\infty`$. All asymptotic statements are for $`n\to\infty`$, and $`O`$-constants are absolute. For $`e\le2L`$ we have $`P_e=(1+O(L^2/n))(3n)^{-e}`$.

A cycle of length $`L`$ in $`G`$ with a base point and an orientation is given by $`L`$ different vertices and, at each of them, an ordered pair of different half-edges. So the number $`X`$ of cycles of length $`L`$ has expectation

```math
\mu=\frac{n(n-1)\cdots(n-L+1)\,6^L}{2L}\,P_L=\Bigl(1+O\Bigl(\frac{L^2}n\Bigr)\Bigr)\frac{2^L}{2L}.\tag{2.1}
```

For $`t\ge0`$ let $`W_t`$ be the number of ordered pairs $`(c,c')`$ of different cycles of length $`L`$ in $`G`$ with $`t(c,c')=t`$.

**Lemma 2.1.** For large $`n`$ we have $`\mathbb EW_0\le(1+O(L^2/n))\mu^2`$ and, for $`t\ge1`$,

```math
\mathbb EW_t\le\frac{6\mu^2}L\Bigl(\frac{L^3}{3n}\Bigr)^t .
```

*Proof.* Two disjoint cycles use $`2L`$ edges, so $`\mathbb EW_0\le\mu^2P_{2L}/P_L^2`$, which is the first claim.

Let $`t\ge1`$. We count pairs of possible cycles. The first one, $`c`$, can be chosen in $`2L`$ times fewer ways than the numerator in (2.1) with base point and orientation, that is in $`\mu/P_L`$ ways. Given $`c`$, orient $`c'`$ and start it at the first vertex of a common path. Then $`c'`$ runs through a common path with $`a_1\ge1`$ edges, then through $`b_1\ge1`$ edges that are not in $`c`$, then through a common path with $`a_2`$ edges, and so on up to $`b_t`$, where $`\sum_i(a_i+b_i)=L`$. Put $`b=\sum b_i`$. Given these numbers, each common path is determined by its first vertex and its direction on $`c`$, which leaves at most $`(2L)^t`$ choices. The other $`\sum_i(b_i-1)=b-t`$ vertices of $`c'`$ and their half-edges can be chosen in at most $`(6n)^{b-t}`$ ways. At the ends of the common paths $`c'`$ uses the half-edge that is not in $`c`$. Together $`c`$ and $`c'`$ have $`L+b`$ edges, and $`P_{L+b}/P_L\le2(3n)^{-b}`$ for large $`n`$. So

```math
\mathbb EW_t\le\mu\sum_{(a_i,b_i)}(2L)^t(6n)^{b-t}\cdot2(3n)^{-b}
=2\mu\Bigl(\frac L{3n}\Bigr)^t\sum_{(a_i,b_i)}2^b .
```

For given $`b\le L-1`$ there are $`\binom{b-1}{t-1}\binom{L-b-1}{t-1}\le L^{2t-2}`$ choices of the numbers $`a_i,b_i`$. So the last sum is at most $`L^{2t-2}2^L`$. By (2.1), $`2^L\le3L\mu`$ for large $`n`$. $`\square`$

Summing over $`t`$ and using $`L^3/n\to0`$ we get for large $`n`$

```math
\mathbb E\sum_{t\ge1}tW_t\le\frac{3\mu^2L^2}n,\qquad \mathbb E\sum_{t\ge2}W_t\le\frac{\mu^2L^5}{n^2}.\tag{2.2}
```

Moreover $`\mathbb EX^2=\mu+\sum_{t\ge0}\mathbb EW_t\le\mu+(1+O(L^2/n))\mu^2`$, so by Chebyshev's inequality

```math
\mathbb P(X\lt\mu/2)\le\frac4\mu+O\Bigl(\frac{L^2}n\Bigr)\longrightarrow0 .\tag{2.3}
```

## 3. Proof of Theorem 1

Let $`g`$ be large and let $`n`$ be the largest even number with $`n+1\le g`$. Then $`n\ge g/2`$. Let $`L`$ be the largest integer with $`2^L\le n^2/(16L^4)`$. Then $`L\le2\log_2n`$, $`L\to\infty`$ and $`2^L\ge n^2/(32(L+1)^4)`$. For large $`n`$ we have $`\mu\le2^L/L`$, so (2.2) gives

```math
\mathbb E\sum_{t\ge2}W_t\le\mu\cdot\frac{2^LL^4}{n^2}\le\frac\mu{16}.
```

Call an unordered pair of cycles of length $`L`$ *bad* if $`t(c,c')\ge2`$. The expected number of bad pairs is at most $`\mu/32`$, so with probability at least $`7/8`$ there are at most $`\mu/4`$ bad pairs. The expected value of $`Y=\sum_{\{c,c'\}}t(c,c')`$ is at most $`3\mu^2L^2/(2n)`$, so with probability at least $`3/4`$ we have $`Y\le6\mu^2L^2/n`$. By (2.3) for large $`n`$ there is a cubic graph $`G`$ with $`X\ge\mu/2`$ for which both hold.

Remove one cycle of each bad pair. At least $`\mu/4`$ cycles remain. By Lemma 1.1 their curves on $`S_g`$ form a 1-system $`\Gamma_0`$ of $`M\ge\mu/4`$ curves with $`\mathrm{Cr}(\Gamma_0)\le Y\le6\mu^2L^2/n`$.

Let $`2\le m\le\mu/4`$. For a uniformly random subfamily of $`m`$ curves of $`\Gamma_0`$ the expected crossing number is

```math
\frac{m(m-1)}{M(M-1)}\,\mathrm{Cr}(\Gamma_0)\le\frac{m^2}{M^2}\cdot\frac{6\mu^2L^2}n\le\frac{96\,m^2L^2}n .
```

So some subfamily has at most this crossing number, and it is a 1-system. Since $`L\le2\log_2n`$ and $`g/2\le n\lt g`$, the right-hand side is at most $`C_0m^2(\log g)^2/g`$. Finally $`\mu/4\ge2^L/(16L)\ge c_0g^2/(\log g)^5`$ for large $`g`$ by (2.1) and the choice of $`L`$. For $`m=1`$ there is nothing to prove. $`\square`$

## 4. Remarks

**What stays true.** The quadratic upper bound for the size of 1-systems, which a positive answer would have implied, was proved in another way by [Aougab and Gaster](https://arxiv.org/abs/2508.05555). So the size of a 1-system is $`O(g^2)`$, but its crossing number need not be comparable to $`m^3/g^2`$. For arcs in place of closed curves, on punctured spheres and for many punctures, the cubic bound is a theorem of [Hubard and Parlier](https://arxiv.org/abs/2403.15261v2).

**The range.** Theorem 1 does not cover $`g^2/(\log g)^5\ll m\le O(g^2)`$. We do not know the least crossing number for 1-systems of the maximal order $`g^2`$.
