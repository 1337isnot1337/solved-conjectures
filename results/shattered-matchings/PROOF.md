# Proof of the asymptotic size of shattered systems

## 1. Definitions and result

Let $`X`$ have $`n`$ elements and let $`r\ge2`$. An *$`r`$-system* is a set $`M`$ of pairwise disjoint $`r`$-element subsets of $`X`$, called *blocks*. Its size is the number of blocks, and $`V(M)`$ is their union. For $`r=2`$ it is a matching. A *transversal* of $`M`$ consists of one element from each block.

A family $`\mathcal F\subset2^X`$ *shatters* $`M`$ if every transversal $`S`$ of $`M`$ equals $`F\cap V(M)`$ for some $`F\in\mathcal F`$. If $`\mathcal F`$ shatters $`M`$, it shatters every subset of $`M`$.

Let $`k^*_r(n)`$ be the largest $`k`$ such that every maximal intersecting family $`\mathcal F\subset2^X`$ shatters some $`r`$-system of size $`k`$. The number $`k^*(n)=k^*_2(n)`$ is the one in Problem 15 of Frankl and Pach.

**Theorem 1.** For every $`r\ge2`$ there is a constant $`C_r`$ such that for all $`n\ge2`$

```math
\left\lfloor\frac n{2r-1}\right\rfloor\le k^*_r(n)\le\frac n{2r-1}+C_r\,n\left(\frac{\log n}n\right)^{\beta},\qquad \beta=\frac{r-1}{2(2r-1)} .
```

In particular $`k^*(n)=n/3+O(n^{5/6}(\log n)^{1/6})`$.

A maximal intersecting family $`\mathcal F\subset2^X`$ contains exactly one set from each complementary pair, and every intersecting family lies in a maximal one. Both facts are standard.

## 2. Lower bound

Let $`k=\lfloor n/(2r-1)\rfloor`$. We may assume $`k\ge1`$. Suppose that a maximal intersecting family $`\mathcal F`$ shatters no $`r`$-system of size $`k`$.

Let $`M`$ be any $`r`$-system of size $`k`$. Some transversal $`S`$ of $`M`$ is not of the form $`F\cap V(M)`$. So $`S\cup(X\setminus V(M))\notin\mathcal F`$, and the complement $`V(M)\setminus S`$ is in $`\mathcal F`$. It has $`(r-1)k`$ elements.

The remaining $`n-(r-1)k\ge rk`$ elements contain another $`r`$-system $`M'`$ of size $`k`$. By the same argument $`\mathcal F`$ contains a subset of $`V(M')`$, which is disjoint from $`V(M)\setminus S`$. This contradicts that $`\mathcal F`$ is intersecting. ∎

## 3. What the upper bound needs

**Lemma 2.** Suppose that every $`r`$-system $`M`$ of size $`k`$ has a transversal $`S_M`$ such that the sets $`T_M=V(M)\setminus S_M`$ pairwise intersect. Then $`k^*_r(n)\lt k`$.

*Proof.* Extend $`\{T_M\}`$ to a maximal intersecting family $`\mathcal F`$. If $`F\in\mathcal F`$ and $`F\cap V(M)=S_M`$, then $`F`$ and $`T_M`$ are disjoint members of $`\mathcal F`$, a contradiction. So $`\mathcal F`$ shatters no $`r`$-system of size $`k`$, and therefore no larger one. ∎

The transversals come from many random orders of $`X`$. In each block, $`S_M`$ takes the smallest element in one of these orders, and the order depends on $`M`$.

## 4. Parameters

Fix $`r`$. All statements below hold once $`n`$ is large enough in terms of $`r`$. For smaller $`n`$, Theorem 1 follows from $`k^*_r(n)\le n/r`$ if $`C_r`$ is large. Logarithms are natural. Define $`\delta`$ and $`\lambda`$ by

```math
\delta^{(2r-1)/(r-1)}=100\sqrt{\frac{\log n}n},\qquad \lambda=\delta^{1/(r-1)},
```

and put

```math
\gamma=\delta^2\lambda n=100\sqrt{n\log n},\qquad
m=\left\lceil\frac{16\,n\log n}\gamma\right\rceil,\qquad s=3m,\qquad D=4^s,\qquad
k=\left\lceil\frac n{2r-1}+3\delta n\right\rceil .
```

Then $`\delta,\lambda\to0`$ and $`rk\le n`$. Since $`m\le\frac{32}{100}\sqrt{n\log n}`$,

```math
2m\log D=6m^2\log4\le n\log n. \tag{4.1}
```

Also $`\log D=3m\log4\le\gamma/6`$.

Choose independent uniform random functions $`w_1,\dots,w_D\colon X\to[0,1]`$, called *columns*. With probability 1 all values are distinct. Let

```math
U_j=\{x\in X:w_j(x)\gt1-\lambda\}.
```

For an $`r`$-system $`M`$ of size $`k`$ and a column $`j`$, let $`T^j_M`$ be $`V(M)`$ without the $`w_j`$-smallest element of each block. It has $`(r-1)k`$ elements. We will choose a column $`j(M)`$ for each $`M`$ and put $`T_M=T_M^{j(M)}`$.

We use these standard bounds for a sum $`Q`$ of independent variables.

- (C1) If $`Q`$ is binomial with mean $`\mu`$, then $`\Pr(Q\le\mu-t)\le e^{-t^2/(2\mu)}`$ for $`t\ge0`$.
- (C2) If $`Q`$ is binomial with mean at most $`\mu`$ and $`0\le\varepsilon\le1`$, then $`\Pr(Q\ge(1+\varepsilon)\mu)\le e^{-\varepsilon^2\mu/3}`$.
- (C3) If $`Q`$ has $`q`$ independent summands, each with values in an interval of length 1, then $`\Pr(Q\le\mathbb EQ-t)\le e^{-2t^2/q}`$.

## 5. Bad columns

Fix an $`r`$-system $`M`$ of size $`k`$ and write $`V=V(M)`$.

**Definition of $`Z_M`$.** It is the set of columns $`j`$ with at least one of these properties.

- (Z1) $`|V\cap U_j|\lt(rk-\delta n)\lambda`$.
- (Z2) $`|V\cap U_j|\ge2\lambda n`$.
- (Z3) At least $`2\delta\lambda n`$ blocks of $`M`$ lie completely in $`U_j`$.

**Definition of $`Y_M`$.** For two different columns $`j,y`$ let $`B_M(y,j)`$ be the event that

```math
j\notin Z_M\quad\text{and}\quad|T_M^y\cap U_j|\lt((r-1)k-2\delta n)\lambda .
```

Let $`Y_M`$ be the set of columns $`y`$ for which $`B_M(y,j)`$ holds for some $`j\ne y`$.

**Lemma 3.** With probability tending to 1, all $`r`$-systems $`M`$ of size $`k`$ satisfy $`|Z_M|\lt m`$ and $`|Y_M|\lt2m`$.

*Proof for $`Z_M`$.* The number $`|V\cap U_j|`$ is binomial with mean $`rk\lambda\le\lambda n`$. By (C1), (Z1) has probability at most $`e^{-\delta^2\lambda n/2}=e^{-\gamma/2}`$. By (C2), (Z2) has probability at most $`e^{-\lambda n/3}\le e^{-\gamma/3}`$. The number of blocks inside $`U_j`$ is binomial with mean $`k\lambda^r\le\lambda^{r-1}\lambda n=\delta\lambda n`$. By (C2), (Z3) has probability at most $`e^{-\delta\lambda n/3}\le e^{-\gamma/3}`$. So $`\Pr(j\in Z_M)\le3e^{-\gamma/3}\le e^{-\gamma/4}`$.

Whether $`j\in Z_M`$ depends only on $`w_j`$. So the probability that $`|Z_M|\ge m`$ is at most $`D^me^{-\gamma m/4}`$. There are at most $`(k+1)^n\le n^n`$ systems $`M`$, because $`M`$ is determined by a labelling of $`X`$ with $`k+1`$ labels. By (4.1) and $`\gamma m\ge16n\log n`$, the probability that some $`M`$ has $`|Z_M|\ge m`$ is at most $`n^{n}\,n^{n/2}\,n^{-4n}\to0`$.

*Two conditional estimates.* Let $`y\ne j`$. We show that $`B_M(y,j)`$ has conditional probability at most $`e^{-\gamma}`$ if either one of the two columns is given.

*Given $`w_j`$.* If $`j\in Z_M`$, the event is impossible. Let $`j\notin Z_M`$. The column $`w_y`$ is independent of $`w_j`$. For a block $`A`$, the number $`|T_M^y\cap A\cap U_j|`$ is $`|A\cap U_j|`$ minus the indicator that the $`w_y`$-smallest element of $`A`$ is in $`U_j`$. Its mean is $`(1-1/r)|A\cap U_j|`$. The blocks are independent, and at most $`|V\cap U_j|\le2\lambda n`$ of them meet $`U_j`$. So $`|T^y_M\cap U_j|`$ has mean

```math
\left(1-\tfrac1r\right)|V\cap U_j|\ge\left(1-\tfrac1r\right)(rk-\delta n)\lambda\ge((r-1)k-\delta n)\lambda .
```

By (C3) with $`t=\delta\lambda n`$ and $`q\le2\lambda n`$, the event has probability at most $`e^{-\delta^2\lambda n}=e^{-\gamma}`$.

*Given $`w_y`$.* Now $`T^y_M`$ is a fixed set of $`(r-1)k\le n`$ elements, and $`|T_M^y\cap U_j|`$ is binomial with mean $`(r-1)k\lambda\le\lambda n`$. By (C1) with $`t=2\delta\lambda n`$ the probability is at most $`e^{-2\gamma}`$.

*Proof for $`Y_M`$.* Suppose $`|Y_M|\ge2m`$. For each $`y\in Y_M`$ choose $`f(y)\ne y`$ such that $`B_M(y,f(y))`$ holds. Consider the graph with vertex set $`Y_M\cup f(Y_M)`$ and edges $`\{y,f(y)\}`$. It has at least $`2m`$ vertices and none is isolated. So a spanning forest has at least $`m`$ edges. Hence there is a forest with exactly $`m`$ edges on the set of columns, and an orientation $`y\to j`$ of each edge, such that $`B_M(y,j)`$ holds for every edge.

Fix a forest with $`m`$ edges and an orientation. Choose a root in each component and order the vertices so that every vertex that is not a root comes after its parent. Reveal the columns in this order. When a vertex that is not a root is revealed, the event of the edge to its parent has conditional probability at most $`e^{-\gamma}`$, by the two estimates, because the new column is independent of all earlier ones. So all $`m`$ events hold with probability at most $`e^{-\gamma m}`$.

There are at most $`D^{2m}`$ oriented forests with $`m`$ edges and at most $`n^n`$ systems. By (4.1), the probability that some $`M`$ has $`|Y_M|\ge2m`$ is at most $`n^{n}\,n^{n}\,n^{-16n}\to0`$. ∎

By (C2), a given column has $`|U_j|\gt(1+\delta)\lambda n`$ with probability at most $`e^{-\gamma/3}`$. Since $`D\le e^{\gamma/6}`$, with probability tending to 1

```math
|U_j|\le(1+\delta)\lambda n\qquad\text{for all }j. \tag{5.1}
```

From now on, fix columns with distinct values that satisfy Lemma 3 and (5.1).

## 6. Choice of the column

**Lemma 4 (Erdős).** For $`s\ge7`$ there is a tournament on $`4^s`$ vertices in which for every set $`Q`$ of at most $`s`$ vertices some vertex beats all vertices of $`Q`$.

*Proof.* We may take $`|Q|=s`$. In a random tournament with $`D=4^s`$ vertices, the expected number of $`s`$-sets that no other vertex beats completely is at most $`D^s(1-2^{-s})^{D-s}\le\exp(s^2\log4-2^s+s2^{-s})\lt1`$. ∎

Fix such a tournament on the $`D`$ columns and write $`j\to j'`$ if $`j`$ beats $`j'`$. For each $`r`$-system $`M`$ of size $`k`$, let $`j(M)`$ be a column that beats every column in $`Z_M\cup Y_M`$. It exists because $`|Z_M\cup Y_M|\lt3m=s`$. In particular $`j(M)\notin Z_M\cup Y_M`$. Put $`T_M=T_M^{j(M)}`$.

**Lemma 5.** The sets $`T_M`$ pairwise intersect.

*Proof.* Let $`M,M'`$ be $`r`$-systems of size $`k`$, and let $`j=j(M)`$, $`j'=j(M')`$.

First we show that

```math
|T_M\cap U_j|\ge(rk-3\delta n)\lambda. \tag{6.1}
```

If a block $`A`$ is not contained in $`U_j`$, its $`w_j`$-smallest element is not in $`U_j`$, so $`A\cap U_j\subset T_M`$. So $`T_M`$ misses at most one element of $`V(M)\cap U_j`$ for each block inside $`U_j`$. Since $`j\notin Z_M`$, (6.1) follows from the negations of (Z1) and (Z3).

*Case $`j=j'`$.* Then (6.1) holds for both $`T_M`$ and $`T_{M'}`$, with the same set $`U_j`$. Since $`k\ge n/(2r-1)+3\delta n`$,

```math
2(rk-3\delta n)\lambda\ge\left(\frac{2r}{2r-1}+6r\delta-6\delta\right)\lambda n\gt(1+\delta)\lambda n\ge|U_j| .
```

So $`T_M`$ and $`T_{M'}`$ meet in $`U_j`$.

*Case $`j\ne j'`$.* By symmetry we may assume $`j\to j'`$. Since $`j'=j(M')`$ beats every column of $`Z_{M'}`$, we get $`j\notin Z_{M'}`$. Since $`j'\notin Y_{M'}`$, the event $`B_{M'}(j',j)`$ fails. Therefore

```math
|T_{M'}\cap U_j|\ge((r-1)k-2\delta n)\lambda .
```

Adding (6.1) gives

```math
|T_M\cap U_j|+|T_{M'}\cap U_j|\ge((2r-1)k-5\delta n)\lambda\ge(1+3(2r-1)\delta-5\delta)\lambda n\ge(1+4\delta)\lambda n\gt|U_j| .
```

So $`T_M`$ and $`T_{M'}`$ meet in $`U_j`$. ∎

By Lemma 2, $`k^*_r(n)\lt k\le n/(2r-1)+3\delta n+1`$. Here $`\delta=100^{(r-1)/(2r-1)}(\log n/n)^{\beta}`$, which proves Theorem 1. ∎

## 7. Families of sets of size n/2

Let $`n`$ be even, and let $`k_r(n)`$ be the largest $`k`$ such that every maximal intersecting family of $`n/2`$-element subsets of $`X`$ shatters some $`r`$-system of size $`k`$. Frankl and Pach prove $`n/4\le k_2(n)\le\frac n2-\frac12\log_2n+1`$ and ask about $`k_r(n)`$ for $`r\ge3`$ in Problem 16.

**Corollary 6.** For fixed $`r\ge2`$ and even $`n\to\infty`$,

```math
\left\lfloor\frac n{2r}\right\rfloor\le k_r(n)\le\left(\frac1{2r-1}+o(1)\right)n .
```

*Proof.* A maximal intersecting family of $`n/2`$-sets contains exactly one set from each complementary pair of $`n/2`$-sets.

*Upper bound.* Take $`k`$ and the sets $`T_M`$ from Section 6. For large $`n`$ we have $`|T_M|=(r-1)k\le n/2`$. The $`n/2`$-sets that contain some $`T_M`$ form an intersecting family. Extend it to a maximal intersecting family $`\mathcal F`$ of $`n/2`$-sets. If $`F\in\mathcal F`$ and $`F\cap V(M)=V(M)\setminus T_M`$, then $`X\setminus F`$ is an $`n/2`$-set that contains $`T_M`$. So it is in $`\mathcal F`$ and disjoint from $`F`$, a contradiction.

*Lower bound.* Let $`k=\lfloor n/(2r)\rfloor`$. We may assume $`k\ge1`$. Take two $`r`$-systems $`M,M'`$ of size $`k`$ with $`V(M)\cap V(M')=\emptyset`$. Suppose that $`\mathcal F`$ shatters neither, and let $`S,S'`$ be transversals that are not traces of members of $`\mathcal F`$. There is an $`n/2`$-set $`F`$ with $`F\cap V(M)=S`$ and $`F\cap V(M')=V(M')\setminus S'`$, because $`S`$ and $`V(M')\setminus S'`$ have $`rk\le n/2`$ elements together and $`n-2rk\ge n/2-rk`$ elements lie outside $`V(M)\cup V(M')`$. The trace of $`F`$ on $`V(M)`$ is $`S`$, and the trace of $`X\setminus F`$ on $`V(M')`$ is $`S'`$. So neither $`F`$ nor $`X\setminus F`$ is in $`\mathcal F`$, a contradiction. ∎

The gap in Corollary 6 stays open. The [second proof](SLICE.md) lowers the upper bound further, to $`(2/7+o(1))n`$ for $`r=2`$.

## References

- P. Frankl and J. Pach, *Shattered matchings in intersecting hypergraphs*, Moscow J. Comb. Number Theory 10(1) (2021), 49–59, [doi:10.2140/moscow.2021.10.49](https://doi.org/10.2140/moscow.2021.10.49), [arXiv:2005.04880](https://arxiv.org/pdf/2005.04880v1).
- P. Erdős, *On a problem in graph theory*, Math. Gaz. 47 (1963), 220–223.
