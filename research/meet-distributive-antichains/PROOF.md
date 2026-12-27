# Large antichains in meet-distributive lattices: proof

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

For a finite lattice $`L`$ let $`w(L)`$ be the largest number of pairwise incomparable elements. A finite lattice is *meet-distributive* if for every element $`x`$ other than the least one, the interval from $`\mu(x)`$ to $`x`$ is a Boolean lattice, where $`\mu(x)`$ is the meet of all elements that $`x`$ covers. These are exactly the lattices of closed sets of finite convex geometries (Edelman 1980).

**Conjecture** (J. Kahn and M. Saks [KS], Conjecture 7.6). *The ratio $`w(L)/|L|`$ tends to $`0`$ as $`|L|`$ grows, over all meet-distributive lattices $`L`$.*

**Theorem.** *The conjecture is false. For every $`r\ge1`$ there is a meet-distributive lattice $`L`$ with more than $`2^r`$ elements and $`w(L)>|L|/4`$.*

## 1. The lattice

Let $`m\ge r\ge1`$ and $`[m]=\{1,\ldots,m\}`$. For a proper subset $`K`$ of $`[m]`$ let $`e(K)`$ be the largest element of $`[m]`$ that is not in $`K`$. Let $`\mathcal L=\mathcal L_{m,r}`$ consist of $`[m]`$ and of all proper subsets $`K`$ such that

```math
\text{at most }r-1\text{ elements of }K\text{ are smaller than }e(K).
```

For example, $`\mathcal L_{m,1}`$ is the chain of the sets $`\{i+1,\ldots,m\}`$. The family is ordered by inclusion.

**(1) $`\mathcal L`$ is closed under intersection.** Let $`K,K'\in\mathcal L`$. If one of them is $`[m]`$ there is nothing to show. Otherwise let $`e=e(K\cap K')`$. All elements larger than $`e`$ belong to both sets, and $`e`$ is missing from one of them, say from $`K`$. So $`e=e(K)`$. The elements of $`K\cap K'`$ that are smaller than $`e`$ belong to $`K`$, so there are at most $`r-1`$ of them.

**(2) If $`K\in\mathcal L`$ and $`K\ne[m]`$, then $`K\cup\{e(K)\}\in\mathcal L`$.** If this set is not $`[m]`$, let $`e'`$ be the largest element missing from it. Then $`e'\lt e(K)`$. The elements of $`K\cup\{e(K)\}`$ that are smaller than $`e'`$ are elements of $`K`$ smaller than $`e(K)`$, so there are at most $`r-1`$ of them.

The empty set belongs to $`\mathcal L`$. By (1), $`\mathcal L`$ is a lattice in which the meet is the intersection.

**(3) $`\mathcal L`$ is meet-distributive.** Let $`M\subsetneq K`$ be members of $`\mathcal L`$. By (2) there is a chain in $`\mathcal L`$ from $`M`$ to $`[m]`$ in which every set has exactly one element more than the preceding one. Intersect all its sets with $`K`$. By (1) the results are in $`\mathcal L`$, and two consecutive ones differ in at most one element. So there is a chain in $`\mathcal L`$ from $`M`$ to $`K`$ that adds one element at a time. In particular, every set that $`K`$ covers in $`\mathcal L`$ has the form $`K\setminus\{p\}`$.

Let $`K\in\mathcal L`$ be nonempty, and let $`X`$ be the set of all $`p\in K`$ with $`K\setminus\{p\}\in\mathcal L`$. By (1), $`K\setminus S\in\mathcal L`$ for every $`S\subseteq X`$. So the meet of all elements that $`K`$ covers is $`K\setminus X`$, and the interval between $`K\setminus X`$ and $`K`$ in $`\mathcal L`$ consists of the $`2^{|X|}`$ sets $`K\setminus S`$ with $`S\subseteq X`$. This is a Boolean lattice.

## 2. Size and antichains

A proper subset $`K`$ with $`e(K)=e`$ consists of $`e+1,\ldots,m`$ and a subset of $`\{1,\ldots,e-1\}`$. It belongs to $`\mathcal L`$ exactly if this subset has at most $`r-1`$ elements. Therefore

```math
|\mathcal L|=1+\sum_{e=1}^m\sum_{s=0}^{r-1}\binom{e-1}s=1+\sum_{s=0}^{r-1}\binom m{s+1}=\sum_{s=0}^r\binom ms.
```

All subsets of $`[m]`$ with $`r-1`$ elements belong to $`\mathcal L`$. They form an antichain, so $`w(\mathcal L)\ge\binom m{r-1}`$.

Now let $`m=3r-1`$. For $`1\le s\le r`$ we have

```math
\binom m{s-1}\Big/\binom ms=\frac s{m-s+1}\le\frac r{m-r+1}=\frac12,
```

with equality for $`s=r`$. Hence $`\binom m{r-1}=\frac12\binom mr`$ and

```math
|\mathcal L|\lt\binom mr\Big(1+\frac12+\frac14+\cdots\Big)=2\binom mr=4\binom m{r-1}\le4\,w(\mathcal L).
```

Finally $`|\mathcal L|\gt\binom mr\ge2^r`$, because $`\binom mr`$ is the product of the $`r`$ numbers $`(m-i)/(r-i)\ge m/r\ge2`$ with $`0\le i\lt r`$. $`\blacksquare`$

## 3. Remarks

**The dual version.** If $`L`$ is replaced by the reversed lattice, neither $`w(L)`$ nor $`|L|`$ changes. So the statement is also false for join-distributive lattices, that is, for the feasible sets of antimatroids.

**Comparison with distributive lattices.** For distributive lattices Kahn and Saks proved that the ratio tends to 0, and it is even at most $`1.55/\sqrt{\log_2|L|}`$ (see [the proof of their other conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/3534)). The lattice $`\mathcal L_{m,r}`$ is distributive only for $`r=1`$ or $`m=r`$. For $`m\gt r\ge2`$ it is not even modular. It is graded by the size of the sets. The sets $`\{1,\ldots,r-1\}`$ and $`\{2,\ldots,r\}`$ belong to it and have an intersection of size $`r-2`$, but their join has more than $`r`$ elements, because their union does not belong to $`\mathcal L_{m,r}`$.

**These lattices are of a known kind.** The number $`\sum_{s\le r}\binom ms`$ is the Sauer–Shelah bound for families of subsets of $`[m]`$ that shatter no set with $`r+1`$ elements. The family $`\mathcal L_{m,r}`$ has this property: if it shattered $`S`$, some $`K\in\mathcal L_{m,r}`$ would contain all elements of $`S`$ except the largest one, and these $`r`$ elements would be smaller than $`e(K)`$. So $`\mathcal L_{m,r}`$ is one of the extremal lattices of Albano and Chornomaz [AC]. Chornomaz [C] proved that all closure systems that are extremal in this sense are convex geometries, which gives another proof of (3).

**A small case.** For $`r=2`$, $`m=5`$ the lattice has 16 elements and width 5. We do not know how large the limit superior of $`w(L)/|L|`$ over meet-distributive lattices is.

## References

- [AC] A. Albano and B. Chornomaz, *Why concept lattices are large: extremal theory for generators, concepts, and VC-dimension*, [Int. J. Gen. Syst. 46 (2017), 440–457](https://doi.org/10.1080/03081079.2017.1354798).
- [C] B. Chornomaz, *Convex geometries are extremal for the generalized Sauer–Shelah bound*, [Electron. J. Combin. 25(2) (2018), P2.35](https://doi.org/10.37236/7217).
- [E] P. H. Edelman, *Meet-distributive lattices and the anti-exchange closure*, [Algebra Universalis 10 (1980), 290–299](https://doi.org/10.1007/BF02482912).
- [KS] J. Kahn and M. Saks, *On the widths of finite distributive lattices*, [Discrete Math. 63 (1987), 183–195](https://doi.org/10.1016/0012-365X(87)90007-0).
