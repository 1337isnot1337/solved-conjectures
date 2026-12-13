# Retaining a witness after deletions

Keep the notation of the [construction lemma](CONSTRUCTION.md). A label is a prescribed sum. For the fixed point $g$ we have $M=U^{14r}$ disjoint lists of nonzero labels. Each list has one desired label in $Y$ and at most $U$ forbidden labels. We also have the sets $F_i$ of nonzero labels with $|F_i|\le b^{2/r}U^{-50k^2}$ for $1\le i\lt r$. All these choices precede sampling.

**Sampling lemma.** With probability $1-o(1/n)$ at least one list has both of the following properties.

1. Its desired label has a representation by $r$ distinct points of $B$, none removed in forming $B'$.
2. None of its forbidden labels has a representation by $r$ points of $B$, even with repetitions.

Thus the shift for this list belongs to $C$ and $g\in rB'+C$. The proof first finds disjoint representations and then bounds how many can be spoiled together.

## 1. Many disjoint witnesses in different lists

Take as edges all $r$-element subsets of $D$ summing to a desired label. Color them by list. For each color there are at least

```math
 \frac{b^{r-1}}{4r!\,U^2}
```

edges. Indeed when $r\ge3$ a repeated pair in an ordered representation leaves some other coordinate to solve for, so there are at most $\binom r2 b^{r-2}$ tuples with repetitions. When $r=2$ the number of equal pairs is at most $U$, since the label is nonzero and multiplication by two either vanishes or has kernel of size at most $U$. The defining count for $Y$ now gives the claim. Each vertex belongs to at most $b^{r-2}$ edges per color by solving for one of the other vertices.

Here is an elementary absence bound valid for any subfamily of $m$ of the edges. List them in any order. For a given edge $E$, condition on having no earlier edge fully present. Write $D_0$ for the event that no earlier edge disjoint from $E$ is present. This is independent of the state on $E$. Conditional on $E$ being present and on $D_0$, the chance that an earlier overlapping edge is present is at most

```math
 O_r(1)\,M\sum_{\ell=1}^{r-1} b^{\ell-1}\theta^\ell=o(1).
```

Indeed for $\ell$ vertices outside $E$, fix the intersection and color and solve the sum equation for the last new point. Forcing those $\ell$ vertices present can only decrease the probability of $D_0$, so their conditional inclusion probability is at most $\theta^\ell$. The sum tends to zero since $b^{\ell-1}\theta^\ell\le b^{-1/r}$ and $M=n^{o(1)}$.

Consequently the probability that $E$ is present and all earlier edges absent is at least $\theta^r\Pr(D_0)/2$. Dividing by the probability that all earlier edges are absent, at most $\Pr(D_0)$, yields the bound

```math
 \Pr(\text{no edge in the subfamily is present})\le \exp(-m\theta^r/2).
```

Set $R=U^{2r+1}$. If no $R$ edges are present with distinct colors and pairwise disjoint vertices, take a maximal such family of $s\lt R$ edges. For a fixed choice, their inclusion costs $\theta^{rs}$. After discarding their colors and the edges meeting their vertices, at least $c_r M b^{r-1}/U^2$ edges remain, for some $c_r>0$. This follows from the per-color bounds and $R U^2=o(b)$, $R=o(M)$. None of these remaining edges is present, independently of inclusion of the fixed family. The union bound is therefore at most

```math
 \sum_{s=0}^{R-1}(M b^{r-1}\theta^r)^s
 \exp(-c_r M b^{r-1}\theta^r/(2U^2))
 \ \le\ \exp\big(O_r(R\log U)-\Omega_r(U^{4r-2})\big)
 =o(1/n).
```

Here $4r-2>2r+1$ even at $r=2$. We can henceforth consider $R$ disjoint present edges in different lists. We do **not** condition the sample on a particular choice of these edges in the estimates below.

## 2. Reducing simultaneous failures to disjoint petals

If the lemma fails, pair each of the $R$ edges $E$ with a witness to failure of that representation. There are two types.

* A forbidden label of the same list is represented by an $r$-tuple of $B$.
* A member of $E$ was deleted. An $i$-tuple of $B$ through it represents a label of $F_i$ for some $i\lt r$.

A point repeated $a$ times may have zero coefficient as an endomorphism of $G$. Our deletion rule is important here. A deleted point of $E$ has a witness in which its own multiplicity induces a nonzero map.

Group repeated terms in both types, dropping the zero coefficients. Write $W$ for the support left in this equation. Then $W$ is nonempty, all its coefficients have kernels of size at most $U$, and $|W|\le r$. The second type satisfies $W\cap E\ne\varnothing$ and $|W|\le r-1$. In both types $E\setminus W$ is nonempty. In the first type, containing all $r$ distinct members of $E$ would force each to occur exactly once and give the desired label in place of the forbidden one.

Consider the sets $E\cup W$ of size at most $2r$. Each occurs at most twice since the $E$ are disjoint. Among at least $R/2$ distinct unions we can choose $3U$ forming a sunflower, meaning that their pairwise intersections all equal one fixed set $K$, the core. Indeed for $a$-sets more than $a!(s-1)^a$ suffice to find a sunflower of $s$ sets. To see this by induction, take a maximal disjoint family. Either we are done or its union has size at most $a(s-1)$ and meets every set. Some point is then in more than $(a-1)!(s-1)^{a-1}$ sets, to which induction applies after removing it. The case $a=1$ is immediate. Apply this bound to a most frequent size with $a\le2r$.

Discard the at most $2r$ pairs whose desired edge meets $K$. A remaining second-type witness meets its own desired edge outside $K$. A first-type witness supported entirely in $K$ can occur for at most $O_r(1)$ lists, since at most $(r+1)^{2r}$ coefficients on $K$ are possible and the forbidden labels of different lists are disjoint. Discard those too. We retain $U$ pairs such that

```math
 E\cap K=\varnothing,\qquad W\setminus K\ne\varnothing,\qquad
 E\setminus W\ne\varnothing ,
```

and their sets of vertices outside $K$ are pairwise disjoint.

## 3. Counting two equations on a petal

Fix $K\subseteq D$ with $|K|\le2r$. For a pair as above let $v=|(E\cup W)\setminus K|$. Fix its list, spoiling label, coefficients, and the pattern of coincidences, including which vertices are prescribed elements of $K$. The number of patterns at a fixed list and label is bounded in terms of $r$ alone.

There are at most $U b^{v-2}$ possibilities for the vertices outside $K$. Choose a pivot in $W\setminus K$ and a second pivot in $E\setminus W$. Give arbitrary values to the other $v-2$ vertices. The spoiling equation determines the first pivot up to at most $U$ choices. The desired equation determines the second uniquely. This order also works if the first pivot belongs to $E$.

For actual distinct vertices the probability of including them outside $K$ is $\theta^v$. We can ignore the cost of including the core. Since $b\theta>1$, the bound $U b^{v-2}\theta^v$ increases with $v$. For the first type $v\le2r$ and for the second $v\le2r-2$ by the intersection. Summing over the lists and labels gives the following total costs for one petal, with constants depending only on $r$.

```math
 \begin{aligned}
 \text{first type}&\ \le O_r(1)\, M U\cdot U b^{2r-2}\theta^{2r}
 =O_r(U^{2-6r}),
 \\ \text{second type}&\ \le O_r(1)\, M b^{2/r}U^{-50k^2}\cdot U b^{2r-4}\theta^{2r-2}
 =O_r(U^{14r+1-50k^2-10(2r-2)}).
 \end{aligned}
```

The sum is at most $U^{-3}$ for sufficiently large $n$. For $U$ disjoint petals the inclusion probabilities outside $K$ multiply. Bounding the sum of their products by the unrestricted product of the one-petal sums shows that the probability of any such configuration is at most

```math
 \left(\sum_{a=0}^{2r}\binom ba\right) U^{-3U}=o(1/n).
```

This union bound runs over all witnesses in the original sample. Together with the first step it proves the lemma.
