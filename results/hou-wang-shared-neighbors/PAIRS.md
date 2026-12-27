# Counting pairs in a family avoiding a linear star

This lemma supplies both a bound when some centers are unavailable and a description of the pairs at equality. We adapt the covering and counting argument in [the even-star proof, Sections 2–3](https://github.com/1337isnot1337/solved-conjectures/blob/0c239ca070466597c70bdc88325c7d30b6c26ea7/research/hou-wang-even-linear-stars/PROOF.md). The edge bounds below use odd $`k`$, and we allow the bound on the number of pairs to vary.

Throughout, $`k=2l+1\ge3`$, $`d=2l`$, $`r\ge4`$, $`t=r-2`$, and

```math
M=d^2+2l,\qquad m=M-l.
```

A linear $`j`$-star consists of $`j`$ edges whose pairwise intersections are the same singleton, the center. Write $`\nu`$ for matching number.

## A graph bound

Suppose $`\Delta(L),\nu(L)\le d`$ in a finite simple graph $`L`$. Then

1. $`e(L)\le d\nu(L)+2l\le M`$.
2. If $`e(L)>m`$, then apart from isolated vertices $`L`$ comes from two disjoint copies of $`K_k`$ by deleting $`M-e(L)`$ edges.
3. If $`e(L)=m`$ and $`L`$ contains no two vertex-disjoint $`d`$-edge stars, its nonisolated part is $`d`$-regular on $`2d+1`$ vertices with matching number $`d`$.

By the Tutte–Berge formula choose $`X`$ with

```math
\nu(L)=|X|+\sum_C\left\lfloor |C|/2\right\rfloor,
```

where $`C`$ ranges over components of $`L-X`$. At most $`d|X|`$ edges meet $`X`$. An even component on $`2j`$ vertices contributes at most $`dj`$. An odd one on $`2j+1`$ vertices contributes at most $`dj+l`$ by degrees, and at most $`j(2j+1)\le dj`$ if $`j\lt l`$. The latter inequality is strict for $`0\lt j\lt l`$. There are at most two odd components with $`j\ge l`$, proving the first assertion.

To exceed $`m`$ we need two such components. Then $`X`$ is empty, each has $`j=l`$ and all others are singletons. This proves the second assertion. At $`e(L)=m`$, two such components would be obtained by deleting a total of $`l`$ edges from two disjoint copies of $`K_k`$. In each component at most $`2l\lt k`$ vertices could lose degree. A full-degree vertex in each gives disjoint stars.

Hence under the hypothesis in part 3 there is just one large odd component. We have $`\nu(L)=d`$ and equality in every bound with that one allowance of $`l`$. The large component is $`d`$-regular internally, so it has no edges to $`X`$. If $`X`$ is nonempty, equality at $`d|X|`$ gives a degree-$`d`$ vertex there and hence a second star disjoint from a star in the large component. An even component would likewise be $`d`$-regular. All other components are therefore singletons and $`X`$ is empty. This gives part 3.

## Abundant pairs and triples

Let $`\mathcal A`$ be a family of $`r`$-sets on $`N`$ vertices with no linear $`k`$-star. The link of a set $`I`$ consists of the sets $`F\setminus I`$ for $`I\subseteq F\in\mathcal A`$. Fix an integer $`L_0\ge 20rk`$. Call a pair rich if its link has a matching of size at least $`L_0`$, and a triple rich if its link has a matching of size at least $`rL_0`$.

We can extend up to $`2k`$ rich pairs and triples to edges introducing no extra intersections and avoiding any additional prescribed set of at most $`rk`$ vertices outside the specified intersections. Indeed, choose the extensions successively, avoiding all specified vertices and all earlier extensions when choosing new points. Fewer than $`L_0`$ vertices are forbidden, so a link matching always suffices. Conversely a family of $`j`$-sets with bounded matching number and fixed $`j\ge1`$ has a bounded vertex cover, the union of a maximal matching, and hence size $`O(N^{j-1})`$.

Let $`G`$ be the graph of rich pairs. For every vertex $`v`$ let $`G_v`$ consist of those edges $`xy`$ of $`G`$ outside $`\{v\}\cup N_G(v)`$ for which $`\{v,x,y\}`$ is rich. Then

```math
\Delta(G)\le d,\qquad \nu(G_v)\le d-\deg_G(v),\qquad
e(G_v)\le M-d\deg_G(v).
\tag{1}
```

In fact the rich pairs at $`v`$ together with rich triples from a matching in $`G_v`$ would extend to a linear star. The last bound follows from part 1 of the graph bound.

**Counting lemma.** Suppose $`m\le U\le M`$ and $`e(G_v)\le U`$ for every $`v`$. Then

```math
|\mathcal A|\le U\binom Nt+O(N^{t-1}).
\tag{2}
```

If $`U`$ is an integer and $`|\mathcal A|\ge U\binom Nt-O(N^{t-1})`$, there is a graph $`H\subseteq G`$ with $`U`$ edges such that $`G_v=H`$ for all but $`O(1)`$ vertices. Graphs in the equality here have the common ambient vertex set. The constants may depend on $`r,k,L_0`$ and the constant in the assumed lower bound.

## Proof of the counting lemma

Write $`g=e(G)`$. First we show

```math
|\mathcal A|\le \frac{1}{t}\binom{N-3}{t-1}\sum_v e(G_v)
      +\mathbf 1_{\{r=4\}}\binom g2+O(N^{t-1}).
\tag{3}
```

For each $`v`$ its link has a cover $`C_v`$ of at most $`(r-1)d`$ vertices, excluding $`v`$. For an edge $`F`$ let each vertex $`v\in F`$ point to one member of $`C_v\cap F`$. There are boundedly many patterns on the $`r`$ positions. The graph $`K`$ of possible mutual choices, $`xy\in K`$ if $`y\in C_x`$ and $`x\in C_y`$, has bounded degree.

In a fixed pattern, specify all vertices of indegree zero and one vertex from each component which is just a directed cycle. Following arrows now gives only bounded choices for all remaining positions. If at least three positions were left unspecified, the count is $`O(N^{r-3})`$. Otherwise a component with a tree attached uses up both unspecified positions in its directed cycle, so that all remaining vertices point directly at that mutual pair. A bare cycle of length $`j`$ uses $`j-1`$ unspecified positions. As $`r\ge4`$, the only other possibility is two mutual pairs when $`r=4`$.

In the first pattern, call the mutual pair $`xy`$ and the other $`t`$ vertices leaves. A specified leaf $`v`$ leaves boundedly many choices for $`xy`$, since one endpoint belongs to $`C_v`$ and the other is its neighbor in $`K`$.

* A nonrich triple $`\{x,y,v\}`$ costs $`O(N^{r-4})`$ edges for each such choice, or $`O(N^{r-3})`$ in all.
* If $`v`$ is adjacent in $`G`$ to $`x`$ or $`y`$, first specify another leaf, possible as $`t\ge2`$. Then $`xy`$ and $`v`$ have boundedly many choices, again giving $`O(N^{r-3})`$ edges.
* If $`xy`$ is not rich, take a cover of its link of size at most $`t(L_0-1)`$. Every remaining leaf lies in the cover. Otherwise that cover would meet every member of the link matching of its rich triple, impossible. Thus there are boundedly many choices per edge of $`K`$, or $`O(N)`$ overall.

Each remaining edge now supplies $`t`$ incidences of a leaf $`v`$ and a pair $`xy\in G_v`$. Each incidence accounts for at most $`\binom{N-3}{t-1}`$ edges. In the two-pair pattern, if one pair is not rich the other pair must meet a bounded cover of its link. This costs $`O(N)`$ by bounded degree in $`K`$. If both pairs are rich the term $`\binom g2`$ suffices. These estimates prove (3).

By (1) and $`M-U\le l=d/2`$,

```math
U-e(G_v)\ge \max(0,d\deg_G(v)-l)\ge (d/2)\deg_G(v).
```

Thus $`\sum_v (U-e(G_v))\ge dg`$. When $`r=4`$, we have $`g\le dN/2`$, so for $`N\ge9`$

```math
\binom g2\le\frac34\,\frac{N-3}{2}dg .
```

In either case at least a quarter of the loss from the sum of deficits survives in (3). Since $`(N/t)\binom{N-3}{t-1}=\binom Nt+O(N^{t-1})`$, we get (2). Under the lower bound we get $`\sum_v(U-e(G_v))=O(1)`$ and $`g=O(1)`$.

Finally put $`p_e=|\{v:e\in G_v\}|/N`$ for each rich pair. The surviving first pattern above gives

```math
|\mathcal A|\le \sum_{e\in G}\binom{Np_e}{t}+O(N^{t-1}),
\qquad \sum_e p_e\le U.
```

The two-pair term is now bounded. It follows that $`\sum_e p_e^t\ge U-O(1/N)`$. Since $`p-p^t\ge p(1-p)`$ on $`[0,1]`$, each $`p_e`$ is within $`O(1/N)`$ of zero or one. There are only boundedly many, so for large $`N`$ exactly $`U`$ are near one. These pairs constitute $`H`$ and the union of all exceptional vertex sets has bounded size.
