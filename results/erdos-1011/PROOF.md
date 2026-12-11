# An exact formula for triangle thresholds with a chromatic constraint

**General results for [Erdős #1011](https://www.erdosproblems.com/1011).** The formula is a finite maximum over data depending only on the number of colors. Its cost in that parameter is large. No independent review or formal verification is claimed. See the [source and overlap audit](PRIOR.md).

Write $`\chi`$ for chromatic number and $`\tau(G)`$ for the minimum number of **vertices** whose removal makes a graph bipartite. Write $`T(m)=\lfloor m^2/4\rfloor`$ for nonnegative integers $`m`$. All graphs are finite, simple and undirected.

Let $`M_r(n)`$ be the maximum number of edges of a triangle-free graph on $`n`$ vertices with $`\chi\ge r`$, using $`-1`$ for an empty class. Then the answer in the threshold convention is $`f_r(n)=M_r(n)+1`$. For $`0\le r\le 2`$ use $`T(n)`$ for the maximum when $`n\ge r`$, and $`-1`$ otherwise, with the empty graph assigned chromatic number zero. Henceforth $`r\ge 3`$.

## 1. A one-vertex interval for the linear coefficient

Define $`h(k)`$ to be the least order of a triangle-free graph with chromatic number at least $`k`$. Set $`h=h(r-2)`$ and $`d=h+1`$. Simonovits's parameter $`g(r)`$ is the minimum of $`\tau(G)`$ over triangle-free graphs with $`\chi(G)\ge r`$. Then

```math
h\le g(r)\le h+1.
```

Indeed, deleting a set $`S`$ to leave a bipartite graph gives $`\chi(G)\le \chi(G[S])+2`$. For the converse start with a witnessing graph $`H`$ on $`h`$ vertices. The Mycielskian $`\mu(H)`$ keeps $`H`$, adds one independent shadow per vertex, joins each shadow to all original neighbors of its original, and adds an apex adjacent precisely to the shadows. This preserves triangle-freeness and raises the chromatic number by one. For the lower bound on colors, in any coloring replace the color of each original sharing the apex color by the color of its shadow. Those originals are independent and all replacements avoid the apex color. For the upper bound copy the original colors onto the shadows and use a new apex color.

In $`\mu(\mu(H))`$ delete the original vertices and the first apex. The first shadows together with the **second apex** are independent, as are the second shadows. The part sizes are $`h+1`$ and $`2h+1`$. This proves the upper bound. It also gives, for $`n\ge 5d`$,

```math
M_r(n)\ge T(n-d)+9e(H)-2h^2+2h\ge T(n-d)-2h^2.
```

To see this, an application of $`\mu`$ changes order and size from $`(v,e)`$ to $`(2v+1,3e+v)`$. The twice-applied graph has $`9e(H)+5h+1`$ edges. Add vertices to the two independent parts, joined to the entire opposite part and to no deleted vertex, until the parts are balanced. The correction to the product of their sizes stays equal to $`9e(H)+5h+1-(h+1)(2h+1)`$.

No unknown infinite parameter is needed to compute $`h`$. Starting at a single vertex, $`k-1`$ iterations give a witness on $`2^k-1`$ vertices, so bounded tests of adjacency matrices and colorings suffice.

## 2. The finite formula

The following list depends on $`r`$ alone. Its generation does not use $`n`$.

1. For $`0\le s\le 5d`$ take every triangle-free graph $`F`$ on $`S=\{1,\ldots,s\}`$.
2. Choose two families $`\mathcal A,\mathcal B`$ of **distinct nonempty** independent subsets of $`F`$. The same set may occur on opposite sides. Form a graph with $`F`$ and two new independent parts. The left part contains a vertex for each member of $`\mathcal A`$ and the right one a vertex for each member of $`\mathcal B`$. Each vertex has its specified neighborhood in $`S`$. Join two vertices in opposite parts exactly when their sets are disjoint.
3. Independently on each side include zero or one additional vertex of empty neighborhood in $`S`$, using the same cross-edge rule. Let $`u,v`$ be the two part sizes. Retain this record only if the graph so obtained has chromatic number at least $`r`$. This test is finite, on at most $`s+2^{s+1}`$ vertices. It can be performed simply by testing all assignments from $`r-1`$ colors.
4. Store just $`(s,u,v,c)`$ where

```math
c=e(F)+\sum_{A\in\mathcal A}|A|+\sum_{B\in\mathcal B}|B|
-\#\{(A,B)\in\mathcal A\times\mathcal B:A\cap B\ne\varnothing\}.
```

For a query $`n`$ discard records with $`n\lt s+u+v`$. In each remaining record put

```math
m=n-s,\qquad a=\min(m-v,\max(u,\lfloor m/2\rfloor)).
```

**Exact formula at every order.**

```math
M_r(n)=\max\bigl(\{-1\}\cup\{a(m-a)+c:\text{remaining records}\}\bigr).
```

The list can be very large. The distinction from enumerating graphs of order $`n`$ is that a single list answers **every** order, by comparisons and quadratic evaluations. The proof gives a construction for every maximizing record.

### Proof of the formula

Each record gives a triangle-free graph. A triangle through one new vertex would require an edge inside its specified independent set. A triangle through two new vertices would require intersecting sets on an edge. There is no triangle within the two parts. Allow extra empty-neighborhood vertices on either side. They retain all existing edges and do not decrease chromatic number. The total number of edges is the product of the part sizes plus $`c`$. Maximizing the product with lower bounds $`u,v`$ gives the displayed choice of $`a`$. This proves attainability.

For the reverse bound take a maximizing graph $`G`$ when the class is nonempty. For any edge $`xy`$ the open neighborhoods of its endpoints are disjoint independent sets. Hence $`\deg(x)+\deg(y)\le n-\tau(G)`$. Summing and using Cauchy–Schwarz gives

```math
4e(G)^2/n\le\sum_x\deg(x)^2\le (n-\tau(G))e(G).
```

Thus $`e(G)\le n(n-\tau(G))/4`$. If $`n\ge 5d`$, Section 1 and $`4T(n-d)\ge(n-d)^2-1`$ imply

```math
\tau(G)\le 2d+\frac{8h^2+1-d^2}{n}\le 5d.
```

For $`n\lt 5d`$ the same conclusion is immediate.

Among all maximizers choose a partition $`S,P,Q`$ with $`P,Q`$ independent that minimizes $`s=|S|`$, then minimizes the number of edges from $`S`$ to $`P\cup Q`$. In particular $`s=\tau(G)`$. For every independent $`I\subseteq S`$,

```math
|N_P(I)|\ge |I|,\qquad |N_Q(I)|\ge |I|.
```

Otherwise exchange $`I`$ for its neighbors in the deficient part, obtaining a larger induced bipartite graph. Here $`N_P(I)`$ denotes the union of the neighborhoods in $`P`$.

A missing cross edge must have a common neighbor in $`S`$, since otherwise it could be added while preserving triangle-freeness. Consequently vertices in one part with the same neighborhood in $`S`$ are twins. If a nonempty set $`I`$ occurs twice in $`P`$, replace one occurrence by a vertex joined to all of $`Q`$ and nothing else. Removing one twin preserves chromatic number, since any coloring extends by copying its twin. The new vertex creates no triangle. At least $`|N_Q(I)|\ge |I|`$ cross edges are gained and just $`|I|`$ incident edges into $`S`$ are lost. An increase in edges contradicts maximality, and equality contradicts the last minimization. The same argument applies in $`Q`$.

Thus only empty neighborhoods can repeat. Compressing each nonempty **class of twins of empty neighborhood** to one vertex preserves chromatic number. This is precisely a retained record, and balancing it subject to its two lower bounds gives at least $`e(G)`$ edges. This proves the formula, including the empty-class case.

## 3. Sharp vertex stability

Here is an independent bound that controls the transition to the eventual formula. For an arbitrary triangle-free graph let $`S`$ be a smallest bipartizing deletion, $`s=|S|`$, $`F=G[S]`$ and $`\alpha=\alpha(F)`$. Take $`\alpha=0`$ for the empty graph. Then

```math
e(G)\le T(n-s)+s^2-(s-\alpha)^2.
```

**Proof.** Write the bipartite remainder as $`P,Q`$. Take a maximum matching in the bipartite graph between $`S`$ and $`P`$ and let $`P_0`$ be the matched vertices of $`P`$. Thus $`|P_0|\le s`$. Every subset of $`S`$ matchable into $`P`$ is matchable into $`P_0`$. Indeed, choose a matching of that subset minimizing its use of vertices outside $`P_0`$. From a used vertex outside $`P_0`$ follow the alternating path starting with this matching, alternating with the maximum matching. A terminal vertex in $`S`$ would give an augmenting path for the maximum matching. A terminal vertex in $`P`$ belongs to $`P_0`$ and switching the path reduces outside use.

For each $`q\in Q`$ its neighborhood in $`S`$ is independent. The exchange inequality from Section 2 applies to each subset of that neighborhood, so Hall's theorem matches it into $`P`$, hence into $`P_0`$. Each matched vertex is a nonneighbor of $`q`$ by triangle-freeness. Counting separately for each $`q`$, at least $`e(S,Q)`$ edges are missing from $`P_0\times Q`$. For each $`p\in P\setminus P_0`$, the exchange inequality into $`Q`$ gives at least $`|N_S(p)|`$ missing edges at $`p`$. These two counts are disjoint. Therefore

```math
e(G)\le |P||Q|+e(F)+e(S,P_0)\le T(n-s)+e(F)+s\alpha.
```

The complement of a maximum independent set in $`F`$ is a vertex cover of size $`s-\alpha`$, and each degree of $`F`$ is at most $`\alpha`$. Consequently $`e(F)\le(s-\alpha)\alpha`$, proving the bound.

**Corollary.** If $`n\ge 5k`$ and $`\tau(G)\ge k`$, the exact maximum is

```math
T(n-k)+k^2.
```

Indeed, $`(n-x)^2/4+x^2`$ decreases up to $`x=n/5`$. For $`k\le s\le n/5`$ use the bound just proved. For $`s\ge n/5`$ the degree-sum bound gives $`e(G)\le n^2/5`$, the minimum of the same quadratic. Take floors. For $`k>0`$ use a blow-up of the pentagon with consecutive sizes

```math
k,\ k,\ k,\ \lfloor(n-3k)/2\rfloor,\ \lceil(n-3k)/2\rceil .
```

All five sizes are at least $`k`$, so a surviving vertex in every part still gives a pentagon after fewer than $`k`$ deletions. Removing one size-$`k`$ part suffices. Summing the five products gives equality. For $`k=0`$ use a balanced complete bipartite graph.

### All equality cases for the deletion bound

For $`k\ge1`$ equality is attained precisely by pentagon blow-ups with consecutive class sizes

```math
k,\ p,\ b-q,\ a-p,\ q
```

where all five sizes are at least $`k`$, $`a+b=n-k`$, $`|a-b|\le1`$ and $`\min(p,q)=k`$. Thus two adjacent classes have size $`k`$. The other three need not have the special sizes used above.

First equality forces $`s=k`$. Write $`t=n-5k`$. If $`0\le t\le4`$ and $`s\ge k+1`$, the difference between the unrounded target and $`n(n-k-1)/4`$ is $`((5-t)k+t)/4\ge5/4`$. For $`t\ge5`$ use the corollary at $`k+1`$. The difference of the unrounded targets is $`(2t-5)/4\ge5/4`$. Either gap survives taking floors.

The strengthened bound forces $`S`$ to be independent. Put $`a=|P|`$ and $`b=|Q|`$. Equality in the counting argument makes the parts balanced and forces $`e(S,P_0)=k^2`$. Thus all $`k`$ vertices of $`P_0`$ see all of $`S`$. Any vertex of $`Q`$ seeing a vertex of $`S`$ misses all of $`P_0`$. Equality in the first missing-edge count forces it to see all $`k`$ vertices of $`S`$. Interchanging the parts gives the same conclusion in $`P`$.

Let $`p,q`$ count these common neighbors in $`P,Q`$. Both are at least $`k`$ by exchange. At least $`pq`$ cross edges must be missing, so the correction to the product is at most

```math
k(p+q)-pq=k^2-(p-k)(q-k).
```

Equality says exactly one or both factors vanish and all other cross edges are present. This is the claimed blow-up. Every class must have size at least $`k`$, since deleting any whole class suffices. Conversely the displayed sizes ensure the requisite deletion number, balanced product and exact correction.

## 4. An effective constant in Simonovits's formula

The least $`s`$ occurring among retained records equals $`g=g(r)`$. Each record witnesses $`g\le s`$. Conversely, in a graph witnessing $`g`$, keep a smallest deletion and complete all cross edges allowed by disjointness. Merge duplicate types on each side. This preserves the lower bound on chromatic number and yields a record at $`g`$. In particular one can decide between $`h`$ and $`h+1`$ by testing at order $`h`$ just the graphs $`F`$ with **all** independent sets, including the empty set, on each side. Adding the unused types preserves the induced witness.

Let $`C_r`$ be the largest $`c`$ among records with $`s=g`$. The list in Section 2 gives the exact value of this integer in finitely many operations depending only on $`r`$. Put

```math
N_r=\max\{5(g+1),\ g+2^{g+1},\ g+2((g+1)^2-C_r+1)\}.
```

For every $`n\ge N_r`$,

```math
f_r(n)=T(n-g)+C_r+1.
```

Each side of a record at $`g`$ has at most $`2^g`$ vertices, so a maximizing record fits with balanced parts. Records with larger deletions need care because a displayed deletion need not be minimum. Instead take the minimizing partition of an actual maximizer as in Section 2. If its minimum deletion is at least $`g+1`$, Section 3 bounds its edge count by $`T(n-g-1)+(g+1)^2`$. This is strictly smaller than the achieved value because $`T(m)-T(m-1)=\lfloor m/2\rfloor`$. Hence its minimum deletion is $`g`$, and Section 2 bounds it by the achieved value.

## 5. The six-color coefficient

**Claim.** $`g(6)=12`$. The minimum order of a triangle-free four-chromatic graph is 11, and the only possibility at order 11 is the Grötzsch graph $`\mu(C_5)`$ by [Chvátal's theorem](https://oeis.org/A292528). Section 1 therefore gives 11 or 12.

Suppose a deletion of 11 vertices leaves independent parts $`P,Q`$ in a triangle-free graph requiring six colors. The deleted graph needs at least four colors and thus is $`\mu(C_5)`$. Color its original pentagon with three colors and its shadows by their originals' colors. Give its apex a fourth color. Give every vertex of $`P`$ missing the apex that same fourth color. Any remaining vertex of $`P`$ sees the apex, hence no shadow, and sees at most two pentagon vertices since its neighborhood is independent. It can take a missing color among the first three. Color all of $`Q`$ with a fifth color, a contradiction.

The twice-iterated Mycielski construction from Section 1 gives $`M_6(n)\ge T(n-12)-40`$ for $`n\ge58`$. The [six-color proof](CONSTANT.md) improves this construction by four edges and proves that $`C_6=-36`$. Consequently the sharp threshold for $`n\ge372`$ is

```math
f_6(n)=T(n)-6n+1.
```

The proof of the coefficient $`g(6)`$ above is independent of the calculation of $`C_6`$. The [classification check](SIX.md) also recovers the minimality and uniqueness result used in the coefficient proof.
