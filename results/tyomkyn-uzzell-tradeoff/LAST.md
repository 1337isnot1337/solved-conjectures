# Exact twin count with two growing families of words

This proves the remaining triangle-free range of [Tyomkyn and Uzzell, Question 5.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22). Together with the [first](EXACT.md) and [middle](HALF.md) ranges and the [endpoints](TWO.md), it gives the exact integer minimum in rank two for every fixed coefficient in the question and all sufficiently large orders. The results here concern the triangle-free case only.

A **single** vertex has no other vertex with the same open neighborhood. Write $`S`$ for the maximum number of singles in a maximal triangle-free graph on $`n`$ vertices of deficit at most $`D_*`$, where deficit means $`t(n)`$ minus the number of edges. Set

```math
 \begin{gathered}
  3/4\lt c<1,\quad L=\log_2 n,\quad \ell=\lfloor L\rfloor,\quad
  m=\lfloor 2cL\rfloor,\quad D_*=\lfloor cnL\rfloor,\quad t(n)=\lfloor n^2/4\rfloor,
  \\ \sigma(x,u)=\begin{cases}x&x\le u,\\ u-1&x>u.\end{cases}
 \end{gathered}
```

The function $`\sigma`$ counts the most unrepeated words among $`x`$ words from an alphabet of size $`u`$. All parameters over which we maximize are integers.

## Formula

Use $`k\in\{m,m+1\}`$, $`p\in\{\ell-1,\ell\}`$ and $`q=k-p`$. Write

```math
 \begin{gathered}
 u=2^p,\quad v=2^q,\qquad U_i=2^{p-1}(1+2^{-i}),\quad V_j=2^{q-1}(1+2^{-j}),
  \\ n/3\le X\le 2n/3,\qquad Y=n-k-X,\qquad D_0=t(n)-XY-pq-k.
 \end{gathered}
```

**Theorem.** For fixed $`3/4\lt c<1`$ and all sufficiently large $`n`$, $`S`$ equals the largest of the following candidates. Thus the minimum number of vertices having a twin is $`n-S`$.

* **Stars.** For $`0\le i<p`$, $`0\le j<q`$ include

```math
        2k+\sigma(X-q,U_i)+V_j-1
            \quad\text{if}\quad D_0-i-j\le D_* .                     \tag{1}
```

* **Extra words.** For $`k=m`$ and $`0\le g\le\min(u-1,\lfloor n/8\rfloor)`$ include

```math
        2k+g+\sigma(X-q-g,u)+v-1
          \quad\text{if}\quad
        D_0+g(v/2-1)+\lceil\log_2(g+1)\rceil\le D_* .                 \tag{2}
```

Only $`O(L^2)`$ integer interval evaluations are needed given $`n,m,D_*`$. For fixed $`i,j`$ or $`g`$, the constraint on $`X`$ is a quadratic inequality, and the best choice in its interval is the point nearest the capacity plus $`q`$ or $`q+g`$, respectively. In (2) the feasible intervals are nested as $`g`$ increases. Up through the last $`g`$ with right endpoint at least $`u+q+g`$, the variable part of the best score is $`u+g`$ or $`u+g-1`$, hence nondecreasing. Beyond that point it is the right endpoint minus $`q`$, hence nonincreasing. Binary search and checking both sides of this change suffice, including $`g=0`$ if the first range is empty.

## 1. Attainment

All feasible choices satisfy $`X,Y=n/2+O(\sqrt n)`$ and, in (2), $`g=O(n/v)=o(\sqrt n)`$. This follows on completing the square since $`k\ge 2cL-1`$ and $`v`$ has order $`n^{2c-1}`$. Thus the core parts below have linear size, and the second part can always hold the full second alphabet with room for repetitions.

**Stars.** Use the [binary construction](BINARY.md) with core parts of sizes $`X-q,Y-p`$. There are $`p`$ outside edges for the first part and $`q`$ for the second. In each group mark one endpoint per edge. Add a star of $`i`$ edges on the first group's marked vertices and one of $`j`$ edges on the second group's marked vertices. Each group is still bipartite. Fix a two-coloring in each group and across the groups join exactly the vertices of opposite colors. This gives a perfect matching for every pair of edges from opposite groups and creates no triangle.

A core vertex takes one endpoint of each edge of its own group. The set of marks taken must be independent in the star. Thus the alphabet sizes are $`U_i,V_j`$. Use as many unrepeated words as possible, including the zero word and all one-mark words among the words used. The initial deficit is $`D_0-i-j`$. As in Section 1 of the binary construction, all nonedges incident to the core are blocked. Greedy saturation outside the core preserves the distinctions on the core and gives at least the number of singles in (1).

**Extra words.** Take two independent sides of orders $`X,Y`$ and an exceptional set split into $`P,Q`$ of orders $`p,q`$. A word is the set of neighbors of a vertex in the exceptional set. Join vertices across the two sides precisely when their words are disjoint.

* On the first side take $`X-q-g`$ words contained in $`P`$, maximizing the number unrepeated. Include the empty word, all singletons and all pairs among the words used. Take also all $`q`$ singleton words in $`Q`$.
* On the second side take all $`v`$ words contained in $`Q`$, repeating just the empty word to reach $`Y-p`$ vertices. Take also all $`p`$ singleton words in $`P`$.
* Fix $`z\in Q`$, put $`l=\lceil\log_2(g+1)\rceil`$ and choose $`l`$ coordinates in $`P`$. Complete the first side with $`g`$ words formed by adjoining to $`\{z\}`$ distinct nonempty subsets of those coordinates. Use all $`l`$ singletons among the chosen subsets, possible since $`l\le g\le 2^l-1`$.
* Inside the exceptional set use the complete bipartite graph between $`P,Q`$ with just the $`l`$ edges from $`z`$ to the chosen coordinates removed.

Every word is independent. The graph is triangle-free, and saturation follows from the empty and singleton words on both sides, with the pairs and the extra words witnessing nonedges inside the exceptional set. The empty words distinguish the sides from each other and from the exceptional vertices. Singleton words distinguish the exceptional vertices. This gives exactly the score in (2). With no extra words the deficit would be $`D_0`$. To check the change at fixed $`X,Y`$, observe that each pure first-side word in $`P`$ loses as many cross edges to the second side's singletons in $`P`$ as it has neighbors in $`P`$. The same cancellation applies to the $`P`$-part of every extra word. Its $`z`$ costs $`v/2`$ cross edges and gives one edge back. The remaining cost is the $`l`$ deleted edges.

## 2. Minimum exceptional sets and two auxiliary graphs

Take a maximizing graph $`G`$. We use the [two-part estimates](TWO.md) and work throughout for fixed $`c`$ along arbitrary sequences of orders tending to infinity. A polylogarithmic quantity is bounded in absolute value by a fixed power of $`L`$ times a constant. Put

```math
                      v_0=2^{m-\ell}=\Theta(n^{2c-1}).
```

In particular $`v_0`$ dominates $`\sqrt n`$ times any fixed power of $`L`$. Balancing $`X,Y`$ in (1) for $`k=m,i=j=0`$ is affordable since $`t(n)-t(n-m)-m\le mn/2`$. The two choices of $`p`$ give

```math
        S\ge n/2+v_0-O(L),\qquad S\ge 2^{\ell-1}+2v_0-O(L).        \tag{3}
```

Take a partition into two independent sides and a minimum possible number $`k`$ of exceptional vertices. There is such a partition with at most $`m+1`$ exceptions by [Section 2 of the first exact result](EXACT.md), which uses only the bound (8) of the two-part estimates to construct the partition. Let $`X,Y`$ now be the side sizes. Both are $`n/2+O(\sqrt{nL})`$ and there are $`O(nL)`$ missing cross pairs by counting the edges incident to the exceptions. As in that result, cross adjacency is exactly disjointness of words, and equal words on one side give twins.

Split the exceptional set into $`P,Q`$ of sizes $`p,q`$, to be chosen below. On the first side put the vertices with words contained in $`P`$ into $`A_0`$ and the others into $`A_1`$. On the second side put the vertices with words contained in $`Q`$ into $`B_0`$ and the others into $`B_1`$. Define

```math
  d=|A_1|,\quad h=|B_1|,\quad
  a=\#\{\text{distinct words in }A_0\},\quad b=\#\{\text{distinct words in }B_0\}.
```

For these parameters again use $`u=2^p,v=2^q`$. Let

```math
 H=G[P\cup B_1],\qquad J=G[Q\cup A_1].
```

The minimum vertex cover sizes of $`H,J`$ are $`p,q`$. Indeed $`P,Q`$ are covers, and a smaller cover in $`H`$ would let its complementary independent set join $`B_0`$, decreasing $`k`$ with the first side unchanged. The same works in $`J`$. Neither graph has isolates by the definitions and minimality.

The vertices of $`A_0`$ see all of $`B_0`$, no vertex of $`J`$ and a maximal independent set of $`H`$. Indeed $`B_0`$ has no edges to $`H`$, so any missing neighbor there must be blocked within $`H`$. Interchange the roles for $`B_0`$. Write $`R_A`$ for the sum over $`A_0`$ of $`h`$ minus the size of its neighborhood in $`H`$ and $`R_B`$ for the analogous sum over $`B_0`$ using $`d,J`$. Both are nonnegative by the cover numbers. With $`W=e(H,J)-hd`$ we have the exact identity and bound

```math
  D=t(n)-XY-e(H)-e(J)-W+R_A+R_B,\qquad W\le\min(pd,qh).          \tag{4}
```

For the bound, the neighbors in $`J`$ of each vertex of $`H`$ form an independent set of size at most $`d`$, and conversely. Also $`e(H)\le p(p+h)`$ and $`e(J)\le q(q+d)`$.

## 3. Two counting facts

Here are the precise consequences about $`H`$ that we need. They also hold with the roles of the sides exchanged.

**Many maximum sets.** Suppose $`p\to\infty`$ and the number $`N`$ of maximum independent sets of $`H`$ satisfies $`N\ge(1/2-o(1))u`$. Let $`U,I`$ be their union and intersection. Then $`|H|-|U|\le1`$, since otherwise all maximum sets avoid at least two fixed vertices of a minimum cover and are determined by their trace on the remaining cover vertices. By the [union and intersection inequality](EXACT.md) we have

```math
                 |H|-|I|\le 2p-(|H|-|U|).
```

If $`N>u/2`$, every vertex belongs to $`U`$. Then $`I`$ is empty because it could contain only isolates, so $`h\le p`$.

If $`h>p`$, exactly one vertex $`y`$ is outside $`U`$. There are at least $`h-p+1`$ vertices in $`I`$, all leaves with neighbor $`y`$. Here $`y\in P`$, since otherwise all these leaves are in $`P`$ and replacing them in the cover by $`y`$ gives a smaller cover. Any independent set containing $`y`$ falls short of maximum by at least $`h-p`$, by exchanging it for those leaves. Consequently

```math
          R_A\ \ge\ (h-p)(a-u/2)\qquad\text{if }h>p,             \tag{5}
```

since at most $`u/2`$ distinct words omit $`y`$.

**Fitting a star.** Under the same density assumption there is an integer $`0\le i<p`$ with

```math
               a\le U_i,\qquad e(H)-R_A\le p+i                 \tag{6}
```

if either $`N>u/2`$ or every coordinate in $`P`$ occurs on $`A_0`$. To see this let $`z=e(H)-p\ge0`$. We have $`a\le N+R_A`$ because each different word gives a different maximal independent set, and each smaller one costs at least one. Also $`a\le u`$. By the [maximum-set bound](TWO.md), $`N\le 2^{p-1}(1+2^{-z})`$. When $`z<p`$, take $`i=\max(0,z-R_A)`$. For $`R_A<z`$ the increase in capacity is $`2^{p-1-z}(2^{R_A}-1)\ge R_A`$.

When $`z\ge p`$, integrality gives $`N\le u/2`$, so we may assume all coordinates in $`P`$ occur. Apply the argument for $`z\ge b`$ in [Section 6 of the middle range](HALF.md), with cover size $`p`$. Its graph argument uses just triangle-freeness, the cover size and $`N\ge(1/2-o(1))u`$. It gives a vertex of degree $`z+1`$ whose deletion leaves a matching of size $`p-1`$ and isolates. The vertex lies in $`P`$ since a vertex in $`B_1`$ has degree at most $`p`$. Thus some neighborhood from $`A_0`$ contains it as required in the last step of that argument. Explicitly, if it touches $`i`$ matching edges and has $`l`$ leaf neighbors, then $`l\ge1`$, $`a\le 2^{p-1}+2^{p-1-i}`$ and $`R_A\ge l-1`$. This proves (6).

## 4. The extra coordinate

First suppose $`k=m+1`$. Use the specific partition constructed by enlarging the two high-degree sides in [Section 2 of the first exact result](EXACT.md). Its exceptional set has size at most $`m+1`$, so is minimum. In the notation of [the two-part estimates](TWO.md), (6) there gives $`|\Delta|=O(L^6)`$ and $`C=O(L^{12})`$ since $`D_*<nk/2`$. Put the remaining exceptions from $`Z_B`$ in $`Q`$ and all others in $`P`$. Take the original $`A`$ side to have at least as many singles as the original $`B`$ side. Then $`X,Y=n/2+O(L^6)`$ and $`d,h`$ are polylogarithmic. In fact the original $`A`$ avoids $`Z_B`$, and any original $`B`$-vertex meeting $`P`$ must meet $`M`$ and therefore miss at least one original $`A`$-vertex. Only polylogarithmically many vertices were added to the sides.

The two-part estimates give $`p\ge p_A\ge L-1-o(1)`$. Also $`q\ge m-\ell`$ since (3) forces $`b\ge v_0`$ minus a polylogarithmic error. Hence $`\ell-1\le p\le\ell+1`$ and $`v=\Theta(v_0)`$. In this case $`D_*=mn/2+n/2-O(L^{12})`$, again by the deficit inequality there.

We show that $`a-u/2`$ and $`b-v/2`$ both dominate every fixed power of $`L`$. For either $`(p',q')=(p-1,q)`$ or $`(p,q-1)`$ use the construction in (2) with $`k'=m`$, $`X'=\lceil n/2+\sqrt n/10\rceil`$ and $`g'=\lfloor n/(10v)\rfloor`$. The construction works also if an auxiliary length is outside the listed choices of $`p`$, since $`2^{p'}=\Theta(n)`$ and $`2^{q'}=\Theta(v_0)`$. The cost beyond $`mn/2`$ is at most $`n/100+n/20+o(n)`$. Also $`X'-q'-g'>n/2`$. Thus

```math
 S\ge \min(n/2,2^{p'})+2^{q'}+g'-O(1).
```

On the other hand $`S\le a+b`$ plus a polylogarithmic error, with $`a\le\min(n/2,u)`$ plus such an error and $`b\le v`$. The first choice rules out $`p=\ell+1`$ since then $`u/2\ge n/2`$. For the remaining $`p`$ it proves the claim for $`a`$, and the second choice proves it for $`b`$.

By (4), $`R_A+R_B`$ is polylogarithmic, since $`t(n)-t(n-k)\ge nk/2-O(L^2)`$. Thus the numbers of maximum independent sets exceed $`u/2,v/2`$ respectively. Section 3 gives $`h\le p,d\le q`$ and choices of $`i,j`$ in (6) and its counterpart. Now (4) implies $`D_0-i-j\le D_*`$ since $`W\le pq`$. The second core $`B_0`$ has a repeated word, so contributes at most $`V_j-1`$ singles. The first core $`A_0`$ contributes at most $`\sigma(X-d,U_i)`$. As $`d\le q`$ we have

```math
             d+\sigma(X-d,U_i)\le q+\sigma(X-q,U_i)
```

because increasing the first argument of $`\sigma`$ by one adds at most one. Including the other $`h+k`$ vertices gives (1) as an upper bound.

## 5. Splitting the coordinates when at most m are available

For $`k\le m`$ take any minimum partition, putting more singles on the first side in case of inequality. Put in $`Q`$ just those exceptional vertices having at least $`v_0/L^3`$ neighbors on the second side. Thus $`h=O(v_0/L^2)`$. Each vertex of $`A_1`$ misses at least $`v_0/L^3`$ vertices of the second side. Consequently

```math
          d=O(nL^4/v_0)=o(\sqrt n),\qquad h=o(v_0).
```

By (3) we have $`a\ge n/4-o(n)`$, so $`p\ge L-O(1)`$. It follows that $`v=O(v_0)`$, and therefore $`a\ge n/2-O(v_0)`$. Also $`b\ge v_0-o(v_0)`$ by (3) and $`X=n/2+O(\sqrt{nL})`$. Hence $`p\ge\ell-1`$ and $`q\ge m-\ell`$. If $`k<m`$, the only possibility is $`p=\ell-1,q=m-\ell`$, contradicting the second lower bound of (3) since $`S\le u+v+d+h+k`$.

Thus $`k=m`$ and $`p=\ell-1`$ or $`\ell`$. In both cases

```math
               b\ge v-o(v),\qquad a-u/2\ge v-o(v).              \tag{7}
```

For $`p=\ell-1`$, the second bound of (3) and $`a\le u,b\le v`$ give $`a\ge u-o(v), b\ge v-o(v)`$. For $`p=\ell`$, we have $`v=v_0`$ and $`2^{\ell-1}=u/2`$, so use the second bound of (3) for $`a`$ and the previous estimate for $`b`$.

Each coordinate of $`P`$ thus occurs on at least $`v-o(v)`$ vertices of $`A_0`$. Each vertex of $`B_1`$ misses at least that many cross pairs incident to it. This sharpens the earlier bound to $`h=O(nL/v)=o(\sqrt n)`$. Also $`Q`$ is independent since an edge would exclude a quarter of its subsets from the words in $`B_0`$. Thus $`d\ge q`$ by the independence number of $`J`$.

We record a cost bound. Write $`r_J`$ for the number of vertices of $`A_1`$ with at least two neighbors in $`Q`$. Then

```math
 \begin{aligned}
 R_B&\ge (d-q)v/2+r_J v/4-(v-b)d,
  \\ e(J)&\le d+q r_J .
 \end{aligned}                                                   \tag{8}
```

Indeed the shortfall for a word $`T\subseteq Q`$ is the number of $`A_1`$ words meeting $`T`$ minus $`|T|`$. This is nonnegative even for unused words, since $`T`$ together with the nonneighbors in $`A_1`$ is independent in $`J`$. Summing over the full cube, a singleton trace from $`A_1`$ meets half the words and a larger trace meets at least three quarters. Drop the absent words at cost at most $`d`$ each. This proves (8). If $`P`$ is independent, the analogous bounds hold for $`R_A,e(H)`$ with parameters $`h,p,u,a,r_H`$.

Let $`X_0`$ be the largest integer $`X`$ with $`D_0\le D_*`$ for these $`p,q`$, and let $`x_0=X_0-q`$. We have $`X_0\ge\lceil(n-m)/2\rceil`$ and $`X_0=n/2+O(\sqrt n)`$.

## 6. Room on the first side

Treat $`p=\ell`$ and $`x_0<u`$. By the star candidate with no added edges we have $`S\ge x_0+v+2m-1`$. Since $`B_0`$ has a repeated word,

```math
       S\le X+h+b+m-1,\qquad X\ge X_0+p-h+v-b.               \tag{9}
```

Thus $`v-b=O(\sqrt{nL})`$. We claim that

```math
            R_A+R_B=o(v)\big(1+(h-p)_+\big),                 \tag{10}
```

where $`s_+=\max(s,0)`$. Indeed by (4) the shortfalls are at most

```math
    XY-X_0(n-m-X_0)+O(\sqrt n+L(d+h+L)).
```

Here the slack at $`X_0`$ is $`O(\sqrt n)`$ by the failure of the quadratic inequality one step farther. The displayed difference of products is at most $`O(\sqrt n)(h-p)_+`$ by (9) and concavity. As $`d,h=o(\sqrt n)`$ and $`\sqrt n L=o(v)`$, this proves (10). The same estimates give $`R_A+R_B=o(n)`$ using $`h=o(\sqrt n)`$ in the bound before (10).

There are at least $`a-R_A\ge n/2-o(n)\ge (1/2-o(1))u`$ maximum independent sets in $`H`$. By (5) and (7), $`h>p`$ would force $`R_A\ge (h-p)(v-o(v))`$, contradicting (10). Thus $`h\le p`$ and $`R_B=o(v)`$. In (8) the error $`(v-b)d`$ is $`o(v)(1+d-q)`$ since $`v-b=O(\sqrt{nL})`$ and $`q=O(L)`$. We conclude $`d=q,r_J=0`$. Therefore $`J`$ is a matching, since $`Q`$ is independent and all its vertices are nonisolated.

Use (6) to obtain $`i`$ for $`H`$, possible by (7). Since $`W\le pq`$, (4) gives $`D_0-i\le D_*`$. We have $`a\le X-q`$ and $`S\le a+v-1+2m`$, hence $`a\ge x_0`$. Replace $`X`$ by $`a+q`$ in the candidate. The product of the two part sizes cannot decrease because $`X_0\le a+q\le X`$ and $`X_0`$ is at or to the right of the center. The word bound $`a\le U_i`$ now gives a candidate (1) at least as large as $`S`$.

## 7. Near the capacity of the first side

In the remaining cases $`p=\ell-1`$ or $`p=\ell,x_0\ge u`$. We have

```math
           S\ge u+v+2m-O(L).
```

This follows from (3) in the first case and from (1) at $`X_0`$ with $`i=j=0`$ in the second. Write

```math
         \delta=u-a,\qquad \epsilon=v-b.
```

Then $`\delta+\epsilon\le d+h+O(L)=o(\sqrt n)`$. Thus $`P`$ also is independent, so $`h\ge p`$. Put $`g=d-q,w=h-p`$, both nonnegative. We have

```math
          S\le 2m+g+w+\sigma(X-q-g,u)+v-1-\epsilon.            \tag{11}
```

We will fit this score with (2), writing $`D_0(X)`$ for the base deficit as a function of $`X`$. The two copies of (8), (4) and $`W\le qh`$ give

```math
 \begin{aligned}
 D\ \ge\ &D_0(X)+g(v/2-1)+w(u/2-1-q)
  \\ &+r_H(u/4-p)+r_J(v/4-q)-\delta h-\epsilon d .
 \end{aligned}                                                 \tag{12}
```

First suppose $`w+r_H>0`$. Use $`g'=g+w`$ and $`X'=X+w`$ in (2), keeping $`X'-q-g'=X-q-g`$. This meets (11). To see feasibility, shifting $`X`$ by $`s=o(\sqrt n)`$ changes $`D_0`$ by $`O(\sqrt{nL})|s|`$ since $`X=n/2+O(\sqrt{nL})`$. Both error products in (12) are $`o(n)`$, while the terms with $`w,r_H`$ give at least a positive constant times $`n(w+r_H)`$. This covers the shift, $`w(v/2-1)`$ and $`\lceil\log_2(g'+1)\rceil`$. All these choices of $`g',X'`$ and those below are within the stipulated ranges since $`g,w=o(\sqrt n)`$.

Hence assume $`w=r_H=0`$. Then $`H`$ is a matching of size $`p`$, so $`R_A=0`$ and the error $`\delta h`$ in (12) can be dropped. Put $`s=\min(g,\epsilon)`$. If $`s+r_J>0`$ use $`g'=g-s,X'=X-s`$. This meets (11) because $`s\le\epsilon`$. It is feasible since

```math
                  \epsilon d=\epsilon(q+g)=o(v)(1+s).
```

Indeed $`\epsilon q=o(v)`$, and $`\epsilon g=s\max(\epsilon,g)`$. The savings $`s(v/2-1)+r_J(v/4-q)`$ absorb this error, the shift of $`X`$ and the logarithm.

Only $`s=r_J=0`$ remains. If $`g=0`$, $`J`$ too is a matching and (4) suffices with $`g'=0,X'=X`$. So suppose $`g>0`$ and $`\epsilon=0`$. In this case $`R_B\ge gv/2`$ by (8), and $`J`$ consists of disjoint stars centered at $`z\in Q`$, with $`1+g_z`$ leaves, where $`\sum_z g_z=g`$. By (4),

```math
       D\ge D_0(X)+g(v/2-1)+pq-W .                             \tag{13}
```

If any two leaves of the same star are twins, we can subtract at least one from (11). Use $`g'=g-1,X'=X-1`$, since $`v/2-1`$ covers the shift and logarithm.

Finally suppose the leaves of each star all have distinct neighborhoods. For each $`z`$, let $`l_z`$ count the edges of the matching $`H`$ with neither endpoint adjacent to $`z`$. On any matching edge each leaf at $`z`$ sees precisely one endpoint. It sees at most one by triangle-freeness. If it saw neither, both missing adjacencies would have to be witnessed by $`z`$ since neither endpoint sees $`B_0`$, the leaf has no neighbor on its own side, and $`H`$ is a matching. This would give a triangle. If $`z`$ sees one endpoint, the leaf's choice is forced to be the other one. The neighbors of all these leaves in $`B_0`$ coincide, since their traces in $`Q`$ are all $`\{z\}`$. Thus $`1+g_z\le2^{l_z}`$. Counting edges from $`J`$ into $`H`$ gives

```math
          pq-W=\sum_z l_z\ge\left\lceil\log_2(g+1)\right\rceil ,
```

using $`\prod_z(1+g_z)\ge1+\sum_z g_z`$. By (13) the candidate $`g'=g,X'=X`$ is feasible. This proves the upper bound in the last case and completes the theorem.
