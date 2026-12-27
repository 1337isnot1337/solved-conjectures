# Keeping isolated lengths with few edges

Part of the [power bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/POWER.md) for [Erdős 84](https://github.com/1337isnot1337/solved-conjectures/issues/820). This argument is independent of the estimates for one cut of a long cycle.

Let $`n`$ be sufficiently large. Put

```math
 L=\lceil\log_2 n\rceil,\quad k=\lceil\sqrt L\rceil,\quad
 r=2^k,\quad B=2^{4k},\quad D=2^{8k}.
```

An integer $`\lambda`$ in a cycle set $`S`$ is **isolated on the right** here if none of $`\lambda+1,\ldots,\lambda+2k`$ belongs to $`S`$. Call $`\lambda`$ **rich** if there are $`r`$ positive integers $`d_1,\ldots,d_r`$, allowing repetitions, such that

```math
 \lambda-\sum_{i\in I}d_i\in S\qquad\text{for every }I\subseteq\{1,\ldots,r\}. \tag{1}
```

We will count rich lengths separately in the main proof.

**Thinning lemma.** Let $`G`$ be a simple graph on $`n`$ vertices, and let $`F`$ be any set of edges of $`G`$ supported on a specified set of $`M`$ vertices. There is a subset $`F_0\subseteq F`$ with at most $`MD`$ edges such that every right-isolated length of $`G`$ which is not rich still occurs in

```math
 G-(F\setminus F_0).
```

All conditions on lengths in this lemma are tested in the original graph $`G`$.

## 1. A region that stays connected after deletions

Take any graph on $`M\le n`$ vertices with more than $`MD`$ edges. Choose a nonempty subgraph $`H`$ maximizing $`e(H)/|V(H)|^{1+1/L}`$, where $`e(H)`$ is its number of edges. Writing $`m=|V(H)|`$, we have $`e(H)/m\ge D/2`$ since $`n^{1/L}\le2`$. The minimum degree is at least $`e(H)/m`$ by deleting one vertex and using $`(1-1/m)^{1+1/L}\le1-1/m`$.

Every vertex set $`A`$ with $`0\lt |A|\le m/2`$ has more than $`|A|/(8L)`$ neighbors outside itself. If it had at most that many, write $`a=|A|/m`$ and $`p=1+1/L`$. The subgraph on $`A`$ and its neighbors together with the subgraph on $`V(H)\setminus A`$ covers the edges of $`H`$, so maximality gives

```math
 1\le [(1+1/(8L))a]^p+(1-a)^p\lt a+(1-a).
```

Indeed $`(1+1/(8L))^p 2^{-1/L}\lt1`$. It follows that after the deletion of any at most $`4B`$ vertices, the remaining graph has diameter at most $`d=\lceil1000 L^2\rceil`$. After one step a ball about any remaining vertex has at least $`D/3`$ vertices. Until its size exceeds $`m/2`$ it grows by a factor of at least $`1+1/(16L)`$ per step since $`4B\le (D/3)/(16L)`$. Within $`\lfloor d/2\rfloor`$ steps two such balls must meet.

We can also choose an edge $`e=uv`$ of $`H`$ such that **for every** set of fewer than $`B`$ vertices other than $`u,v`$, the graph $`H-e`$ has a $`u,v`$-path of length at most $`2k-1`$ avoiding that set. Otherwise choose a blocking set of size at most $`B`$ for each edge. Keep each vertex independently with probability $`1/(2B)`$, and retain edges with both ends kept whose blocking sets are entirely missed. The retained graph has girth greater than $`2k`$. Indeed a cycle of length at most $`2k`$ would give a forbidden path for any one of its edges.

Every such graph on $`v`$ retained vertices has at most $`(1+n^{1/k})v`$ edges. If its edge count were larger, repeatedly deleting vertices of degree at most $`1+n^{1/k}`$ would leave a nonempty subgraph of larger minimum degree. The nonbacktracking walks of length $`k`$ from a fixed vertex there end at distinct vertices by the girth bound. Their number would exceed $`n`$. Each original edge survives with probability at least $`1/(8B^2)`$, by conditioning on its endpoints and using the union bound for its blocking set. Consequently

```math
 \frac{e(H)}{8B^2}\le (1+n^{1/k})\frac m{2B},
```

contrary to $`e(H)/m\ge D/2`$ and $`n^{1/k}\le 2^k`$. This proves existence of the edge.

## 2. A long cycle through the chosen edge

Suppose such an $`H`$ lies in $`G`$, and a cycle $`C`$ through the chosen edge $`uv`$ has right-isolated length $`\lambda`$. Put $`T=V(H)\cap V(C)`$. We must have $`|T|\ge B`$. Otherwise the path of Section 1 avoiding $`T\setminus\{u,v\}`$ could replace $`uv`$. The path has length at least two since $`G`$ is simple, and the new simple cycle would have length between $`\lambda+1`$ and $`\lambda+2k`$.

Number the vertices of $`C`$ in cyclic order from $`1`$ to $`\lambda`$, and use ordinary linear order for intervals. Consider paths in $`H`$ between two distinct vertices of $`T`$ with interiors outside $`C`$. A path of length at most $`2d`$ whose endpoints differ by more than $`4d`$ has a positive saving, defined as the length of this interval minus the length of the path. This definition includes the possible single wrap edge from $`1`$ to $`\lambda`$.

Select such a path with the smallest possible right endpoint. For the next choice require the new interval to start strictly after the preceding right endpoint and the path to avoid every vertex of the previously chosen paths. Continue with these restrictions and smallest possible right endpoint. If $`r`$ paths are selected, all their intervals are disjoint and their new interiors are disjoint and off $`C`$. Since $`r\ge2`$, the wrap edge cannot be among the selected paths, as its interval would meet every other interval. Replacing any subfamily gives a simple cycle and yields (1).

Otherwise let $`W`$ be the vertices on the chosen paths. We have $`|W|\le r(2d+1)=o(B)`$. The right endpoints of the selected intervals split the remaining terminals $`T'=T\setminus W`$ into at most $`r+1`$ consecutive groups. In $`H-W`$ there is no path as above of length at most $`2d`$ between terminals in the same group whose positions differ by more than $`4d`$. Such a path in a gap before a chosen right endpoint would have been available at that step with smaller right endpoint. In the last gap it would have prevented termination.

Make an auxiliary simple graph $`J`$ on $`T'`$ by joining terminals when there is a path of length at most $`d`$ in $`H-W`$ between them with interior off $`C`$. Every vertex of $`J`$ has degree at least $`B/3`$. Otherwise delete its neighbors in $`J`$ as well as $`W`$ from $`H`$. Another terminal besides that vertex remains, since $`|T|\ge B`$ and $`|W|=o(B)`$. By Section 1 there is a path of length at most $`d`$ to that terminal. The first subsequent vertex of $`C`$ on this path is in $`T'`$ and must have been one of the deleted neighbors, a contradiction.

Within any one group a vertex has at most $`8d`$ neighbors. We next bound the edges between groups unless (1) holds.

## 3. An ordered array bound

Consider a zero-one matrix on $`a`$ rows and $`b`$ columns. A pair of ones at strictly increasing row and strictly increasing column indices specifies a rectangle by its two opposite corners. Suppose there do not exist $`r`$ such rectangles whose row intervals are disjoint in increasing order and whose column intervals are disjoint in decreasing order. The number of ones is then

```math
 O(r(a+b)(1+\log_2(a+b))). \tag{2}
```

Here is a proof. Pad to a square of side $`P`$, the least power of two at least $`\max(a,b)`$. A square is active if it contains a pair of the stated type. At any dyadic level with $`z`$ squares on a side, the active squares have no sequence of $`r`$ squares in strictly increasing row-block and strictly decreasing column-block order. Otherwise one pair from each gives the rectangles. There are at most $`2rz`$ active squares. For instance the $`2z-1`$ diagonals of constant sum of block indices each have fewer than $`r`$ active squares.

An inactive square of side $`s`$ contains at most $`2s`$ ones, since each diagonal of constant difference of indices contains at most one. Charge its ones when it first becomes inactive in the subdivision. If the first square is inactive this costs at most $`2P`$. For a level with $`z`$ squares per side only children of active squares still require charging, and the inactive children cost at most $`2rz\cdot4\cdot(P/z)`$ in total. All singletons are inactive. Summing proves (2).

## 4. Using the rectangles simultaneously

Take two groups of $`T'`$ in order. Split each group further by the position modulo $`4d+1`$. For any pair of residue classes, one in each group, form the ordered matrix of their edges of $`J`$. Choose a witnessing path for each edge. For two edges of this matrix with different first endpoints, their paths cannot have a common interior vertex. Otherwise the initial subpaths to a common interior vertex would give a walk between the two first endpoints of length at most $`2d`$ with interior outside $`C`$, and hence such a path by erasing loops. The first endpoints are in the same group and differ by more than $`4d`$, contradicting Section 2.

Suppose this matrix contains the $`r`$ rectangles of Section 3. In rectangle $`i`$ the two paths join $`a_i`$ to $`c_i`$ and $`b_i`$ to $`d_i'`$ with $`a_i\lt b_i\lt c_i\lt d_i'`$ in cycle order, where these letters now denote the original positions. For distinct rectangles all these endpoints are different and the path interiors are disjoint. For $`i\lt j`$ we have

```math
 a_i\lt b_i\lt a_j\lt b_j\lt c_j\lt d_j'\lt c_i\lt d_i'.
```

Each rectangle yields a saving of

```math
 (b_i-a_i)+(d_i'-c_i)-\text{the sum of its two path lengths}\ \gt 0 .
```

Any subset of these savings can be used together. Starting with the innermost chosen rectangle and proceeding outwards, replace the path between $`a_i`$ and $`d_i'`$ by the new path to $`c_i`$, the already constructed path from $`b_i`$ to $`c_i`$ in reverse, and the new path from $`b_i`$ to $`d_i'`$. The endpoint order and disjoint interiors ensure simplicity and preserve all earlier savings. Closing along the complementary rim gives (1).

If (1) fails, (2) therefore bounds each residue matrix. Summing over residue pairs for groups $`U,V`$ gives $`O(r L(4d+1)(|U|+|V|))`$ edges since every terminal occurs in at most $`4d+1`$ matrices for these two groups. Summing over all group pairs and adding the within-group bound gives

```math
 e(J)=O((d+r^2 L d)|T'|)=o(B|T'|),
```

contradicting its minimum degree. We have proved that every right-isolated cycle through the chosen edge has rich length.

## 5. Thinning

Start with $`F`$. While more than $`MD`$ edges remain, apply Section 1 to the remaining edges on the specified support and remove the single edge supplied there. For every removed edge use Sections 2–4 in the original $`G`$, with the corresponding subgraph $`H`$. No cycle of right-isolated, nonrich length in $`G`$ can use that edge. The remaining set $`F_0`$ therefore has the required property.
