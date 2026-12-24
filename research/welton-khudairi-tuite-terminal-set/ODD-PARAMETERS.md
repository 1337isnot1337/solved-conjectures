# Terminal sets in odd graphs with $s\equiv 5\pmod{8}$

A partial answer to [issue #869](https://github.com/1337isnot1337/solved-conjectures/issues/869) on [Welton, Khudairi and Tuite's terminal-set conjecture](https://arxiv.org/html/2404.19451#S3). The starting construction and reduction below are from the repository's [odd-graph note](ODD-GRAPHS.md). The extension starts with the four choices of halves.

**Claim.** For every positive $s\equiv 5\pmod{8}$, the graph $K(2s+1,s)$ has a terminal set of size $2s+8$. There are also terminal sets of sizes 24, 38 and 37 for $s=7,9,11$, respectively. These are existence results. Minimum size is a separate question.

The vertices of $K(2s+1,s)$ are the $s$-subsets of $2s+1$ points. Disjoint sets are adjacent. A terminal set contains no three distinct members on one geodesic. For each outside vertex $X$ it has distinct members $P,Q$ with $d(X,Q)=d(X,P)+d(P,Q)$. For an intersection of size $i$, the [odd-graph distance formula](https://www.math.mun.ca/rbailey00/papers/jk.pdf) is $\min(2(s-i),2i+1)$.

## The remaining product in the repository's reduction

For $s\ge 5$ odd, write $s=2r+1,\ h=\lfloor r/2\rfloor$. Select disjoint $s$-sets $A,B$ and denote the last point by $z$. A vertex equidistant from $A,B$ consists of $z$, an $r$-set $U$ of $A$ and an $r$-set $V$ of $B$. Every other outside vertex has a witness from this adjacent pair because its distances to the endpoints differ by one. The equidistant vertices are at distance $s$ from both endpoints, so neither endpoint can participate in a collinear triple with these vertices. In the equidistant set the metric is
```math
f(\delta)=\min(2\delta,4r+3-2\delta)
```
where $\delta$ is the sum of the Johnson distances (numbers of elements replaced) in the two factors.

Split $A=C\sqcup R$ with $|C|=r-1$. Split $`B=Y_1\sqcup Y_2\sqcup\{b\}`$ with $|Y_i|=r$. Add all $2(r+2)$ vertices
```math
\{z\}\cup C\cup\{a\}\cup Y_i,\qquad a\in R,\quad i=1,2.
```
For fixed $i$ the distances to this group arise from two consecutive values of $\delta$. Both occur because $U$ meets $R$ without containing it. The resulting distances differ by two, witnessing the outside point, except when the two inputs are $r,r+1$. Applying this to both groups gives the remaining product below, writing $J(n,k)$ for the $k$-subsets of an $n$-set with Johnson distance.
```math
J(r-1,\lfloor(r-1)/2\rfloor)\times J(r+2,h+1)\times J(r,h)\times J(r,h).
```
The coordinates are on $C,R,Y_1,Y_2$ in this order. Include $z$ always and $b$ exactly when $r$ is odd. The metric remains $f$ of the sum of Johnson distances. As proved in the linked reduction, distances from any remaining point to the added groups are $2r$ or $2r+1$. No collinear triple can mix the remaining product with the earlier selections, since distances in the product are at least two, the difference is at most one and the sum exceeds its diameter. Thus it suffices to construct a terminal set in this product.

## Four choices of halves

Let $s=4h+1$ with odd $h\ge3$, so $r=2h$. In the first coordinate choose a fixed $(h-2)$-subset $D\subset C$ and all $h+1$ sets $`D\cup\{a\}`$ for $a\in C\setminus D$.

Split $Y_1,Y_2$ each into two halves of size $h$. In $R$ put aside two points and split the rest into two halves of size $h$. Index the halves of each block by bits. For $`i,j\in\{0,1\}`$ choose half $i$ of $Y_1$, half $j$ of $Y_2$ and half $i\oplus j$ of $R$, together with one fixed set-aside point in $R$. Pair each of these four choices with the entire first-coordinate family.

Two different choices differ on two blocks, at total Johnson distance $2h=r$. Within a group distances are two. Between groups the metric distances are $2r$ or $2r+1$. These give strict triangle inequalities for every triple, including two points in a single group.

For an outside vertex in the product, distances in the first coordinate to the family take two consecutive values, both attained. Indeed it must pick at least one element outside $D$ and cannot pick all $h+1$. If the vertex has no endpoint witness from any group, all four pairs of consecutive inputs of $f$ must be $r,r+1$. Thus its other coordinates are equidistant from the four choices. Up to an additive constant and a fixed factor, their intersection sizes are
```math
(-1)^i a+(-1)^j b'+(-1)^{i+j}c,
```
where $a,b',c$ are the differences of the counts in the two halves of $Y_1,Y_2,R$, respectively. Summing against the three signs shows that each difference vanishes. But the vertex takes exactly $h$ elements from $Y_1$, and $h$ is odd. This contradiction supplies a witness. The total size is $2+2(r+2)+4(h+1)=2s+8$.

## Small ranks and the case $s=5$

Here is a second construction for a product with a rank-one or rank-two Johnson factor. Write that factor as $J(m,k)$, write $B'$ for the remaining product or any subset of it and keep the same ambient distances. Assume $m>k$.

For $k=1$, or $k=2,m=3$, take the whole factor as a clique. Otherwise let $k=2$ and take the star of all pairs containing one specified point. In $B'$ choose an inclusion-maximal code of mutual total Johnson distance $r$. Take all products of clique members with codewords. The preceding distance argument gives general position. In the whole-clique case any outside vertex without a witness would require its base point to be at distance $r$ from every codeword, contrary to maximality. The same reasoning excludes every such vertex whose active coordinate belongs to the star.

For $k=2,m\ge4$ a pair avoiding the star centre has distances one and two to the star, both attained. Hence the only points still needing a witness have a pair avoiding that centre and a base at distance $r-1$ from every codeword. All their distances to the selected groups are $2r$ or $2r+1$, allowing a recursive extension with $J(m-1,2)$ and this smaller base set. Stop on an empty base or a whole clique. This proves existence for $s=5,7,9,11$ by the displayed product. For $s=5,7,9,11$ use the factors on $Y_1,C,C,C$, respectively. The reported sizes use the explicit greedy ordering in the checker. For $s=5$ the size does not depend on that ordering. Every inclusion-maximal code has exactly four words $(P,x),(P^c,x),(Q,x^\prime),(Q^c,x^\prime)$, where $P,Q$ are pairs in $R$ with $Q\ne P,P^c$ and $x,x^\prime$ are the two points of $Y_2$. The size is therefore $2+8+2\cdot4=18=2s+8$.

## Check against the original metric

From the repository root run `python3 -I -B research/welton-khudairi-tuite-terminal-set/check_odd_parameters.py`. The script checks every selected triple for strict triangle inequalities and every outside vertex for an endpoint witness using the original odd-graph distance. It uses the four-choice construction for $s=13$.

| $s$ | Selected | Outside vertices checked |
|---:|---:|---:|
| 5 | 18 | 444 |
| 7 | 24 | 6,411 |
| 9 | 38 | 92,340 |
| 11 | 37 | 1,352,041 |
| 13 | 34 | 20,058,266 |

The checks are finite. The infinite family uses the written argument above. The proof is informal and awaits independent review. The general terminal-set conjecture remains outside the scope of this result.
