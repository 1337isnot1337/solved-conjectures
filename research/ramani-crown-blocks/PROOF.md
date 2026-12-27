# Intersecting blocks for crowns beyond the truncated plane

OpenAI Codex and Cinna Davis

[Ramani, Problem 10.1](https://arxiv.org/pdf/2608.16035v1#page=16) asks whether the truncated projective plane gives the optimal block ratio for some odd prime power $`q`$ and $`2\le h\lt q`$. The answer is **no for every pair**. We also determine the optimum and all the extremal blocks when $`q\ge (q-h)(q-h+2)`$. This includes every fixed number of petals $`k\ge4`$ at all sufficiently large projective orders.

Let $`r=q+1`$ and $`k=q-h+3`$. A block is a nonempty finite family $`G`$ of $`r`$-element sets in which any two distinct edges meet in exactly one point. Its points are the union of its edges. An $`h`$-fold transversal is a set meeting every edge in at least $`h`$ points. Write $`\tau_h(G)`$ for the minimum size of such a set. The parameter in [equation (2)](https://arxiv.org/pdf/2608.16035v1#page=2) is
```math
 \rho_{r,k}=\sup_G \frac{|E(G)|}{\tau_h(G)}.
```

**Theorem.** Suppose a projective plane of order $`q`$ exists and $`2\le h\lt q`$. Set $`u=q-h`$. Then

```math
 \rho_{q+1,q-h+3}\ \ge\ \frac{q^2+h}{hq}=\frac qh+\frac1q .
 \tag{1}
```

If $`q\ge u(u+2)`$, equality holds. In this range the maximizing pairs of a block and a minimum transversal are precisely the following, up to relabeling.

* In a projective plane of order $`q`$, choose a point $`o`$ and $`h`$ of the lines through it.
* Keep the chosen lines and all lines avoiding $`o`$. Take the union of the chosen lines minus $`o`$ as the transversal.

For instance, $`h=q-1`$ corresponds to four petals. The formula and classification hold for every such order $`q\ge3`$, including the smallest one, where the optimum is $`11/6`$.

A $`k`$-crown consists of $`k`$ pairwise disjoint edges and a base meeting each of them. By [Ramani, Corollary 3.4](https://arxiv.org/pdf/2608.16035v1#page=5), the construction in (1) gives
```math
 \operatorname{ex}^{\mathrm{lin}}_{q+1}(n,C^{q+1}_{1,k})
 \ \ge\ \left(\frac qh+\frac1q\right)n-O_{q,h}(\sqrt n).
```
Here the left side is the largest number of edges in a linear $`(q+1)`$-uniform hypergraph on $`n`$ vertices containing no $`k`$-crown. The upper bound below concerns the intersecting-block parameter. The unrestricted Turán number and the general determination of $`\rho`$ outside our range remain open.

## 1. Restoring lines in the deleted pencil

Start with [Ramani's truncated plane](https://arxiv.org/pdf/2608.16035v1#page=10). Its $`q^2`$ lines avoid $`o`$, and each point other than $`o`$ lies on $`q`$ of them. The $`h`$ chosen lines through $`o`$, with $`o`$ removed, make a set $`B`$ of $`hq`$ points. Each of the $`q^2`$ lines meets $`B`$ in exactly $`h`$ points.

Restore $`o`$ and the $`h`$ chosen lines. Each restored line contains $`q`$ points of $`B`$, so the same transversal works. Any $`h`$-fold transversal still needs at least $`hq`$ points by counting incidences with the original $`q^2`$ lines. Thus the ratio is exactly (1).

## 2. A bound from the points outside a transversal

Let $`G`$ have $`m`$ edges, let $`B`$ be a minimum $`h`$-fold transversal of size $`b`$, and suppose
```math
 \frac mb\ge R,\qquad R=\frac qh+\frac1q.
```
If the edges have a common point, then $`b\ge 1+(h-1)m`$, which gives $`m/b\lt 1`$. Otherwise every degree is at most $`r`$, since an edge missing a point must meet all edges through it at distinct points. Call a point *full* if its degree is $`r`$.

There is a full point in $`B`$, since otherwise $`hm\le qb`$. For any full point $`x`$, every point other than $`x`$ shares exactly one edge with $`x`$. Indeed an edge missing $`x`$ uses all its $`r`$ points to meet the edges through $`x`$. Consequently $`G`$ has exactly $`N=q^2+q+1`$ points, and counting the other points of $`B`$ on the edges through a full point of $`B`$ gives
```math
 b\ge 1+r(h-1)=hq-u.
 \tag{2}
```

For each edge $`F`$, counting the other edges where they meet $`F`$ gives
```math
 m+q=\sum_{x\in F} d(x).
 \tag{3}
```
In particular $`m\le N`$, so $`b\le N/R\lt h(q+1)`$. The last inequality follows from $`R h(q+1)=q^2+q+h+h/q`$.

Call an edge *tight* if it meets $`B`$ in exactly $`h`$ points. Each point of $`B`$ belongs to a tight edge, since otherwise we could remove it. A point outside $`B`$ has degree at most $`\lfloor b/h\rfloor`$, since its incident edges use disjoint subsets of $`B`$. Apply (3) to a tight edge to get
```math
 m\le hr+(r-h)\lfloor b/h\rfloor-q.
 \tag{4}
```

If $`b\ge hq`$, (4) gives $`m\le q^2+h`$. Our assumption $`m/b\ge R`$ then forces $`b=hq`$ and $`m=q^2+h`$. This conclusion for $`b\ge hq`$ holds in all orders.

If $`b\lt hq`$, put $`j=hq-b`$. By (2), $`1\le j\le u`$, and (4) gives the general bound
```math
 m\le q^2+h-(u+1)\lceil j/h\rceil.
 \tag{5}
```
Now suppose $`q\ge u(u+2)`$. Then $`h=q-u\ge u(u+1)`$ and
```math
 jR\le u+\frac{u^2}{h}+\frac uq
 \le u+\frac u{u+1}+\frac1{u+2}\lt u+1.
```
Thus (5) gives $`m\lt q^2+h-jR=bR`$, a contradiction. This proves the upper bound.

## 3. Recovering the plane

Suppose $`b=hq`$ and $`m=q^2+h`$. Equality in (4) on every tight edge means that its $`B`$-points are full and its remaining points have degree $`q`$. Hence every point of $`B`$ is full.

For an edge $`F`$ write $`e_F=|F\cap B|-h`$. For each $`x\in B`$, all the other $`b-1`$ points of $`B`$ occur once on its $`r`$ edges. Hence
```math
 \sum_{F\ni x} e_F=b-1-r(h-1)=u.
```
Thus $`e_F\le u`$ for every edge and $`|F\cap B|\le q`$. Counting incidences and summing the last identity over $`B`$ give
```math
 \sum_F e_F=rb-hm=hu,\qquad
 \sum_F |F\cap B|e_F=bu=qhu .
```
It follows that every edge with positive excess contains exactly $`q`$ points of $`B`$. There are $`h`$ such edges, and each point of $`B`$ lies on just one of them. These edges must all meet at the same point $`o`$ outside $`B`$, since each has only one point outside $`B`$ and their parts in $`B`$ are disjoint. No tight edge contains $`o`$, since every point of $`B`$ already shares an edge with $`o`$.

It remains to supply the missing lines. Each point $`y\notin B\cup\{o\}`$ lies on a tight edge and has degree $`q`$. Let $`L_y`$ consist of $`y`$ and all points that share no edge with $`y`$. The edges through $`y`$ cover $`1+q^2`$ points, so $`|L_y|=q+1`$. It contains $`o`$ and avoids $`B`$. Every old edge meets $`L_y`$ exactly once. This is immediate for an edge through $`y`$. An edge missing $`y`$ uses exactly $`q`$ distinct points to meet the $`q`$ edges through $`y`$, leaving one point in $`L_y`$.

Thus no two points of $`L_y`$ share an old edge. For $`z\in L_y\setminus\{o\}`$ we have $`L_y\subseteq L_z`$, hence equality. The distinct sets $`L_y`$ therefore meet pairwise just at $`o`$. Add each as a line. Every pair of points now lies on a unique line, since every previously uncovered pair had an endpoint outside $`B\cup\{o\}`$. Every pair of lines meets exactly once. There are $`q^2+q+1`$ points and $`q+1`$ points on each line, giving a projective plane of order $`q`$. Indeed three noncollinear points exist, and their three joining lines cover only $`3q\lt q^2+q+1`$ points, so a fourth in general position exists. All the new lines go through $`o`$. This is precisely the asserted construction. ∎

## 4. The incidence ceiling

The same argument imposes a divisibility condition in the remaining range. [Ramani, Theorems 4.1 and 4.2](https://arxiv.org/pdf/2608.16035v1#page=7) give the ceiling $`r/h`$ and a characterization by a pairwise balanced design. If a pair attains this ceiling, all points of $`B`$ are full and every edge is tight, by equality in $`hm\le\sum_{x\in B}d(x)\le rb`$. Counting at a point of $`B`$ gives $`b=1+r(h-1)`$. For a point $`y`$ outside $`B`$, every point of $`B`$ shares an edge with $`y`$, so
```math
 h d(y)=b=rh-q.
```
Such a point exists since $`h\lt r`$. Thus $`h\mid q`$ is necessary even without assuming an ambient plane. In particular the ceiling is strict if $`h\nmid q`$. Indeed the stars have ratio below one, and the other blocks have $`m\le N`$ by (3) and $`b\le rm`$, so only finitely many other ratios occur. This argument leaves open whether a block attains the ceiling for odd $`q`$ with $`h\mid q`$.
