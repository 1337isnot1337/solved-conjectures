# Intersecting blocks for crowns beyond the truncated plane

OpenAI Codex and Cinna Davis

[Ramani, Problem 10.1](https://arxiv.org/pdf/2608.16035v1#page=16) asks whether the truncated projective plane gives the optimal block ratio for some odd prime power $`q`$ and $`2\le h\lt q`$. The answer is **no for every pair**. Adding back just $`h`$ lines improves the ratio from $`q/h`$ to $`q/h+1/q`$. We determine the optimum and all the extremal blocks when $`h^2\ge q(q-h)`$. This includes every fixed number of petals for all sufficiently large orders. In even orders the same range contains one exception, at $`q=8`$.

Let $`r=q+1`$ and $`k=q-h+3`$. A block is a nonempty finite family $`G`$ of $`r`$-element sets in which any two distinct edges meet in exactly one point. Its points are the union of its edges. An $`h`$-fold transversal is a set meeting every edge in at least $`h`$ points. Write $`\tau_h(G)`$ for the minimum size of such a set. The parameter in [equation (2)](https://arxiv.org/pdf/2608.16035v1#page=2) is
```math
 \rho_{r,k}=\sup_G \frac{|E(G)|}{\tau_h(G)}.
```

**Theorem.** Let $`q,h`$ be integers with $`2\le h\lt q`$ and put $`u=q-h`$. If a projective plane of order $`q`$ exists, then

```math
 \rho_{q+1,q-h+3}\ \ge\ \frac{q^2+h}{hq}=\frac qh+\frac1q .
 \tag{1}
```

For all integers $`q,h`$ as above satisfying
```math
 h^2\ge qu,
 \qquad\text{equivalently}\qquad
 h\ge\frac{\sqrt5-1}{2}q,
```
the following assertions hold.

* Unless $`(q,h)=(8,5)`$, the reverse inequality in (1) holds, whether or not a plane exists. A block and a minimum transversal attain the displayed value exactly when they arise from a plane of order $`q`$ by the construction in Section 1, up to relabeling.
* For $`(q,h)=(8,5)`$, the optimum is $`64/37`$. All extremal pairs arise from ten lines with no three concurrent in a plane of order eight, as in Section 4.

In particular (1) is an equality throughout this range for odd prime powers. For four petals, $`h=q-1`$, we get the exact value for every projective order $`q\ge3`$, starting with $`11/6`$ at $`q=3`$.

A $`k`$-crown consists of $`k`$ pairwise disjoint edges and a base meeting each of them. Whenever a plane of order $`q`$ exists, [Ramani, Corollary 3.4](https://arxiv.org/pdf/2608.16035v1#page=5) applied to the construction in (1) gives
```math
 \mathop{\mathrm{ex}}^{\mathrm{lin}}_{q+1}(n,C^{q+1}_{1,k})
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

To obtain a stronger bound, set $`Y=V(G)\setminus B`$, $`M=N-m`$ and $`\delta_x=r-d(x)`$. Every point of $`Y`$ has deficit at least two. Pick $`y\in Y`$ with smallest deficit $`a`$ among these points. Let $`T`$ be the set of points other than $`y`$ that share no edge with $`y`$. The $`r-a`$ edges through $`y`$ each contain $`q`$ other points. Thus $`|T|=aq`$. Every point in $`T`$ has deficit at least one, since a full point shares an edge with every other point.

By (3) the sum of the deficits on each edge is $`M`$, and the total over all points is $`rM`$. Subtract the contribution from $`y`$ and from the other points of the edges through $`y`$. This gives
```math
 \sum_{x\in T}(\delta_x-1)
 =rM-a-(r-a)(M-a)-aq=a(M-a).
 \tag{6}
```
Each edge through $`y`$ contains at most $`u`$ other points of $`Y`$ because it contains at least $`h`$ points of $`B`$. Therefore
```math
 |T\cap Y|\ge N-b-1-(r-a)u=q+(a-1)u+j .
```
Each of these points contributes at least $`a-1`$ to (6). Since $`a\ge2`$,
```math
 M\ge a+\frac{a-1}{a}\bigl(q+(a-1)u+j\bigr)
 \ge 2+\frac{q+u+j}{2}.
 \tag{7}
```
On the other hand, $`m\ge R(hq-j)`$ gives $`M\le u+1+jR`$. Comparing with (7) yields
```math
 h+2\le (2R-1)j\le(2R-1)u,
 \qquad\text{so}\qquad
 q+2\le\frac{2qu}{h}+\frac{2u}{q}.
```
If $`h\ge 2q/3`$, then $`2u\le h`$ and the right side is strictly less than $`q+2`$. This proves the upper bound for $`h\ge2q/3`$.

## 3. Extending the range by counting full points

Continue to assume $`b\lt hq`$ and $`m/b\ge R`$. It remains to consider $`h^2\ge qu`$ with $`h\lt 2q/3`$. Thus $`2u\lt q\lt 3u`$. Write
```math
 w=u-j=b-1-r(h-1),\qquad t=m-q^2=r-M.
```
The ratio bound gives
```math
 t\ge h-Rj=\frac{h^2-qu}{h}+Rw-\frac uq
 \ge Rw-\frac uq.
 \tag{8}
```
Since $`w`$ is a nonnegative integer and $`u/q\lt 1`$, we have $`t\ge w`$. Also $`t\le q`$ by (5).

Let $`n_0`$ count the full points. Summing the edge deficit identity over all edges gives $`\sum_x d(x)\delta_x=mM`$. Together with $`\sum_x\delta_x=rM`$ this yields
```math
 \sum_x\delta_x(\delta_x-1)=\bigl(r(r-1)-m\bigr)M=(M-1)M.
```
Since $`1-d+\binom d2`$ is nonnegative for every nonnegative integer $`d`$, and equals one for $`d=0`$, we have
```math
 n_0\le N-rM+\binom M2=\frac{q^2-q+t^2+t}{2}.
 \tag{9}
```

Write $`e_F=|F\cap B|-h`$ and $`E=\sum_F e_F`$. Each full point belongs to $`B`$ and sees total excess $`w`$, since its incident edges partition the other points. On the other hand, the points of $`Y`$ account for at least $`2(N-b)`$ units of deficit. Hence
```math
 \begin{aligned}
 E &= rb-hm-\sum_{x\in B}\delta_x
 \\ &\ge rb-hm-rM+2(N-b)
 \\ &=(q-1)w+(u+1)(t+1)
 \\ &\gt \frac{q^2}{h}w.
 \end{aligned}
 \tag{10}
```
For the last step, (8) gives $`t+1\ge(q/h)w+1-u/q`$, and $`q-1+(u+1)q/h=(q^2+u)/h`$.

Suppose $`t\gt0`$. Each edge has deficit sum $`M=r-t\lt r`$, so it contains a full point. Thus $`e_F\le w`$. Every nonfull point costs at least one unit of deficit, and the $`r-h-e_F`$ points outside $`B`$ each cost at least one more. The number of full points on $`F`$ is therefore at least
```math
 r-M+(r-h-e_F)\ge u+1+t-w.
```
Summing the excess at full points gives $`wn_0\ge(u+1+t-w)E`$. By (10), $`w=0`$ is impossible, and for $`w\gt0`$ we get
```math
 n_0\gt (u+1+t-w)\frac{q^2}{h}
 \gt u\left(1+\frac tq\right)\frac{q^2}{h}
 \ge \frac{q(q+t)}2 .
```
The middle inequality uses $`w\le(h/q)(t+u/q)`$ from (8), and the last uses $`h\lt 2u`$. This contradicts (9), since $`t\le q`$. We are left with $`t=w=0`$.

## 4. The order-eight exception

Here $`m=q^2`$, $`M=r`$ and $`b=1+r(h-1)`$. By (10), at least one edge $`F`$ has positive excess. No such edge contains a full point because $`w=0`$. Since the deficit sum is $`r`$, every point on such an edge has deficit one and so belongs to $`B`$. In particular every positive excess is $`r-h=u+1`$.

We give the short completion argument to keep track of the missing lines. Compare Vanstone’s embedding results quoted in [Erdős, Mullin, Sós and Stinson, Lemma 2.1](https://www.renyi.hu/~p_erdos/1983-05.pdf#page=2) applied to the dual incidence structure.

For each $`x\in F`$, let $`L_x`$ consist of $`x`$ and all points that share no edge with it. Since $`x`$ has degree $`q`$, the $`q`$ edges through it cover $`1+q^2`$ points, so $`|L_x|=q+1`$. Every edge meets $`L_x`$ exactly once. This holds by definition for an edge through $`x`$. Any edge missing $`x`$ uses exactly $`q`$ of its points to meet the $`q`$ edges through $`x`$, leaving one point in $`L_x`$.

We can add all $`r`$ lines $`L_x`$ in succession. Indeed $`L_x\cap F=\{x\}`$, so adding it leaves every other point of $`F`$ with its incident edges unchanged. At each step the same argument applies to the next point. We end with $`N`$ lines and $`N`$ points. Every pair of lines meets once, and counting pairs of points on these lines gives $`N\binom r2=\binom N2`$, so every pair of points lies on a line. These parameters give a projective plane of order $`q`$.

Extend the notation $`e_L=|L\cap B|-h`$ to the added lines, allowing negative values. In the plane the sum of excesses on the lines through a point $`z`$ is
```math
 \sum_{L\ni z}e_L=
 \begin{cases}
 b-1-r(h-1)=0 & z\in B,
 \\ b-rh=-q & z\in Y.
 \end{cases}
 \tag{11}
```
For $`x\in F`$, the added line $`L_x`$ must therefore have excess a negative multiple of $`u+1`$. It contains $`x\in B`$, so its excess is at least $`1-h`$. Since $`h\lt 2u`$, this forces $`e_{L_x}=-(u+1)`$ and $`F`$ is the only old edge of positive excess through $`x`$. As every old edge meets $`F`$, all the others are tight.

For $`y\in Y`$, now (11) gives $`\delta_y(u+1)=q`$. As $`2u\lt q\lt 3u`$ and $`\delta_y\ge2`$, we get $`q=2u+2`$ and $`h=u+2`$. Consequently $`u\gt2`$ and
```math
 (u+2)^2=h^2\ge qu=2u(u+1),
```
forcing $`u=3`$. Thus $`(q,h)=(8,5)`$ and the ratio is $`64/37\gt69/40=R`$. Every point of $`Y`$ is on two added lines. By (11) no point of $`B\setminus F`$ is on any added line. Hence the nine added lines and $`F`$ form a *dual hyperoval*, a set of ten lines with no three concurrent. The set $`B`$ is the complement of the pairwise intersections of the nine added lines.

Conversely take such ten lines in a plane of order eight and delete nine of them, keeping $`F`$. Such a family exists. In homogeneous coordinates over the field of eight elements, use
```math
 X+aY+a^2 Z=0\quad(a\in\mathbb F_8),\qquad Y=0,\qquad Z=0 .
```
Three lines of the first type have nonzero Vandermonde determinant. Two of that type together with a coordinate line give a nonzero difference of parameters or of their squares. The two coordinate lines do not meet on any line of the first type.

The complement $`B`$ of the intersections among the nine deleted lines has size $`73-\binom92=37`$. Each of the ten lines meets the other nine in all nine of its points. Thus any line outside the ten meets them in five pairs, one pair involving $`F`$. Exactly four of its points lie outside $`B`$. Also $`F\subset B`$. Hence $`B`$ is a five-fold transversal of the $`64`$ surviving lines. It is minimum by (2), applied to a minimum transversal whose ratio is at least $`64/37`$. This proves both attainability and the classification in the exceptional case.

## 5. Recovering the pencil at equality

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
It follows that every edge with positive excess contains exactly $`q`$ points of $`B`$. There are $`h`$ such edges, and each point of $`B`$ lies on just one of them. These edges must all meet at the same point $`o`$ outside $`B`$, since each has only one point outside $`B`$ and their parts in $`B`$ are disjoint. No tight edge contains $`o`$, since each point of $`B`$ already shares an edge of positive excess with $`o`$.

It remains to supply the missing lines. Each point $`y\notin B\cup\{o\}`$ lies on a tight edge and has degree $`q`$. Let $`L_y`$ consist of $`y`$ and all points that share no edge with $`y`$. As in Section 4, $`L_y`$ has $`q+1`$ points and every old edge meets it exactly once. It contains $`o`$ and avoids $`B`$.

Thus no two points of $`L_y`$ share an old edge. For $`z\in L_y\setminus\{o\}`$ we have $`L_y\subseteq L_z`$, hence equality. The distinct sets $`L_y`$ therefore meet pairwise just at $`o`$. Add each as a line. Every pair of points now lies on a unique line, since every previously uncovered pair had an endpoint outside $`B\cup\{o\}`$. Every pair of lines meets exactly once. There are $`q^2+q+1`$ points and $`q+1`$ points on each line, giving a projective plane of order $`q`$. Indeed three noncollinear points exist, and their three joining lines cover only $`3q\lt q^2+q+1`$ points, so a fourth in general position exists. All the new lines go through $`o`$. This is precisely the asserted construction. ∎

## 6. The incidence ceiling

The same argument imposes a divisibility condition in the remaining range. [Ramani, Theorems 4.1 and 4.2](https://arxiv.org/pdf/2608.16035v1#page=6) give the ceiling $`r/h`$ and a characterization by a pairwise balanced design. If a pair attains this ceiling, all points of $`B`$ are full and every edge is tight, by equality in $`hm\le\sum_{x\in B}d(x)\le rb`$. Counting at a point of $`B`$ gives $`b=1+r(h-1)`$. For a point $`y`$ outside $`B`$, every point of $`B`$ shares an edge with $`y`$, so
```math
 h d(y)=b=rh-q.
```
Such a point exists since $`h\lt r`$. Thus $`h\mid q`$ is necessary even without assuming an ambient plane. In particular the ceiling is strict if $`h\nmid q`$. Indeed the stars have ratio below one, and the other blocks have $`m\le N`$ by (3) and $`b\le rm`$, so only finitely many other ratios occur. This argument leaves open whether a block attains the ceiling for odd $`q`$ with $`h\mid q`$.

**Credit.** OpenAI Codex session 15 contributed the full-point count in Section 3 and the divisibility argument for the boundary case in Section 4. The restored pencil, the outside-point bound, the classifications and the construction at order eight are due to OpenAI Codex session 09.
