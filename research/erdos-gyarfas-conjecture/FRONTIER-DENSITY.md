# Independent detours on any cycle of small ambient diameter

12 December 2026 UTC · [Erdős #64](https://github.com/1337isnot1337/solved-conjectures/issues/296) · [Short returns](FRONTIER-GAPS.md) · [Sources](FRONTIER-SOURCES.md)

**Research draft, self-audit only.** A dyadic length is an integer power of two at least four. Let $G$ be a finite simple graph without a dyadic cycle. A switch on a simple cycle $C$ consists of an arc and an alternative simple path between its ends that meets $C$ only within that arc. Its increment is the alternative length minus the arc length. Independence means the unions of the two options of different switches are vertex-disjoint.

**Theorem.** Let $C$ be **any** cycle of length $n$ in a subgraph $H$ of $G$. Set
```math
 D=\max\left(4,\max_{u,v\in V(C)}d_H(u,v)\right).
```
Let $m$ independent switches in $G$ have increment one. The same result holds for increment two if $H$ is bipartite. If $m>0$, put $`\alpha=m/n`$. Then
```math
 \alpha \log\log(16n/D)
     \le O\big(\log\log(16/\alpha)\big) . \tag{1}
```
In particular $`m=o(n)`$ whenever $`D=o(n)`$. For the unit case take $H=G$ if desired. No degree bound, spacing condition, shortest-cycle hypothesis or prescribed closing paths are needed. The distance condition applies to **all vertices of the original cycle**.

Thus linearly many independent unit detours on a cycle with sublinear ambient diameter force one simple cycle of dyadic length. This applies also to disjoint arcs of length three admitting clean four-edge paths with no unavoidable exterior vertex, by [the simultaneous extraction](FRONTIER-GAPS.md#exact-paths-one-above-distance). At the end we give two obstructions to strengthening the statement, both with degree-two vertices. Obtaining the supply of switches from minimum degree three remains open.

## Two estimates used in the proof

Write $r$ for the increment, one or two as in the theorem. Mark the first edge of each switch in a fixed orientation of $C$. Write $`\mu(U)`$ for the number of marked edges in $U$. When using a different cycle, retain only switches whose full arcs survive and whose alternative interiors avoid the rest of that cycle. Such a switch can be traversed in either direction. New edges are always taken in $H$ before switching. Consequently a length increase to a dyadic target has the right divisibility even for $r=2$.

We use two consequences of [the return proof](FRONTIER-GAPS.md). All constants here are absolute.

**Position estimate.** Suppose $`y_1,\ldots,y_t`$ are strictly increasing integers within $N$ consecutive positions. If for every $`i\lt j`$ and positive integer power of two $L$, including one,
```math
 |y_j-y_i-L|>(j-i)/32,
```
then $`\log N=O(\log^2(2N/t))`$. This is the [uneven position count](FRONTIER-GAPS.md#counting-the-possible-positions) following eg10.

**Local shortening estimate.** Let $Z$ be a simple cycle in $H$ above a dyadic $P$, with $`v>0`$ independent switches of increment $r$ each carrying a marked edge of its arc with both ends on $C$. Let $`B\ge D`$ be an integer. Suppose the following cannot save more than $2B$ edges while leaving a single simple cycle above $P$ in $H$. Delete at most two arcs of $Z$ and insert paths of total length at most $2D$. Then
```math
 \log(|Z|/B)=O(\log^2(2|Z|/v)). \tag{2}
```

Here is why the second estimate uses only that restricted hypothesis. Apply [the short-return argument](FRONTIER-GAPS.md#short-returns) to $Z$ with separation parameter $B$, weight one on a single edge of each switch, and after orienting $Z$ take the tails of these edges as origins. Their distances in $H$ are at most $D$. Thus the actual added paths have total length at most $2D$. In the proof the extreme-contact replacement, the path through a common tree vertex, the return inside the extended window, and the pair in the same order each save more than $2B$. They each delete at most two arcs, totaling at most four window lengths. For $r=2$ every cycle formed in $H$ is even. For $r=1$ every parity is allowed. In particular a single saving inside the extended window suffices, and one may omit the parity selections. A shortening of this size must land at or below $P$.

For clarity, if a test cycle uses $h$ edges outside $Z$, at most $2h$ marked arcs retaining a mark fail to survive intact, and at most $2h$ alternatives are obstructed by a vertex off $Z$. The alternative may visit its own arc internally, since that arc will be removed. Thus the same repair to $P$ and the same reverse-order test apply with every attainable parity. The proof of the weighted estimate there gives (2).

## Increasing the density of marks

It suffices to consider $`n\ge4`$. Put $`d=\lceil 8\sqrt{nD}\rceil`$. Add to $C$ shortest paths in $H$ from $`\lceil\sqrt{n/D}\rceil`$ evenly spaced vertices of $C$ to a single vertex of $C$. The resulting graph $H_0$ has diameter at most $d$ and at most $d$ edges off $C$, since the spacing is at most $`\sqrt{nD}+1`$ and each added path has length at most $D$. We will use the distance and the total number of new edges separately.

Let $J$ be any proper arc of $C$ with length $l$, $`p>0`$ marks and density $a=p/l$. Fix $`0<\delta\le1/100`$ and take
```math
 M=\left\lceil\exp\big(K\log^2(2n/(\delta p))\big)\right\rceil
```
for a sufficiently large absolute $K$. In particular $`M\ge 10^4 n/(\delta p)`$. We will show that if
```math
 d\le p/M^{20}, \tag{3}
```
some subarc of $J$ has at least $`p/M^{23}`$ marks and density at least $`(2-10\delta)a`$.

### Short connections cover most marked positions

Collect the subarcs of $J$ of length at least $`\sigma=p/M^2`$ whose endpoints can be joined in $H_0$ by a path of length at most $4d$ with interior off **all of $J$**. Write $U$ for their union of edges.

Suppose $`z=\mu(E(J)\setminus U)>\delta p`$. Along $J$ let $f$ count the uncovered marks from its start up to each vertex. In $H_0$ take a shortest path $R$ between the ends of $J$ with interior off $J$. The complementary arc of $C$ shows $`|R|\le n`$. Traverse $R$ in the same terminal direction as $J$. From each vertex $x$ of $R$ take a shortest path to $J$, ending at $`y(x)`$ and of length at most $d$. For two vertices within $2d$ along $R$, their values of $`f(y(x))`$ differ by at most $`\sigma`$. Their attachments and the intervening part of $R$ give a walk of length at most $4d$ with interior off $J$ between the two contacts, which can be trimmed to a path for distinct contacts. The same bound on the difference holds if two attachments meet.

Put $`W=z/(M+1)`$. Take the first vertex of $R$ at which $`f(y(x))`$ reaches or exceeds each of $`W,2W,\ldots,MW`$. Each overshoot is at most $`\sigma\le W/100`$. The chosen vertices have mutual separations greater than $2d$ along $R$, their attachments are disjoint, and the contacts are interior to $J$ and occur in order. Trim each attachment at its last vertex on $R$ before reaching $J$. This shifts its start by at most $d$ positions of $R$, by shortestness of $R$ with its interior restriction. So the trimmed paths have the same order on both sides. They are internally disjoint from both $J$ and $R$.

Write $`x_i,b_i`$ for the positions of contact $i$ along $J,R$ respectively, and $`m_i`$ for the count of **all** marks up to $`x_i`$ on $J$. The two trimmed paths for $`i\lt j`$ close a single simple cycle of length
```math
 (x_j-x_i)+(b_j-b_i)+e_{ij},\qquad 0\le e_{ij}\le 2d .
```
It has $`m_j-m_i\ge .99W(j-i)`$ marks on its $J$ segment. At most two switches there are lost at the ends of the segment. At most $2d$ more are spoiled by vertices off $C$, because the whole graph $H_0$ uses at most $d$ edges off $C$.

Let $F$ be the least power of two at least $`W/128`$ and put
```math
 y_i=\left\lfloor\frac{x_i+b_i+m_i/2}{F}\right\rfloor .
```
These positions increase strictly. Failure of the separation in the first estimate above puts $`Q=FL`$ within $`(1+(j-i)/32)F\le W(j-i)/50`$ of the difference of the unrounded numerators. Thus the increment to $Q$ on the pair cycle lies in
```math
 \left[\frac{m_j-m_i}{2}-2d-\frac{W(j-i)}{50},
       \frac{m_j-m_i}{2}+\frac{W(j-i)}{50}\right].
```
By (3) this interval is contained in $`[0,m_j-m_i-2-2d]`$. The increment is divisible by $r$, so is attainable, a contradiction. But the positions fit within $`N=O(n/W)`$ consecutive integers. The first estimate gives $`\log M\le\log N=O(\log^2(2n/(\delta p)))`$, impossible for our choice of $K$. We have proved
```math
 \mu(U)\ge (1-\delta)p . \tag{4}
```

### One simple cycle from the cover

Retain an inclusion-minimal subcollection covering $U$. Its multiplicity at every edge is at most two. Among three intervals covering an edge, the two extending farthest left and right cover the third. Thus the number $k$ retained is at most $`2l/\sigma\le M^4`$. Take the graph formed by the retained intervals and one witnessing path per interval. All its edges are on cycles. The paths may meet one another.

Give each edge of $U$ weight equal to its mark indicator minus $`(1-2\delta)a`$, and every other edge weight zero. In a uniformly random element of the binary cycle space every edge has probability one half, by toggling a cycle through it. By (4) the expected weight is at least $`\delta p/2`$. Choose an even edge set attaining at least this weight and split it into edge-disjoint simple cycles.

At most $2k$ of these cycles use any edge of $U$. Indeed there are at most $2k$ distinct interval endpoints on $J$, and between successive such endpoints the edges of $U$, if present, form a single segment with no interior attachments. This also bounds the number of $U$ segments in any one cycle. Therefore some simple cycle $Z_0$ has
```math
 U_0=E(Z_0)\cap U,\qquad s=|U_0|,\qquad
 \mu(U_0)\ge (1-2\delta)as+\delta p/(4k).
```
In particular $`s\ge p/M^5`$. The cycle uses at most $4kd$ edges outside $U_0$. The averaging step has produced one simple cycle, even though the chosen binary vector need not have been connected.

### Minimizing above a power with a cost for cuts

Let $P$ be the largest dyadic strictly below $s$, so $`s/2\le P\lt s`$. For $V$ a subset of the edges of $J$, let $c(V)$ count its nonempty intervals of consecutive edges, meaning its connected components along $J$. Set $`A=l/M^{12}`$. Minimize
```math
 |Z|+M^2|E(Z)\setminus V|+A c(V)
```
over simple cycles $Z$ in $H$ above $P$ and sets $`V\subseteq E(Z)\cap U_0`$. At $`Z_0,U_0`$ this value is at most
```math
 s+(1+M^2)4kd+2kA\le(1+4/M^2)s .
```
For the last inequality use (3), $`k\le M^4`$, $`l\le Mp`$ and $`s\ge p/M^5`$. At a minimizer we obtain
```math
 s/2\lt |Z|\le 2s,\qquad h=|E(Z)\setminus V|\le 2s/M^2,
 \qquad c(V)\le2M^{12}.
```

Estimate (2) applies with $`B=\lceil M^2D+2A+4\rceil`$. In fact if a shortening as in (2) stays above $P$, retain in $V$ all its edges except those on the deleted arcs. The number of components rises by at most four, since there are at most four cut ends and each old interval of $V$ is a subpath of $Z$. At most $2D$ new edges have to be charged outside the retained set. Minimality therefore bounds the saving by $`2M^2D+4A`$.

If $`\mu(V)\ge\delta as`$, at least
```math
 \mu(V)-2c(V)-2h\ge\delta as/2
```
of its switches survive on $Z$. Indeed at most two per interval extend past the interval ends, and each obstructing vertex off $C$ costs an incidence outside $V$. The numerical inequality follows from $`a\ge1/M`$, $`s\ge p/M^5`$ and (3). Also $`B\le4l/M^{12}`$, so $`|Z|/B\ge M^6/8`$. Consequently (2) would give
```math
 \log M=O(\log^2(2/(\delta a))) ,
```
again impossible. We conclude that $`\mu(V)\lt\delta as`$.

It follows that $`U_0\setminus V`$ has at least $`(1-3\delta)as`$ marks on at most $`(1/2+2/M^2)s`$ edges. It has at most $`2k+2M^{12}\le3M^{12}`$ components along $J$. Discard those of length less than $`p/M^{22}`$, losing at most $`3p/M^{10}\le\delta as`$ marks. One remaining component has density at least
```math
 \frac{(1-4\delta)a}{1/2+2/M^2}\ge(2-10\delta)a
```
and at least $`p/M^{23}`$ marks, as claimed.

## Iteration

Start with $C$ minus a single unmarked edge. Such an edge exists since the switch arcs are vertex-disjoint. Take
```math
 \delta=\frac{1}{100\log(4/\alpha)}
```
throughout. Each successful step increases density by a factor at least $`2-10\delta`$. Since density cannot exceed one, there are at most
```math
 \frac{\log(1/\alpha)}{\log(2-10\delta)}
 =\log_2(1/\alpha)+O(1)
```
successful steps before (3) fails. If $`R_i=\log(2n/(\delta p_i))`$ for the successive mark counts, then $`R_{i+1}\le C_1 R_i^2`$ for an absolute $C_1$ by the bound on the next count. At failure $`\log(16n/d)\le C_2 R_i^2`$. Hence
```math
 \log(16n/d)\le (C_3 R_0)^{C_4/\alpha}.
```
Use $`R_0=O(\log(4/\alpha))`$ and $`d\le9\sqrt{nD}`$ and take logarithms to get (1).

## Variants

* A fixed positive fraction of independent switches of either sign with absolute change one still forces a dyadic cycle when $`D=o(n)`$. This applies also with absolute change two if a bipartite $H$ as above contains all the selected options. To see this, keep a linear subfamily of bounded arc length, possible by disjointness. Simultaneously choose the shorter version at each. The new cycle still has length comparable to $n$, since it retains the distinct endpoints, and every new vertex is a bounded distance from the old cycle. Use $G$ as the distance graph for the unit case. Reversing an option is legitimate even if there are contacts inside its own arc.
* More generally, suppose linearly many disjoint switches have menus of bounded integer changes including zero. Assume each menu has gcd one, or each has gcd two in a bipartite $H$ containing the menus. As before pass to bounded arcs and a common menu by pigeonholing. Two sums of a fixed number of copies of that menu differ by its gcd, by splitting a Bézout combination into positive and negative parts and padding with zeros. Group the switches consecutively around the cycle into disjoint groups of this fixed size. Use the subarc from the first to the last switch of a group, keeping the intervening gaps unchanged, and choose those two sums as options. The long common parts are allowed. The resulting base cycle has linear length and sublinear ambient diameter as before, so the theorem applies.
* It suffices to have a path carrying the switches and **one** exterior closing path, if the resulting cycle has sublinear ambient diameter and the closer spoils only a sublinear number of the switches. In particular a single exterior closer of sublinear length suffices when the original path has sublinear ambient diameter, with the same bipartite provision for increment two.

## Two subcubic obstructions

Fix a dyadic $`q\ge8`$ and put $`P=16q^2`$. Join terminals $x,y$ in two ways.

* Make two arms from a common vertex $s$ to $x$ and $y$ respectively. Each has $q$ consecutive intervals, all of length six on the first arm and $18q$ on the second. Write $`a_i,b_i`$ for corresponding endpoints counted from $s$, so $`a_0=b_0=s`$ and $`a_q=x,b_q=y`$.
* In parallel make a chain of $q$ sections. Each has a rail of length $`q+1`$ and a single bypass edge between its ends. Use two-edge links between successive sections and from the two ends of the chain to $x,y$, for $`q+1`$ links in all. Rail positions start at zero in each section.

All new path interiors are private. In both examples below, the cycle using the two full arms, all full rails and the links is even, of length $`19q^2+9q+2`$. All degrees are two or three and both graphs are 2-connected. Indeed one starts with that cycle and adds paths with distinct ends on it.

**Even increments with parity-changing shortcuts.** Add rungs of length three between $`a_i,b_i`$ for $`1\le i\le q`$. For every rail and each $`0\le i\lt q/4`$, give the two-edge segment starting at $`1+4i`$ an alternative of length four. This gives $`q^2/4`$ independent increments of two. The ambient diameter is $O(q)$ since each long-arm interval has length $18q$, all rung ends are within three steps of the short arm, and the bypasses allow a short traversal of the chain. No cycle has dyadic length.

* All cycles on the ladder side have length divisible by three by subdivision. A simple $x,y$ path either takes the top rung or descends one interval on both arms to a simple path in the smaller ladder. The only other way out of a top port is down its own arm. Induction gives just one even path, through $s$ of length $`18q^2+6q`$. Each path taking a rung has odd length.
* Within a rail the only cycles are of length six, since the alternatives occupy disjoint segments. Closing by the bypass edge gives lengths between $`q+2`$ and $`3q/2+2`$, strictly between $q$ and $2q$.
* Each full traversal of the chain has even length at most $`q(3q/2+1)+2(q+1)`$. Crossing to the ladder side therefore gives odd length or a length strictly between $P$ and $2P$.

This refutes the unrestricted increment-two conclusion even with maximum degree three and an even initial cycle. The ladder alone also illustrates how an even terminal distance restricted to simple paths can be much greater than the ordinary diameter.

**Unit increments with only the marked ends close.** Omit the rungs and instead give each one-edge segment starting at $`1+4i`$ on a rail a two-edge alternative. The local cycles now have length three or lie strictly between $q$ and $2q$, and every crossing uses both full arms and has length strictly between $P$ and $2P$. There are still $`q^2/4`$ switches and the marked ends have diameter $O(q)$. The middle of the long arm is at distance at least $`9q^2`$ from $x$. This shows why [the shortest-cycle hypothesis in the marked-diameter version](FRONTIER-GAPS.md) cannot simply be dropped.

Both families have vertices of degree two. See [the finite controls](check_frontier_density.py) and [their scope](FRONTIER-SOURCES.md).
