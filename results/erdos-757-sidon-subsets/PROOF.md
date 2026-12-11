# A strict lower bound for Sidon subsets of (4,5)-sets

**Partial theorem, 11 December 2026.** This is a partial result on [Erdős 757](https://www.erdosproblems.com/757). The sharp constant remains undetermined. The argument below is by hand. The fraction in the conclusion is $23041/43200$. See the [verification record](REVIEW.md) for the self-audit and finite checks. See the [source audit](SOURCES.md) for the ingredients from Ma, Tang, Gyárfás, Lehel and Ouahchi.

## Statement

A finite set of $N$ real numbers determining at least five positive distances on each four points contains a Sidon subset of size at least

```math
\left(\frac8{15}+\frac1{43200}\right)N .
```

In fact let $H$ be a linear 3-uniform hypergraph, so any two different triples have at most one point in common. Exclude a copy of $F$ consisting of the five edges 012, 034, 056, 135, 246, where strings denote triples of distinct labels. Require every set of $r\ge2$ points to span at most $r-2$ edges. Drop isolated points throughout. Write $n,m,c$ for the counts of points, edges and components and $\tau$ for the least size of a set meeting every edge. Such a set is a transversal. We prove

```math
480\tau\le (105-1/90)n+119m+49c. \tag{1}
```

Take for edges all three-term progressions in the original set. Four distinct points with equal pair sums would have at most four distances by reflection. Thus every pair-sum collision comes from a three-term progression. No two progressions have the same middle, which together with the extreme points proves sparsity on every subset. Linearity and exclusion of $F$ follow from [Ma and Tang, Lemmas 2.5 and 5.2](https://arxiv.org/abs/2602.23282v2). The largest Sidon subset has size $N-\tau$. Now use $m\le n-2c$ and $n\le N$ in (1).

The starting point is [Ouahchi, Theorem 1](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/c820c6797cb36e4bc1f39d9a0bd1597b78195f92/paper.tex), which gives $15\tau\le3n+4m+2c$ without the sparsity hypothesis. We adapt his potential, small-boundary replacements and two-edge test. The new steps use three simultaneous deletions to eliminate claws, followed by local covers in a cubic region. Their combination forces an absolute bound on the distance to a point of small degree.

## Local bounds

Two points are adjacent if they belong to an edge together. A cubic point has degree three in the hypergraph and hence six neighbors. A claw at a point consists of three pairwise nonadjacent neighbors.

Write $C=49$, $B=119$, $\eta=1/90$, $A=105-\eta$, and $D=480-A-3B=18+\eta$. All local estimates allow $0\lt\eta\le1/16$. For any member of the class define its slack by

```math
s(J)=A n(J)+B m(J)+C c(J)-480\tau(J).
```

Take a counterexample $H$ to (1) with the fewest edges. It is connected by additivity. Every member of the class with fewer edges has nonnegative slack $s$. All connected pieces and parents below have at most as many edges as $H$. Deleting a vertex removes every edge containing it. Deleting an edge removes just that edge.

Say a connected piece is light if its slack is below 160. Every point of a light piece belongs to some minimum transversal, since otherwise deleting that point of degree $d$ saves at least $A+Bd-C(2d-1)>160$ without lowering $\tau$. Here the deletion creates at most $2d$ components. Whenever a light remaining component after vertex deletions touches only one deleted edge, its minimum transversal can be chosen through a point of that edge. Removing just that edge from the parent graph therefore keeps $\tau$ unchanged. This costs at least $B-2C=21$ in slack since one edge deletion leaves at most three components. Thus in a connected parent of slack below 21 every light piece touches at least two removed edges.

Consider deleting a degree-$`d`$ point in a connected parent of slack $s\le D$. Denote the number of remaining components by $k$, the number of new isolates by $i$, and the number of remaining non-light components by $h$. The sum $S$ of remaining slacks satisfies

```math
160h\le S\le s+480-A-Bd+C(k-1)-Ai,\qquad 2k-h+i\le 2d.
```

The second inequality counts neighbors. In the original counterexample $s<0$. Eliminating $k$ gives

```math
(160-C/2)h+(A+C/2)i
\le s+480-A-C-(B-C)d.
```

This excludes $d\ge5$. At $d=4$ it forces $h=i=0$ and then $k=4$. At any perfect matching of all deleted edges to distinct light pieces, we can cover those edges by the choices of minimum transversals in those pieces. This would force the original $\tau$ to equal the remaining one, subtracting 480 from the slack bound. In general any deletion of one vertex from a light piece lowers $\tau$ by exactly one, since a minimum transversal through it is available. Here the bipartite incidences between the four edges and four pieces are 2-regular. A perfect matching lets the minimum transversals hit all removed edges, impossible. The maximum degree is at most three.

For a cubic deletion with $s\le D$ the last inequality forces $h=0$, $i\le1$. If $i=1$ then $k\le2$ and $S\le2D+C-A<0$. Thus $i=0$. The same matching argument excludes $k=3$. A connected remainder has slack at most $s+D$, and a split leaves two light pieces of total slack at most $s+D+C$. Also a piece of slack below 21 cannot have a cubic neighbor of a leaf. Indeed a cubic deletion with $s<21$ and $i\ge1$ forces $h=0,i=1$, so $k\le2$ and $S<21+D+C-A<0$. Such a piece cannot contain an edge with two leaves and a degree-two point either. Deleting that point gives at least two isolates and at most two components, with slack below $21+480-3A-2B+C<0$.

## Two-terminal tests

Two points are compatible if some minimum transversal contains both. In a connected piece of slack below 21, every two degree-two points are compatible. To see this, an incompatible pair lowers $\tau$ by exactly one on deletion, since each point is available but the pair is not. A drop of two would let us take a remaining minimum transversal together with both points. With $j$ deleted edges and $a$ remaining boundary points before dropping isolates, we have

```math
160h\le S<21+480-2A-Bj+C(k-1)-Ai,\qquad 2k-h+i\le a.
```

Counting boundary points with multiplicity, $(j,a)=(3,5)$ or $(4,8)$ according as the pair is adjacent or not. Eliminating $k$ gives $h=i=0$, and $k\le2$ or $k\le4$, respectively. Both give $S<0$.


## Replacements

If a cubic deletion splits a connected parent $J$ with $s(J)\le D$, call the original neighbors in each piece terminals. A piece $L$ with just two terminals meets two different deleted edges by the light-piece rule. Replace it by a single triple on the terminals and one new point. With three terminals on three different edges we may replace it by a triple on the terminals, unless the opposite three terminals already form an edge.

Indeed the result remains linear since the retained terminals are on distinct edges at the deleted point $u$, which is kept in the replacement graph. The two-terminal case adds just a leaf edge to the graph with $L$ removed except for its terminals. In the three-terminal case check sparsity only on sets containing all three terminals. With $b$ points of the other piece, the edge count is at most $1+\max(0,b-2)$ plus, if $u$ is included, at most $\min(3,b)$. This gives the required bound. In a new $F$ every vertex of the new edge has degree two, forcing the three other edges through its points to be exactly the edges at $u$. This requires an edge on the opposite terminals. In particular at least one replacement is admissible when all three edges cross between the pieces, since both terminal triples being edges would already give $F$.

If $L$ has more than one edge, the new graph $J'$ has fewer edges than $H$. Its transversal number is at least $\tau(J)-\tau(L)+1$. In fact a chosen terminal can be extended to a minimum transversal of $L$ while keeping all other choices, since $L$ is light. If just the new point is chosen on the new triple, exchange it for a minimum transversal of $L$. The component count is unchanged, so

```math
0\le s(J')\le s(J)-s(L)+3A+B+C-480.
```

The right side gives $s(L)\le D+3A+B+C-480=21-2\eta$. Thus every replaceable side has slack below 21, including a single-edge piece whose slack is $3A+B+C-480$.

For a second test let $p,q,r$ be distinct points in a connected piece with at least three fewer edges than $H$. Assume $p$ is incompatible with each of $q,r$, and $q,r$ are nonadjacent. Add the two triples $qrw$ and $wpw'$ with fresh points $w,w'$. These edges can be peeled off in reverse order at leaves, so sparsity and avoidance of $F$ persist. A transversal of the old minimum size would have to use only old points and include $p$ with one of the two partners. The minimum therefore increases by one. Minimality of $H$ gives the old piece slack at least $480-2A-2B\ge32$.

## The first deletion

Deleting a cubic point all of whose neighbors are cubic cannot split the original counterexample. Indeed every terminal would have degree two after deletion. If there are two terminals on one side, or if all three edges cross, a replaceable side supplies two compatible terminals on different edges. The opposite light piece can hit the remaining edge, a contradiction.

With three terminals per side, either all three incident edges cross between the sides or just one crosses. In the latter case there is a private pair $q,r$ on each side and one terminal $p$ from the crossing edge. On either side $p$ must be incompatible with both $q,r$, since the opposite private edge is easily hit. The points $q,r$ are nonadjacent in their piece by linearity in the parent. By the second test each side has slack at least 32 and hence below $D+C-32\lt36$.

In such a side the incompatible degree-two pair $p,q$ is impossible. Indeed, after deleting it a light piece meeting only one removed edge would give a redundant edge. Deleting this one edge leaves total slack below $36-21=15$ and must give three components without isolates, since otherwise the cost is at least $B-C$. If $p$ and either forbidden partner are in different components, take minimum transversals through both and hit the edge from the third component. Otherwise both incompatibilities persist within one component, since another component can cover the edge. The two-edge test rules this out. Consequently the pair test above applies with 36 in place of 21. Even the adjacent case needs slack at least $2A+3B-480-C>37$. This proves the assertion.

## Three simultaneous deletions

We prove that there is **no claw at a point whose entire radius-two ball is cubic**. Suppose there is one centered at $v$.

Choose three pairwise nonadjacent neighbors $x,y,z$ of $v$. Denote this triple by $T$. Deleting any one of them leaves a connected graph of slack below $D$ by the first-deletion result. Deleting any two leaves at most two components and no new isolate. In a split both sides are light and both touch at least two incident edges of the second deleted point, in either order.

Delete all three and call the remainder $R$. There are $i\ge1$ isolated points including $v$ to drop. Each lost point outside $T$ has degree three originally and belonged to one deleted edge from each of $x,y,z$. There are nine different deleted edges. For the $k$ components left we have

```math
0\le s(R)\le s(H)+3D+C(k-1)-Ai.
```

In particular $k\ge3$. We say a point of $T$ meets a component if it has a neighbor there. Restoring that point and its edges also restores all $i$ isolates. Thus it misses at most one component, since deleting the other two points left at most two. No component is missed by two points. Otherwise restoring just these two leaves it disconnected, contrary to connectivity after one deletion. A missed component gets at least two terminals from each other point on different incident edges, by the two deletion orders.

Each of the three points has exactly $6-i$ neighbors in $R$. Thus $k\le7-i$. If $i\ge3$ the slack estimate is impossible since $3D+3C-3A<0$. If $i=2$, it requires $k=5$ and each point distributes four terminals to four different components, impossible at a missed component. Hence $i=1$. The same argument with five terminals instead of four rules out $k=6$. For $k\le5$ we get $s(R)<146$, so all pieces are light. Also $\tau(R)=\tau(H)-3$, since a smaller drop would subtract at least 480 from the upper bound.

For any $u$ in $T$ the three edges through it have one, two and two terminals respectively in $R$. They cannot be matched to three distinct components. Such a matching would cover these edges by choices within minimum transversals, and the other two points of $T$ would finish a cover saving one point. By Hall's theorem, if $u$ meets at least three components, two of its edges must have all terminals in the same component. These must be the singleton and one pair, since otherwise the third edge reaches just one more component. The distribution is therefore exactly **3,1,1**, with the last edge joining two distinct other components.

This excludes $k=5$. If $k=4$ all three points have distribution 3,1,1,0 with distinct missed components. Each point would have to give at least two terminals to each of the other two missed components. This is impossible. Consequently $k=3$ and $s(R)<48$.

## The final three components

Call a member of $T$ full if it meets all three components. For each full member the component receiving three terminals must have slack at least 32. Indeed the singleton must be incompatible with either partner of the private pair, since the last edge can be hit from another component. Apply the two-edge test. Thus all full members have the same three-terminal component $L$.

If two members, say $x,y$, are full, take $L$ together with $x,y,v$ and their four edges having their surviving terminals entirely in $L$. This connected subhypergraph has a transversal of size at most $\tau(L)+1$. Otherwise its slack is below

```math
48+3A+4B-960<0.
```

Finish by taking $z$ and minimum transversals from the other two components, one hitting the last edge of $x$ and one the last edge of $y$. This contradicts $\tau(H)=\tau(R)+3$. Exactly one full member is also impossible. The two others miss distinct components, each needing at least two terminals from the full member.

It remains that no member is full. Each component is missed by a different member. For any component $L$ missed by $z$, both $x,y$ give at least two terminals there. In the two-point deletion of $x,y$, the opposite component contains the leaf $v$ next to the cubic point $z$, so has slack at least 21. Therefore neither $x$ nor $y$ gives four terminals to $L$, since the opposite side with two terminals would be replaceable. Thus each row of the terminal-count matrix is a permutation of 0,2,3. Some column must contain both a 2 and a 3, as the total number of 3 entries is odd.

Take such a column with two terminals from $x$ and three from $y$. The two-terminal replacement gives $s(L)<21$. On the $y$ side the three terminals cannot be mixed, by the two-edge test. Indeed a private pair together with the crossing terminal would force both incompatibilities, since a minimum transversal can hit the opposite private edge. All three edges through $y$ therefore cross in the two-point deletion. The opposite component cannot be replaced, so the three terminals in $L$ form an edge. Any two of them must be incompatible since a third edge can be hit on the opposite side. Thus at least two have degree one in $L$, by compatibility for degree-two points. The third cannot have degree two by the two-leaf calculation. But if all three are leaves then all three lost an edge through $x$ as well as one through $y$, impossible with just two $x$ terminals. This excludes the claw.

## Covers of small sets

We use three consequences of the same count. Suppose $t$ cubic points have all their incident edges covered by $l$ of those points, and that $e$ distinct edges meet the set. Delete the set. In the notation above,

```math
160h\le S\le s(H)+480l-tA-Be+C(k-1)-Ai,\qquad
2k-h+i\le 3e-3t .
```

The first estimate uses the given cover. The second counts exterior incidences of the deleted edges, since every remaining light component must touch two edges and every other component and isolate must touch at least one. In particular

```math
0\lt 480l-tA-Be+C\left(\left\lfloor(3e-3t)/2\right\rfloor-1\right).
\tag{2}
```

Indeed adding $h$ to the numerator in the floor increases it by at most $h$ after division and rounding, which is more than paid for by $160h$.

1. **Three covering three.** Three cubic points cannot meet all edges incident to three other cubic points. Here $l=3$, $t=6$, and $7\le e\le9$. Equality $e=6$ would give six edges supported on six points, contrary to sparsity. The right side of (2) is at most $-23+6\eta$ for the three possible values.
2. **Four covering four.** For $l=4$, $t=8$ and $e=10$ the right side is $-12+8\eta$.
3. **Five covering five.** For $l=5$, $t=10$ and $12\le e\le14$, only $e=12$ is possible. Then the right side is $20+10\eta$. The original estimates force $h=i=0$ and $k=3$, each component receiving exactly two of the six exterior incidences. Moreover $\tau$ drops by exactly five since a smaller drop would subtract at least 480. In particular we cannot cover all deleted edges with four points and choices from minimum transversals of the remaining components.

## A triple inside the neighborhood

Suppose the ball of radius three at 0 is cubic. Then 0 and its neighbors are claw-free by the three-deletion argument. Label the triples at 0 as 012, 034, 056. Write $U_i$ for the neighbors of $i$ outside 0 through 6. The following observation is used repeatedly.

> If $x,y$ in 1 through 6 are nonadjacent neighbors of $i$ in 1 through 6, then $U_i\subseteq U_x\cup U_y$. Otherwise an outside point would complete a claw at $i$.

We show that no triple lies inside the six neighbors. Suppose such a triple exists. It uses one point of each pair, so label it 135. Call 1,3,5 positive, and write 2,4,6 for their respective mates. Draw an arrow from one positive point to another when the first is adjacent to the second's mate.

Arrows cannot be reciprocal. For example, if 14 and 23 are adjacent pairs, the points 2,4,5 cover all edges at 0,1,3. This violates the three-cover rule. This argument needs only cubic points in the closed neighborhood, and applies relative to any internal triple.

A second internal triple would intersect 135 by exclusion of $F$, so can be taken as 146. Relative to 135 and then 146 the reciprocal rule excludes all adjacencies of 2 with 3,4,5,6. The absence of claws 236 and 245 at 0 now forces the pairs 36 and 45, again reciprocal relative to 135. This two-triple exclusion also applies centered at any neighbor of 0.

Consequently each positive point has at most one outgoing arrow. For each positive point with none, the other two mates must be adjacent to avoid a claw at 0. At least one pair of mates is adjacent for the same reason. Each mate can occur at most twice outside its edge at 0. These requirements give the following exhaustive cases. A string of two labels in the table denotes adjacency. Only pairs going from a positive point to a different mate or joining two mates are listed.

| Arrows | Required adjacencies | Further options |
| --- | --- | --- |
| None | 24, 26, 46 | None |
| One | 14, 24, 26 | None |
| Two with a common target | 14, 45, 26 | None |
| A directed path | 14, 36, 24 | Possibly 26 |
| A directed cycle | 14, 36, 25, 24 | None |

For the path, the mate 4 already occurs twice. For the cycle the three mates have one spare occurrence each, so by symmetry exactly the pair 24 can be chosen. In the path case with 26, the three points 1,4,6 cover the edges at 0,2,3. This leaves the five rows without further adjacencies. Every listed pair has its third point outside the closed neighborhood.

### No arrows

Let the edges on the three pairs be $24a,26b,46c$. The outside points are distinct by linearity. At 2 the nonadjacent pairs 14 and 16 force $b,a$ respectively into $U_1$, so its last edge is $1ab$. Similarly there are edges $3ac,5bc$. This gives ten edges on ten points, contradicting sparsity.

### One arrow

Write the edges as $14a,24b,26c$. Here $a\ne b$ and $b\ne c$. At 2 the pair 16 forces $b\in U_6$. If $a=c$, the points $0,a,b$ cover the edges at 2,4,6, which is impossible.

Otherwise at 1 the pairs 23 and 25 force $a$ into both $U_3$ and $U_5$. At 3 the pair 45 forces the other element of $U_3$ into $U_4$ since the last edges of 3 and 5 already share $a$. Hence $U_3$ consists of $a,b$. At 6 the pair 25 forces the third element $d$ of $U_6$ besides $b,c$ into $U_5$. The additional edges are $3ab,5ad,6bd$, giving ten edges on at most eleven points.

### Two arrows with a common target

Write $14a,45b,26c$. The pair 16 at 2 and the pair 25 at 6 give

```math
U_2\subseteq U_6\cup\{a\},\qquad
U_6\subseteq U_2\cup\{b\}.
```

Both sets have size three and contain $c$. They are different since the remaining edges through 2 and 6 cannot share two points. Thus the two remaining edges are $2ad,6bd$ with $a,b,c,d$ distinct. At 2 the triples of neighbors $0,c,a$ and $0,c,d$ force $c$ adjacent to both $a,d$. Similarly at 6 it is adjacent to $b$. As $a,d$ and $b,d$ already occur together, the two free edges of $c$ must include $abc$. Again there are ten edges on eleven points.

### A directed cycle

Write $14a,36b,25c,24d$. At 1 the pair 23 gives $a\in U_2\cup U_3$, so $a=c$ or $a=b$ since $a\ne d$. The second possibility gives two internal triples 056 and $14a$ at 3. In the first possibility the three edges through 0, the edge 135 and the four edges just listed use at most ten points, so sparsity forces $a,b,d$ distinct. But the pair 45 at 3 forces $b$ into $U_4\cup U_5$, whose only elements are $a,d$.

### A directed path

Write $14a,24b,36c$. We have $a\ne b$, and $a=c$ would give the two internal triples 056 and $14a$ at 3. At 1 the pair 23 forces $a\in U_2$, so write the last edge there as $2ap$. At 2 avoidance of claws with 0 forces $b$ adjacent to both $a,p$. Since $a,p$ already lie together, these adjacencies require two different edges besides $24b$. In particular $c\ne b$, as $36b$ could supply neither adjacency.

The pair 45 at 3 forces $c\in U_5$, giving an edge $5cq$. At 5 the pair 16 forces $q$ into $U_1\cup U_6$. It cannot equal $a$, for then $a$ has no room to be adjacent to $b$. Thus the last edge at 6 has form $6qr$.

We have ten edges on 0 through 6 and the six outside labels $a,b,c,p,q,r$. Sparsity permits at most one coincidence among those six labels. We spell out the possibilities.

- If $p=c$, the three edges of $p$ are $2ap,36p,5pq$. Adjacency to $b$ requires $q=b$, a second coincidence.
- If $q=b$, the neighbors of $b$ from the ten edges are $2,4,5,c,6,r$. They cannot include both $a,p$ without a second coincidence.
- If $p=q$, adjacency to $b$ requires $r=b$, again too many coincidences.
- If $r=a$, the point $a$ has no room for $b$.

Linearity or distinctness within an edge excludes the other coincidences except $r=b$ or $r=p$. If $r=b$, the points $0,3,a,b$ cover all edges at 1,2,4,6. Only 03 and $ab$ are adjacent among the covering points, so ten edges are hit. This violates the four-cover rule.

Finally $r=p$ or all six outside labels are distinct. Take the ten points 0 through 6 and $a,b,q$. The five points $0,3,a,b,q$ cover every incident edge. Besides the ten already listed there are two further edges at $b$ and at most one further edge each at $a,q$. Thus $12\le e\le14$. By the five-cover rule $e=12$, so both extra edges meet $b$. In the remainder $c$ accounts for two exterior incidences, from $36c$ and $5cq$. The point $r$ accounts for another from $6qr$ and must lie in a different component. Take minimum transversals containing $c$ and $r$ in their respective components and a minimum transversal of the third component. Together with $0,1,2,b$ they cover all edges. This contradicts the required drop of five.

## Seven cross graphs

We now apply the [radius-three refinement](https://github.com/1337isnot1337/solved-conjectures/blob/f00a030c19058839c156f4f0451b4545971dbadb/research/erdos-757-transversals/RADIUS_THREE.md) from the parallel common-neighbor work, with the weights of (1). Keep the same root 0 with its cubic radius-three ball. We have just excluded any internal triple at 0. Call 1 through 6 the neighbors. Points outside 0 through 6 are outside points. A pair of neighbors from different pairs of the partition $12,34,56$ is a cross pair if they are adjacent. Denote such an adjacency by $ij$ and its actual triple by $ija$, with $a$ outside. The cross graph has maximum degree two, since there is no internal triple.

If all three bipartite graphs between pairs are matchings, complete them to perfect matchings. The result is a six-cycle or two triangles. In the cycle, opposite points are paired so one color class is a claw at 0. In the triangle case a missing edge would give a claw with the point of the other triangle in the unused pair. Thus both triangles are complete. To see why this is impossible, label them $x_i,y_i$ with cross edges within each letter and pair $x_iy_i$. Write $a_{ij},b_{ij}$ for the corresponding outside labels on $x_ix_j$ and $y_iy_j$. For distinct $i,j,k$, the neighbors $y_i,x_j,a_{ik}$ of $x_i$ have their first two nonadjacent. The full list of edges at $x_j$ shows it is nonadjacent to $a_{ik}$ as well. Thus $a_{ik}$ is one of $b_{ij},b_{ik}$. This gives nine edges on at most ten points.

Otherwise relabel with $13,14$ present. If 2 meets both 3 and 4 we get row I below. If it meets just 3, the triples of neighbors 245 and 246 force 2 and 4 between them to meet 5 and 6, and they have one slot each. This is II. If 2 misses both 3 and 4, each of 5 and 6 that is not adjacent to 2 must meet both 3 and 4. Since 3 and 4 each have only one spare occurrence, 2 meets at least one of 5 and 6. If it meets both, the rest is a matching on $34$ against $56$, giving III, IV or V. If it meets only 5 the result is VI.

| Row | Cross pairs |
| --- | --- |
| I | 13 14 23 24 |
| II | 13 14 23 25 46 |
| III | 13 14 25 26 |
| IV | 13 14 25 26 35 |
| V | 13 14 25 26 35 46 |
| VI | 13 14 25 36 46 |

Write $U_i$ for the outside points adjacent to $i$. Three observations suffice for the final five rows.

1. If $j,k$ are nonadjacent neighbors of $i$ among 1 through 6, then $U_i\subseteq U_j\cup U_k$ by claw exclusion.
2. All outside neighbors of $i$ are pairwise adjacent, since any two not on a common edge with $i$ would otherwise form a claw with 0. If $i$ has just one cross pair $ij$ labeled $a$, the remaining edge at $i$ has form $ipq$ with $p,q$ outside. Then $a$ must meet $p,q$ on **distinct** edges, since $p,q$ already lie together. Consequently $a$ cannot label any second cross pair.
3. If $13a,14b$ are edges then $a,b$ cannot both belong to $U_3\cap U_4$. Otherwise $0,a,b$ cover all edges at $1,3,4$, violating the three-point cover test.

**II.** Write $13a,14b,23c,25d,46e$. Applying observation 1 at 1 with $2,4$ forces $a=d$ or $a=e$, because $a$ is distinct from $b,c$. Observation 2 at 5 and 6 excludes both.

**III and IV.** Write $13a,14b,25c,26d$, and in IV add $35e$. Observation 1 at 1 with $2,3$ and $2,4$ gives $U_1\subseteq U_2\cup(U_3\cap U_4)$. In III, observation 2 at 3 and 4 makes $U_1$ disjoint from $U_2$, contrary to observation 3. In IV, observation 2 at 4 means $b$ cannot equal $c,d$ or $e$, although $b$ must be in $U_2\cup U_3$.

**V.** Write $13a,14b,25c,26d,35e,46f$. At 3 the pair $4,5$ forces $a=f$ or $a=c$. At 5 the pair $3,6$ forces $c=a$ or $c=f$. Thus $a=c$, and symmetrically $b=d$. Now $a$ has to be adjacent to $b,e$ by observation 2 at 1 and 3. If $b=e$, the three cross triples at that point leave no edge for adjacency with $a$. Otherwise the remaining edge at $a$ is $abe$, giving ten edges on at most eleven points.

**VI.** Write $13a,14b,25c,36d,46e$ and let the other edges through 2 and 5 be $2pq,5rs$. Observation 2 at 2 makes $c$ different from all four other labels. As in III and IV, $U_1\subseteq U_2\cup(U_3\cap U_4)$. By observation 3 at least one of $a,b$ is in $U_2$. Both cannot be, since $2ab,012,13a,14b,034$ would form $F_7$. Interchange 3 and 4 if necessary so that $a\in U_2$ and $b\notin U_2$. Hence $b=d$ and $a\ne e$ by observation 3. At 6 the pairs $3,5$ and $4,5$ give $U_6\subseteq U_5\cup(U_3\cap U_4)$, so $e\in U_5$. It is impossible for $b$ also to lie in $U_5$, by the same $F_7$ test at 6.

Now $a$ must be adjacent to $b,c$ by observation 2 at 1 and 2. Its known edges $13a,2pq$ allow neither adjacency, so $abc$ is an edge. Likewise $e$ must be adjacent to $b,c$ by observation 2 at 6 and 5, forcing $ebc$. This contradicts linearity.

## Row I by a four-point incompatibility argument

Write $13a,14b,23c,24d$. By observation 2 the adjacencies $ab,ac,bd,cd$ hold. Linearity permits only the coincidences $a=d$ or $b=c$. If both occur we have six edges on seven points, ignoring $056$. If only $a=d$ occurs the last edge at $a$ must be $abc$, giving seven edges on eight points. The other coincidence is symmetric. So all four labels are distinct.

Delete 0 through 4 with their seven incident edges. The set $`X=\{a,b,c,d\}`$ stays connected by the four adjacencies above. All points of $X$ and $`Y=\{5,6\}`$ have degree two in the remainder $R$. These are all the exterior contacts of the deleted edges, so there are no new isolates. The deleted edges are covered by $0,1,2$. If $R$ has $k$ components then

```math
s(R)<3\cdot480-5A-7B+C(k-1)=82+5\eta+C(k-1).
```

Each component away from $X$ touches only $056$, so it cannot be light. Since $160(k-1)\le s(R)$ we have $k=1$. The transversal number must fall by exactly three, since otherwise the bound drops by at least 480. Every member of $X$ is incompatible in $R$ with every member of $Y$. Indeed a minimum transversal containing a label $z$ and a point of $Y$ hits $056$ and the edge $ijz$ with $i$ in $12$, $j$ in $34$. Adjoining the other point of $12$ and the other point of $34$ covers all remaining edges of $H$.

Every edge $g$ of $R$ is critical, meaning its removal lowers the transversal number. Otherwise deleting it leaves either two or three light pieces, since $s(R)<83$ and we save $B=119$ before the component adjustment. No isolate can occur since $83-B+2C-A<0$. Each piece must contain a point of $X\cup Y$ since otherwise it meets only $g$ among the eight edges erased from $H$. The complete bipartite incompatibilities then give a forbidden pair in distinct pieces. Prescribe one point of that pair in each of the two pieces. With three pieces we can hit $g$ from the spare piece. With two, if either prescribed point lies on $g$ we are done as well. Otherwise take the piece containing two points of $g$. They are nonadjacent there, and the piece has slack below $83-B+C=13$. If its prescribed point were incompatible with both of them, the two-edge test would give slack at least 32. We can therefore take one of these points together with its prescribed point. In all cases we obtain a minimum transversal of $R$ through the forbidden pair.

Some pair in $X$ against $Y$ must be nonadjacent in $R$. Otherwise the four remaining edges at 5 and 6 use only $X\cup Y$, giving eleven edges on eleven points in $H$. Delete such an incompatible nonadjacent pair from $R$. The transversal number falls by exactly one, since each point is available but the pair is not. The four removed edges have eight remaining incidences. With $j$ surviving components of which $h$ are not light, and $i$ isolates, criticality gives

```math
160h<83+480-2A-4B+C(j-1)-Ai,\qquad 2j-h+i\le8.
```

Eliminating $j$ gives $(160-C/2)h+(A+C/2)i<83+480-2A-4B+3C<25$. Thus $h=i=0$, and the original inequalities now require $j=4$. Each piece then touches two different removed edges and every removed edge has two contacts. The resulting 2-regular bipartite graph has a perfect matching. Choosing minimum transversals through the matched contacts covers $R$ with one too few points, the last contradiction. There is no cubic ball of radius three.

## Counting points near low degree

This last step incorporates the [first-layer charge](https://github.com/1337isnot1337/solved-conjectures/issues/1345#issuecomment-7633956751) and [radius check](https://github.com/1337isnot1337/solved-conjectures/issues/1345#issuecomment-7634018634) from the parallel common-neighbor argument.

Call a point low if its degree is below three. Let $L_j$ be the layer at distance $j$ from the low points. Every low point has at most four neighbors. A point in any later layer uses one edge to reach the preceding layer, and neither of the other points of this edge can be in the next layer. Thus it too has at most four neighbors in the next layer.

For the second layer we can do better. Suppose a cubic point $x$ has exactly one low neighbor $v$. As $H$ has no leaf next to a cubic point, $v$ has degree two. We claim every cubic point on the other edge of $v$ is adjacent to $x$. After deleting $x$, the point $v$ is a leaf. In a connected remainder its edge has no cubic point by the leaf test. In a split, consider the possibilities from the first deletion.

- With just two terminals on one side, $v$ must be on that side. Otherwise both terminals on the two-terminal side have degree two and are compatible, and the third edge can be met from the other side. The two-terminal side is replaceable so the leaf test applies there.
- With all three edges crossing, the replaceable side has at least two degree-two terminals, giving the same contradiction.
- With a private edge on each side, the side avoiding $v$ has three degree-two terminals. The incompatibility argument for a private pair applies unchanged to this side, since both sides still have slack at least 32 by the two-edge test.

Thus the points on the surviving edge of $v$ have degree at most two in the remainder. This proves the claim.

Charge each incidence from $x$ in $L_1$ to a point of $L_2$ equally to the low neighbors of $x$. With at least two such neighbors, $x$ gives each at most two units. With just one, the claim reduces the four potential incidences by at least the number of cubic points besides $v$ on its other edge. A low point with four cubic neighbors receives at most eight units. With three, the two neighbors sharing the same edge at the low point contribute at most three each and the third at most two. With at most two the bound is immediate. Thus $|L_2|\le8|L_0|$.

## Conclusion

Let $d=n-m-2\ge0$. Multiplying Ouahchi's inequality by 32 gives $s(H)\ge 9d+3-\eta n$. As the maximum degree is at most three, $|L_0|\le3(n-m)=3d+6$. The exclusion of a cubic ball of radius three and the layer bounds give

```math
n\le (1+4+8+32)|L_0|\le45(3d+6).
```

Hence $\eta n\le3d/2+3$, contradicting $s(H)\lt0$. This proves (1) and the claimed lower bound.
