# A uniform gain for Sidon subsets via common neighbors

**Research candidate, 11 December 2026.** This is a lower bound for [Erdős 757](https://www.erdosproblems.com/757). The exact constant is open. This proof has no independent mathematical review or Lean verification. See the [source audit](SOURCES.md). The [induced-claw proof](../erdos-757-stability/CLAWS.md) in the parallel stability work supplies the first part of this argument. We give the dependence on the weights explicitly. The new step is to forbid a pair of common neighbors on a surviving edge. It leads to a small list of graphs on six neighbors and a contradiction using maximal cliques.

## Statement

Consider finite linear 3-uniform hypergraphs. Two edges have at most one point in common. We require two more properties.

- Every set of $r\ge2$ points spans at most $r-2$ edges.
- There is no copy of $F_7$ with edges $012,034,056,135,246$, where strings denote triples.

Ignore isolated points and write $n,m,c$ for the numbers of points, edges and connected components. A transversal meets every edge. Its minimum size is $\tau$. Put

```math
\epsilon=\frac1{201720},\qquad A=13-\epsilon,\qquad C=\frac{25}4,\qquad D=2+\epsilon.
```

We claim that

```math
60\tau\le An+15m+Cc.
\tag{1}
```

For a finite set of $N$ real numbers in which every four points determine at least five positive distances, draw the triples in arithmetic progression. By the [Gyárfás–Lehel reduction as presented by Ouahchi, `2](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/main/paper.tex), the system satisfies the two properties above and linearity. The largest subset with all positive distances distinct has size $h=N-\tau$. Indeed a repeated distance on disjoint pairs would give at most four distances on those four points, and a repeated distance on overlapping pairs gives a progression. The middle points are distinct and neither extreme of a component is a middle, so $m\le n-2c$. Hence

```math
60h\ge (32+\epsilon)N+(28-\epsilon)(N-n)+\frac{95}4c.
```

In particular the guaranteed fraction is at least $8/15+1/12103200$.

## A minimal failure

Suppose a counterexample to (1) has the fewest edges possible and call it $H$. Write

```math
s(J)=A n(J)+15m(J)+C c(J)-60\tau(J).
```

By additivity $H$ is connected. Every smaller system in the class has nonnegative slack. Call a point cubic if it lies on three edges. Adjacency means sharing an edge. A claw at a point means three pairwise nonadjacent neighbors. Distances and cliques refer to this adjacency graph. A point has property $R_j$ if all points within distance $j$ of it, itself included, are cubic.

We detail the local facts used from [the induced-claw proof](../erdos-757-stability/CLAWS.md). The change is that every point carries the same deduction $\epsilon$ in its weight. Deletions now save exactly $A$ per lost point. An added point costs at most 13 and adding edges never changes any old point's weight. Thus there is no charge for a change in the count of claws. All decimals in the proof denote rationals.

### Deletions and replacements

A connected piece is light if its slack is below 20. Every point of a light piece with at most $m(H)$ edges occurs in a minimum transversal. Otherwise deleting it and all its incident edges, say $d$ of them, would leave $\tau$ unchanged. This saves at least $A+15d-C(2d-1)>20$ since each remaining component contains a neighbor. In particular deleting any point in a light piece lowers $\tau$ by one.

An edge whose removal preserves $\tau$ costs at least $15-2C=2.5$ in slack, since its removal leaves at most three components. If, after deleting points, a light component touches just one removed edge, that edge has this property. On removing just that edge, the component is separate and a minimum transversal can be chosen to hit it. In a connected parent of slack below 2.5 this is impossible.

Deleting a degree-$`d`$ point from such a parent of slack $s$ gives $k$ remaining components of which $h_0$ are not light, and $i$ newly isolated points. Counting the $2d$ neighbors gives

```math
20h_0\le S=s+60-A-15d+C(k-1)-Ai,\qquad 2k-h_0+i\le 2d,
\tag{2}
```

where $S$ is the sum of remaining slacks. In particular

```math
(20-C/2)h_0+(A+C/2)i
\le s+60-A-C-(15-C)d.
```

For $s<0$ this excludes $d\ge5$. At $d=4$ it forces $h_0=i=0$ and then $k=4$. This is impossible. With $k=d$ and no isolates or heavy components the incidences between components and deleted edges give a 2-regular bipartite graph, since light components must touch distinct edges. A perfect matching lets the minimum transversals meet every removed edge without the deleted point. Thus $H$ has maximum degree three.

At $d=3$ and $s<2.35$, the estimates force $h_0=0$ and $i\le1$. If $i=1$ then $k\le2$ and $S<2.35+D+C-A<0$. A matching excludes $k=3$. Thus there are one or two light components, and no cubic point can be adjacent to a leaf (a point of degree one) in the parent. Also no edge can have two leaves and a degree-two point in such a parent. Deleting the degree-two point gives at least two isolates and at most two components, with $S<2.35+60-3A-30+C<0$.

Suppose deletion of a cubic point from a parent of slack at most $D$ splits it in two. The neighbors lying in a piece are its terminals. Both pieces touch at least two distinct deleted edges. If one has two terminals, it can be replaced by one edge on the terminals and a fresh point. A piece with three terminals on distinct deleted edges can be replaced by the triple on its terminals unless the opposite triple is an edge. If all three edges cross, at least one side admits replacement since otherwise there was already an $F_7$.

For completeness, these are [Ouahchi's replacements, with the sparsity check](../erdos-757-stability/PACKING.md#when-deleting-a-cubic-point-disconnects-the-graph). Each terminal in the replacement belongs only to the new edge and its edge through the deleted point. The two-terminal replacement has a fresh leaf. In the three-terminal case a new $F_7$ would require all three edges through the deleted point and the opposite triple. For sparsity, only a subset containing the new triple needs checking. With $b$ points from the opposite piece it spans at most $1+\max(0,b-2)$ edges, plus at most $\min(b,3)$ if the deleted point is also present. This meets the required bound. The remaining cases follow by deleting a leaf or taking a subsystem.

If a minimum transversal after replacement uses a terminal, extend that terminal to a minimum transversal of the old piece while retaining the other selected terminals. If it only uses the fresh point there, exchange it for a minimum transversal of the old piece. Thus replacing $L$ saves at most $\tau(L)-1$ transversal points. When the replacement reduces the number of edges, minimality gives

```math
s(L)\le D+3A+15+C-60<2.35 .
\tag{3}
```

A single-edge piece already has slack below 2.35.

### Pairs and the first deletion

Call two points compatible when some minimum transversal contains both. In a connected piece of slack below 2.35, **two degree-two points are compatible**. Indeed deleting an incompatible pair drops $\tau$ by just one, since each is available separately. With $j$ deleted edges and $a$ incidences of remaining points with those edges we obtain

```math
20h_0\le S=s+60-2A-15j+C(k-1)-Ai,\qquad 2k-h_0+i\le a .
\tag{4}
```

Here $(j,a)$ is $(3,5)$ for an adjacent pair and $(4,8)$ otherwise. The estimates force $h_0=i=0$, then $k\le2$ or $k\le4$, respectively. Both give $S<0$. The same calculation works for slack below 4.35 if every light component touches at least two removed edges.

In a split with a private pair $q,r$ in one piece and a single terminal $p$ there on a crossing edge, the other piece has the same pattern. On each side $p$ is incompatible with each of $q,r$. Otherwise one could cover the opposite private edge from the other side and save one point. Since $q,r$ are nonadjacent, add two edges $`\{q,r,w\},\{w,p,w'\}`$ with fresh points $w,w'$. Peeling at leaves preserves the forbidden-configuration and sparsity conditions. The transversal number rises by one because a transversal of the old size would use old points alone. There are fewer edges than in $H$. Thus each piece has slack at least $60-2A-30\ge4$.

**Deleting an $R_1$ point of $H$ leaves a connected system of slack below $D$.** In a split every terminal would have degree two. In the two-terminal or the fully crossing case, (3) supplies two compatible terminals on different edges and the opposite side can cover the third. In the private-pair case each side has slack below $D+C-4<4.35$. If any edge preserves $\tau$ upon removal, this leaves three light components of total slack below 1.85, with no isolates. The incompatibilities must all persist in one component. In fact points in different components can be selected together and a spare component can cover the removed edge. If all three points are together, a spare component still covers that edge. Applying the two-edge test within that component contradicts its slack below 4. So (4) applies with slack below 4.35, again impossible.

### Why an $R_2$ point has no claw

Here is the three-point argument of [the stability proof](../erdos-757-stability/CLAWS.md#three-simultaneous-deletions) with the present numerical margins. Suppose $x,y,z$ are pairwise nonadjacent neighbors of an $R_2$ point $v$. Deleting any one leaves a connected system by the first deletion. Deleting any two leaves at most two light components and no isolate. If there are two, each touches at least two edges of **each** deleted point by considering both orders.

Delete all three points, with their nine edges, leaving $k$ components and $i\ge1$ new isolates including $v$. Every isolate was cubic and belonged to a deleted edge through each of $x,y,z$. The total residual slack satisfies

```math
0\le S<3D+C(k-1)-Ai.
```

Each deleted point meets all but at most one component, as restoring it with its edges also restores every isolate. No component is missed by two points since restoring two gives a connected system. At a component missed by one point, each other point has at least two terminals on distinct edges, by the two deletion orders.

Each point has $6-i$ neighbors left, so $k\le7-i$. This excludes $i\ge3$ by the slack bound. If $i=2$ it forces $k=5$, with each point giving single terminals to four components, impossible at a missed component. Thus $i=1$, and the same argument excludes $k=6$. Now $S<18.01$ and the transversal number has fallen by exactly three, since any smaller fall subtracts at least 60 from the bound.

For each deleted point its three edges have one, two and two terminals left. They cannot be matched to distinct components since that saves a point. If the point meets at least three components, Hall's theorem therefore puts the singleton and a pair in one component, and the other pair in two different components. Indeed confining both pairs to one component reaches at most two in total. This distribution $3,1,1$ excludes $k=5$. For $k=4$ each point misses a different component and would need at least two terminals in each of the other two missed components. This too is impossible. The slack bound forces $k\ge3$, so $k=3$ and $S<5.51$.

Every point meeting all three components has its three-terminal component of slack at least 4 by the two-edge test. All such points therefore put their three terminals in the same component $L$. If there are two such points, take $L$ together with these two points, $v$ and their four edges having surviving terminals wholly in $L$. The result is connected and has transversal number at most $\tau(L)+1$, since otherwise its slack is below $5.51+3A+4\cdot15-120<0$. Finish by taking the third point, and minimum transversals in the two remaining components, each hitting one of the two outstanding edges. This saves a point. If exactly one point meets all three components, it needs two terminals in each of the two different components missed by the other points, again impossible.

Thus each component is missed by exactly one point. If $z$ misses $L$, then in the deletion of $x,y$ the opposite component has a leaf $v$ next to the cubic point $z$. Its slack is at least 2.35. Hence neither $x$ nor $y$ can give four terminals to $L$, by (3) on the other side. Each point distributes its terminals as $0,2,3$. Some component gets a two and a three because the total number of threes is odd. It has slack below 2.35 by (3). The three terminals must be on distinct edges by the two-edge test. Since the opposite piece cannot be replaced, the three terminals form an edge. They are pairwise incompatible, as selecting two lets the opposite side cover the third incident edge. Thus at least two are leaves by (4), and then the third is a leaf too by (2). This needs three terminals from the point contributing only two. The contradiction excludes the claw.

## Common neighbors on a surviving edge

Take two nonadjacent points $x,y$ neighboring an $R_4$ point $a$. Suppose an edge $`f=\{a,b,w\}`$ disjoint from $x,y$ contains another common neighbor $b$. Put $`J=H-\{x,y\}`$. Each point of $J$ adjacent in $H$ to one of $x,y$ is called a terminal for that point. All terminals were cubic. Common terminals are leaves in $J$ and other terminals have degree two. We will use the following observation at any common terminal $p$. The two other points of the surviving edge through $p$ are terminals too. Otherwise an exception together with $x,y$ would give a claw at $p$, which has property $R_2$.

### A third point adjacent to just one is impossible

By this observation $w$ is a terminal. Suppose it is adjacent to $x$ alone, and write the edges through $x$ as

```math
\{x,a,p\},\quad \{x,b,r\},\quad \{x,w,s\}.
```

Write $`g=\{w,u,t\}`$ for the other edge through $w$ in $J$. It is redundant in $J$, meaning that removing it preserves the transversal number. Indeed, in a minimum transversal after removing $g$, exchange the selected point of $f$ for $w$ if necessary. This works since $a,b$ are leaves.

**If $J$ is connected**, it has slack below $2D$. Removing $g$ leaves exactly three light components with no isolate, of total slack below $2D-2.5$. Fewer components or an isolate would consume too much slack. One is the single edge $f$. Call the others $P,Q$, containing $u,t$ respectively.

Each of $P,Q$ has a terminal for $x$. Otherwise in $H-y$ removing $g$ separates a light component which can cover $g$ by itself, impossible since $s(H-y)<D$. The points $p,r$ must be on the same side. Otherwise choose them in minimum transversals of their components, and choose $w$ on $f$. This covers $g$ and all three edges of $x$ while paying only $\tau(J)=\tau(H-y)-1$. Thus, after relabeling, $p,r$ are in $P$ and $s$ is in $Q$.

At $a$, the neighbors $w,y,p$ cannot form a claw. As $w$ misses $y$, either $p$ is a terminal for $y$ or $p=u$. The same holds for $r$ by using $b$.

First exclude $u=p$ (and symmetrically $u=r$). Then $p$ is not a terminal for $y$, since it survives deletion of $g$. But $r$ is a common terminal. In $P$, $p$ is a leaf too, since it lost both an edge through $x$ and $g$. If the surviving edge through $r$ contains $p$, its two leaves force $P$ to be a single edge by (2). This is impossible, as its third point would have to be a terminal for $y$ alone and would still have degree two in $P$. Thus the two other points on the surviving edge of $r$ are both terminals for $y$ in $P$. However $s$ must also be a terminal for $y$, paired with $b$. Otherwise at $w$ the three neighbors $b,u,s$ would be independent. Indeed $b,u$ are nonadjacent and $u,s$ cannot be adjacent through $x$, through $y$, or across the split. So one edge through $y$ has neither of its other points in $P$. The other two edges through $y$ cannot contain three points of the surviving edge of $r$ by linearity. This excludes $u=p$.

If $u,s$ are nonadjacent in $H$, avoiding claws at $w$ with $u,s$ and either $a$ or $b$ forces the two edges of $y$ through $a,b$ to pair them with $u,s$ in some order. In fact neither $a$ nor $b$ can meet $u,s$ through $f$ or its edge with $x$. Hence both $p,r$ are terminals for $y$ and share its third edge. The only terminals in $P$ are $p,r,u$. The surviving edge through $p$ in $J$ must therefore be $`\{p,r,u\}`$ by the observation above, violating linearity.

If $u,s$ are adjacent, their common edge must be $`\{y,u,s\}`$. They belong to different pieces after deleting $g$, and their common edge can be neither $g$ nor the edge through $x,s$. Thus $p,r$ are terminals for $y$. They must be paired with $b,a$ respectively. The surviving edge through $p$ must again be $`\{p,r,u\}`$. Now the ten points $x,y,a,b,w,p,r,s,u,t$ span the six edges through $x,y$ together with $`f,g,\{p,r,u\}`$. This violates sparsity.

**If $J$ is disconnected**, write $L$ for the side containing $f,g$ and $K$ for the other side. The slack of $L$ is at least 2.5 by redundancy of $g$. In either deletion order the private-pair split is impossible. Indeed each side would have slack at least 4 and hence below $2D+C-4<6.26$. Removing $g$ from $L$ would leave three light pieces without isolates, with total slack below $6.26-2.5<4$. As in the first-deletion argument the incompatibilities persist in one piece, impossible by the two-edge test.

Thus $K$ is the replaceable side in at least one order, since $L$ cannot be replaced by (3). In fact $s(K)<2.35$, and each of $x,y$ has two or three terminals in $K$ on distinct edges. Four terminals there would make $L$ replaceable. For either point its terminals in $K$ are pairwise incompatible. Selecting two would let $L$ cover the remaining incident edge, saving a point. Consequently at most one terminal of each kind is of degree two in $K$.

There is at least one common terminal in $K$. If there are two or more then the union of the two terminal sets in $K$ has size at most four. The surviving edges of two common terminals must coincide, since they consist of terminals and distinct edges span at least five points. They contain two leaves, making $K$ a single edge by (2). All three of its points are therefore common terminals. Together with $a,b$ this gives at least five common neighbors of $x,y$. Their two neighborhoods and the points $x,y$ contain at most nine points spanning eight edges, the six through $x,y$, $f$ and the edge of $K$. Again sparsity fails.

If there is just one common terminal $c$ in $K$, then the terminal sets there are $`\{c,d\}`$ for $x$ and $`\{c,e\}`$ for $y$. The surviving edge through $c$ is $`\{c,d,e\}`$. The other edge in $K$ through $d$ has a point $z$ different from $d$ and nonadjacent to $e$, since the other edge through $e$ in $K$ can meet it at most once. Neither $e$ nor $z$ is adjacent to $x$. This gives a claw at $d$ with neighbors $x,e,z$, a contradiction. This finishes the disconnected case.

### All three common is impossible as well

Now assume $a$ has property $R_5$. By the preceding argument $f$ must consist entirely of common terminals. Write $`f=\{a_1,a_2,a_3\}`$, with the six incident edges to $x,y$ given by

```math
\{x,a_i,p_i\},\quad \{y,a_i,q_i\},\qquad 1\le i\le3 .
```

Suppose $p_i=q_j$ for $i\ne j$ and write $k$ for the remaining index. The points $p_i,a_k$ are nonadjacent, by the complete list of edges at $a_k$. They have common neighbors $y,a_i$ on $`\{y,a_i,q_i\}`$. The preceding argument applies with $a_i$ as the $R_4$ point. Thus $q_i$ is a common neighbor too, forcing $q_i=p_k$ by adjacency to $a_k$. Similarly on $`\{x,a_j,p_j\}`$ we get $p_j=q_k$. This gives seven edges on eight points, impossible.

So the sets of $p$'s and $q$'s are disjoint. The $p$'s form a clique. Otherwise the two nonadjacent ones together with the remaining $a_k$ give a claw at $x$. Likewise the $q$'s form a clique. Also $p_i,q_i$ are adjacent, since otherwise they form a claw at $a_i$ with any other point of $f$. The three $p$'s do not form a hyperedge, as this gives $F_7$ with center $x$ and opposite edge $f$. Likewise for the $q$'s. Each $p_i$ therefore uses its two remaining edges to meet the other two $p$'s, one on each edge. Similarly for each $q_i$. The edge meeting both $p_i,q_i$ would need another $p$ and another $q$, which is impossible.

We have proved that for a point $a$ with property $R_5$, on any edge $f$ through $a$, two nonadjacent neighbors of $a$ outside $f$ cannot both be adjacent to another point of $f$.

## Six possible neighborhoods

At any $R_5$ point $a$ label the neighbors $0,1$ on the first edge, $2,3$ on the second and $4,5$ on the third. Write down the graph $B$ of adjacencies **between** these pairs. Adjacencies within the three pairs are implicit. Two rules apply.

1. No independent choice of one point from each pair is possible, by the claw exclusion.
2. If a point has neighbors in $B$ in both other pairs, those neighbors are completely joined across the pairs. Otherwise the preceding common-neighbor result fails on the edge of that point through $a$.

Up to permuting the pairs and exchanging partners the list is as follows. The last column gives the degrees in $B$, in order.

| Type | Edges of $B$ | Degrees |
| --- | --- | --- |
| I | 02 03 12 13 | 222200 |
| II | 02 03 14 15 | 221111 |
| III | 02 03 04 15 24 34 | 312231 |
| IV | 02 04 13 15 24 35 | 222222 |
| V | 02 03 04 05 24 25 34 35 | 403333 |
| VI | 02 03 04 05 12 13 14 15 24 25 34 35 | 444444 |

To prove the list, a connected component of $B$ using all three pairs contains a triangle by rule 2. Starting with the triangle, any new point adjacent to the current complete tripartite subgraph joins every point in both other parts by two applications of rule 2. Thus the component is complete tripartite. Part sizes $2,2,2$ and $2,2,1$ give VI and V. For $2,1,1$ the two remaining points must be joined by rule 1. For $1,1,1$ every two of the three remaining points must be joined. These are III and IV.

Otherwise each component uses at most two pairs. A matching of at most three edges forbids at most six of the eight choices, so some point meets both members of another pair. If its partner belongs to the same component, all four cross edges must be present by rule 1, giving I. Otherwise its partner must meet both members of the third pair, giving II. An [optional exhaustive check](check_profiles.py) also tests all 4096 graphs.

### Large maximal cliques

Type VI closes a seven-point clique, all of whose points already have six neighbors. It would have seven edges on seven points by cubicity, contradicting sparsity.

At an $R_6$ point types I and III are impossible. Each has a maximal clique of size five through the point, as is seen by adding the three implicit pairs to the table. Every point of this clique has property $R_5$ and must itself be I or III since these are the only types with a maximal five-clique through the center. In type I two hyperedges through the point lie inside that clique. In III there is exactly one. The total number of such incidences is between five and ten and divisible by three. Three linear triples require at least six points, so the clique has just two triples and contains four points of type III.

Consider one of these type III points, with its five-clique consisting of itself and $0,2,3,4$. Its edge with $0,1$ leaves the clique. The outside point $1$ has exactly one neighbor in common with the center besides $0$, namely $5$. It also has exactly one neighbor in common with $0$ besides the center, as $0$ is a type III member of the same clique. Indeed $0$ has an edge with one other clique point and an outside point, so cannot be I. For an edge $uv$ of the adjacency graph the number of common neighbors besides the third point of its hyperedge is the degree of $v$ in the cross graph at $u$, equivalently the degree of $u$ at $v$. At point $1$ we therefore see a paired set of degrees $1,1$. Only type II allows this, and there the two members of such a pair have the **same** extra common neighbor with the center. This would make $5$ adjacent to $0$, contrary to III.

Type V is impossible at an $R_7$ point. The center and $0$ lie in a six-clique, and their last neighbor is $1$ in both cases. At $1$ these two points have cross degrees zero. This forces type I there, which is excluded at an $R_6$ point.

### Cliques of size four

Suppose now there is an $R_7$ point $a$. Only II and IV remain there. For both, the point belongs to exactly two maximal four-cliques. Apart from the point itself these partition its six neighbors. Any point of property $R_5$ lying in a maximal four-clique has type II or IV, since none of the other rows has such a maximal clique through the center. Maximality here can be tested within one neighborhood, since an extension would have to be adjacent to its center.

Each four-clique contains at most one triple. For II the two cliques each have a triple through the point, and its third incident edge joins the point to the two members omitted by those triples, one in each clique. In IV neither clique contains a triple through the point.

There must be a maximal four-clique $U$ containing no triple, with every point of $U$ at distance at most two from $a$. To see this start with a four-clique through $a$. If it has a triple, take a point $b$ on that triple. It has type II. On its third incident edge let $w,w'$ be the omitted members of its two cliques, as described above. Both are type IV since each is omitted in a clique containing a triple. At $w$ the other four-clique must contain $w'$, because $w'$ is a neighbor outside the first clique. This new clique contains no triple, since that would use at least one of $w,w'$. It is within distance two of $a$ as $w$ can be chosen in the original clique.

Write $`U=\{b_1,b_2,b_3,b_4\}`$. All four points have property $R_5$. Let $U_i$ be the other four-clique through $b_i$. For $i\ne j$ write $t_{ij}=t_{ji}$ for the third point on the edge through $b_i,b_j$. It is outside $U$, so it lies in $U_i$ and $U_j$. These six points are distinct. Equality for pairs with a common index violates linearity. Equality for disjoint pairs would extend $U$ to a larger clique. Hence $U_i$ consists of $b_i$ and the three $t_{ij}$ with $j\ne i$. The resulting ten points each have six neighbors among the ten, using $U,U_i$ at $b_i$ and $U_i,U_j$ at $t_{ij}$. No other neighbor is possible in maximum degree three. This gives ten hyperedges on ten points, contrary to sparsity.

## Counting the layers

Thus every point is within seven steps of a point of degree below three. Put $e=n-m-2\ge0$. The number $k$ of such points satisfies $k\le 3(n-m)=3e+6$. Let $L_j$ be the layer of points at distance $j$ from this set. A point has at most four neighbors in the next layer, since a noninitial point uses one of its three edges to reach the preceding layer and the third point of that edge is no farther away. Thus $|L_j|\le4^j k$.

For $j\ge3$, each point in $L_j$ has property $R_2$. Its neighbors in $L_{j+1}$ form a clique, since two nonadjacent ones would give a claw with a predecessor. If there are $r$ such neighbors then each already has $r$ neighbors in the current or preceding layer relative to itself. Thus its number of neighbors in $L_{j+2}$ is at most $6-r$. Since $r(6-r)\le9$, we have $|L_{j+2}|\le 9|L_j|$. Summing the bounds gives

```math
n\le [1+4+16+64+64(4+9+36+81)]k=8405k .
```

By [Ouahchi's Theorem 1](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/main/paper.tex), $15\tau\le3n+4m+2$ in this connected system. Multiplying by four gives

```math
s(H)\ge e+\tfrac14-\epsilon n
\ge e+\tfrac14-\frac{8405(3e+6)}{201720}
=\tfrac78 e\ge0.
```

This contradiction proves (1) subject to the verification status above.
