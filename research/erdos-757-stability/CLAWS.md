# A transversal bound from induced claws

**Research proof draft, 11 December 2026.** This strengthens the neighborhood method. It uses the [source audit](SOURCES.md), in particular Ouahchi's theorem. The unresolved case is now concentrated on vertices whose neighbors contain no independent triple. No claim of the exact Sidon constant.

## Result

Let $H$ be a finite linear 3-uniform hypergraph with no copy of the five triples 012, 034, 056, 135, 246. Require that every set of $r\ge2$ vertices spans at most $r-2$ edges. Ignore isolated vertices. Write $n,m,c$ for its vertex, edge and component counts and $\tau$ for its minimum transversal size. We use adjacency to mean membership in a common edge.

Count in $g$ each vertex of degree one or two, and each degree-three vertex having three pairwise nonadjacent neighbors. Those three neighbors and their center induce a claw in the adjacency graph. We prove

```math
60\tau+g/512\le 13n+15m+25c/4.
```

The elementary [progression reduction](PACKING.md#configuration) gives a Sidon subset of size at least

```math
\frac{8N}{15}+\frac{28(N-n)+15(n-m)-25c/4}{60}
+\frac{g}{30720}
```

for a (4,5)-set of size $N$. In particular the gain per counted point is independent of the distances between claws. A sequence tending to the density 8/15 must have only $o(N)$ counted points, since $n-m\ge 2c$. In such a sequence even the sum of the degrees at points of degree above three is $o(N)$, by summing the degree deficits $3-d$ and using $3(n-m)\ge0$.

## Local bounds

Write $C=25/4$, $\eta=1/512$, $A=13-\eta$, $D=2+\eta$. Take a counterexample with the fewest edges, necessarily connected by additivity. Use the slack

```math
s(J)=13n(J)+15m(J)+Cc(J)-60\tau(J)-\eta g(J).
```

All graphs in this class with fewer edges have nonnegative slack. Unlike the two-point argument, a claw replaces the restrictions on short cycles. A surviving counted point stays counted under deletion. It either loses degree and is counted by its degree, or keeps an independent triple. Thus each lost point saves at least $A$ in the weight. Every use of a decimal below is a rational inequality.

Say a connected piece is light if its slack is below 20. Every point of a light piece belongs to some minimum transversal, since otherwise deleting that point of degree $d$ saves at least $A+15d-C(2d-1)>20$ without lowering $\tau$. Here the deletion creates at most $2d$ components. Whenever a light remaining component after vertex deletions touches only one deleted edge, its minimum transversal can be chosen through a point of that edge. Removing just that edge from the parent graph therefore keeps $\tau$ unchanged. This costs at least $15-2C=2.5$ in slack since one edge deletion leaves at most three components. Thus in a connected parent of slack at most $D$ every light piece touches at least two removed edges.

Consider deleting a degree-$`d`$ point in a connected parent of slack $s\le D$. Denote the number of remaining components by $k$, the number of new isolates by $i$, and the number of remaining non-light components by $h$. The sum $S$ of remaining slacks satisfies

```math
20h\le S\le s+60-A-15d+C(k-1)-Ai,\qquad 2k-h+i\le 2d.
```

The second inequality counts neighbors. In the original counterexample $s<0$. Eliminating $k$ gives

```math
(20-C/2)h+(A+C/2)i
\le s+60-A-C-(15-C)d.
```

This excludes $d\ge5$. At $d=4$ it forces $h=i=0$ and then $k=4$. The bipartite incidences between the four edges and four pieces are 2-regular. A perfect matching lets the minimum transversals hit all removed edges, impossible. The maximum degree is at most three.

For a cubic deletion with $s\le D$ the last inequality forces $h=0$, $i\le1$. If $i=1$ then $k\le2$ and $S\le2D+C-A<0$. Thus $i=0$. The same matching argument excludes $k=3$. A connected remainder has slack at most $s+D$, and a split leaves two light pieces of total slack at most $s+D+C$. Also a piece of slack below 2.35 cannot have a cubic neighbor of a leaf. The same argument with $s<2.35$ still forces $h=0,i\le1$ and excludes $i=1$. Such a piece cannot contain an edge with two leaves and a degree-two point either. Deleting that point gives at least two isolates and at most two components, with slack below $2.35+60-3A-30+C<0$.

## Two-terminal tests

Two points are compatible if some minimum transversal contains both. In a connected piece of slack below 2.35, every two degree-two points are compatible. To see this, an incompatible pair lowers $\tau$ by exactly one on deletion, since each point is available but the pair is not. With $j$ deleted edges and $a$ remaining boundary points before dropping isolates, we have

```math
20h\le S<2.35+60-2A-15j+C(k-1)-Ai,\qquad 2k-h+i\le a.
```

Here $(j,a)=(3,5)$ or $(4,8)$ according as the pair is adjacent or not. Eliminating $k$ gives $h=i=0$, and $k\le2$ or $k\le4$, respectively. Both give $S<0$.


If a cubic deletion splits a parent $J$ with $s(J)\le D$, the original neighbors in each piece are called terminals. As in [the replacement argument](PACKING.md#when-deleting-a-cubic-point-disconnects-the-graph), two terminals can be replaced together with their piece by one triple on the terminals and a fresh point. Three terminals on three distinct removed edges can be replaced by a triple on the terminals unless the opposite three already form an edge. If both sides have this shape, at least one is replaceable. The proof uses sparsity and exclusion of the five-edge configuration. For a replaceable piece $L$ with more than one edge, the new graph has fewer edges and $s(L)$ is at most

```math
s(J)+39+15+C-60+42\eta <2.35 .
```

Indeed extend one selected terminal to a minimum transversal of $L$, keeping any other selected terminals, or exchange the fresh point for a minimum transversal. Any lost count outside $L$ upon adding a triple is at an endpoint or an old neighbor of an endpoint. The allowance of 42 points even permits two new triples. A single-edge piece itself has slack below 2.35.

## The first deletion

A degree-three point all of whose neighbors are cubic cannot split the original counterexample. Indeed every terminal would have degree two after deletion. If there are two terminals on one side, or if all three edges cross, a replaceable side supplies two compatible terminals on different edges. The opposite light piece can hit the remaining edge, a contradiction.

The only other pattern has a private pair $q,r$ on each side and one terminal $p$ from the crossing edge. On either side $p$ must be incompatible with both $q,r$, since the opposite private edge is easily hit. The points $q,r$ are nonadjacent by linearity. We recall Ouahchi's two-edge test. Add triples $`\{q,r,w\}`$ and $`\{w,p,w'\}`$ to that piece, with fresh points $w,w'$. They can be peeled in reverse order at leaves, so sparsity and the forbidden-configuration condition persist. There are fewer edges than in the original graph. Incompatibility forces an increase in $\tau$ by one. Thus each side has slack at least $4-42\eta>3.91$, and hence below $D+C-3.91<4.35$.

In such a side the incompatible degree-two pair $p,q$ is impossible. Indeed, after deleting it a light piece meeting only one removed edge would give a redundant edge. Deleting this one edge leaves total slack below $4.35-2.5=1.85$ and must give three components without isolates, since otherwise the cost is at least $15-C$. If $p$ and either forbidden partner are in different components, take minimum transversals through both and hit the edge from the third component. Otherwise both incompatibilities persist within one component, since another component can cover the edge. The two-edge test rules this out. Consequently the pair test above applies with 4.35 in place of 2.35. Even the adjacent case needs slack at least $2A+45-60-C>4.74$. This proves the assertion.

## Three simultaneous deletions

Write $d_0=n-m-2\ge0$. Four times Ouahchi's inequality gives $s(H)\ge d_0+1/4-\eta g$. Thus $g>512d_0+128$. There are at most $3d_0+6$ vertices of degree below three and at most $1+4+16=21$ vertices within distance two of each. As $21(3d_0+6)<g$, some counted $v$ is surrounded through distance two by cubic points.

Choose three pairwise nonadjacent neighbors $x,y,z$ of $v$. Denote this triple by $T$. Deleting any one of them leaves a connected graph of slack below $D$ by the first-deletion result. Deleting any two leaves at most two components and no new isolate. In a split both sides are light and both touch at least two incident edges of the second deleted point, in either order.

Delete all three and call the remainder $R$. There are $i\ge1$ isolated points including $v$ to drop. Each lost point outside $T$ has degree three originally and belonged to one deleted edge from each of $x,y,z$. There are nine different deleted edges. For the $k$ components left we have

```math
0\le s(R)\le s(H)+3D+C(k-1)-Ai.
```

In particular $k\ge3$. We say a point of $T$ meets a component if it has a neighbor there. Restoring that point and its edges also restores all $i$ isolates. Thus it misses at most one component, since deleting the other two points left at most two. No component is missed by two points, by connectivity after one deletion. A missed component gets at least two terminals from each other point on different incident edges, by the two deletion orders.

Each of the three points has exactly $6-i$ neighbors in $R$. Thus $k\le7-i$. If $i\ge3$ the slack estimate is impossible. If $i=2$, it requires $k=5$ and each point distributes four terminals to four different components, impossible at a missed component. Hence $i=1$. The same argument rules out $k=6$. For $k\le5$ we get $s(R)<18.02$, so all pieces are light. Also $\tau(R)=\tau(H)-3$, since a smaller drop would subtract at least 60 from the upper bound.

For any $u$ in $T$ the three edges through it have one, two and two terminals respectively in $R$. They cannot be matched to three distinct components. Such a matching would cover these edges by choices within minimum transversals, and the other two points of $T$ would finish a cover saving one point. By Hall's theorem, if $u$ meets at least three components, two of its edges must have all terminals in the same component. These must be the singleton and one pair, since otherwise the third edge reaches just one more component. The distribution is therefore exactly **3,1,1**, with the last edge joining two distinct other components.

This excludes $k=5$. If $k=4$ all three points have distribution 3,1,1,0 with distinct missed components. Each point would have to give at least two terminals to each of the other two missed components. This is impossible. Consequently $k=3$ and $s(R)<5.52$.

## The final three components

Call a member of $T$ full if it meets all three components. For each full member the component receiving three terminals must have slack above 3.91. Indeed the singleton must be incompatible with either partner of the private pair, since the last edge can be hit from another component. Apply the two-edge test. Thus all full members have the same three-terminal component $L$.

If two members, say $x,y$, are full, take $L$ together with $x,y,v$ and their four edges having their surviving terminals entirely in $L$. This connected subhypergraph has a transversal of size at most $\tau(L)+1$. Otherwise its slack is below

```math
5.52+3\cdot13+4\cdot15+42\eta-120<0.
```

Here too the old counts lost are confined to old attachment points or their neighbors. At most six old points are used, each with at most six neighbors. Finish by taking $z$ and minimum transversals from the other two components, one hitting the last edge of $x$ and one the last edge of $y$. This contradicts $\tau(H)=\tau(R)+3$. Exactly one full member is also impossible. The two others miss distinct components, each needing at least two terminals from the full member.

It remains that no member is full. Each component is missed by a different member. For any component $L$ missed by $z$, both $x,y$ give at least two terminals there. In the two-point deletion of $x,y$, the opposite component contains the leaf $v$ next to the cubic point $z$, so has slack at least 2.35. Therefore neither $x$ nor $y$ gives four terminals to $L$, since the opposite side with two terminals would be replaceable. Thus each row of the terminal-count matrix is a permutation of 0,2,3. Some column must contain both a 2 and a 3, as the total number of 3 entries is odd.

Take such a column with two terminals from $x$ and three from $y$. The two-terminal replacement gives $s(L)<2.35$. On the $y$ side the three terminals cannot be mixed, by the two-edge test. All three edges through $y$ therefore cross in the two-point deletion. The opposite component cannot be replaced, so the three terminals in $L$ form an edge. Any two of them must be incompatible since a third edge can be hit on the opposite side. Thus at least two have degree one in $L$, by compatibility for degree-two points. The third cannot have degree two by the two-leaf calculation. But if all three are leaves then all three lost an edge through $x$ as well as one through $y$, impossible with just two $x$ terminals. This is the final contradiction.
