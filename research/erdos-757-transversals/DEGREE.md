# A degree reduction for Ouahchi's proposed inequality

A **system** here is a finite linear 3-uniform hypergraph with no copy of the five-edge configuration

```math
F_7=\{012,034,056,135,246\}.
```

Each string denotes a triple. Linearity means that two distinct triples have at most one common point. Write $n,m,\tau$ for the numbers of points and edges and the minimum size of a transversal, a set meeting every edge. For this proof keep isolated points, even after a deletion. Put

```math
p(J)=3n(J)+2m(J)-11\tau(J).
```

This is additive, with value 3 on an isolated point. Call a connected system **tight** if $p=-1$. The proposed inequality is equivalent to $p\ge-1$ on connected systems. A point is **available** if it belongs to some minimum transversal. A pair is **compatible** if one minimum transversal contains both.

**Claim.** Suppose the proposed inequality fails, let $M$ be the fewest edges of a connected counterexample, and let $H$ be such a counterexample. Then $`\Delta(H)\le 4`$. For a degree-four point $x$, deleting $x$ and its incident edges leaves exactly two components, both tight. One of them, $C$, satisfies $`2m(C)-1\ge M`$, and the other has every pair compatible.

## Basic counts

For any smaller connected system, meaning one with fewer than $M$ edges, we have $p\ge-1$. If a point $v$ of positive degree $d$ is unavailable in a connected system $J$ with at most $M$ edges, then $`\tau(J-v)=\tau(J)`$. Indeed a smaller transversal after deletion could be extended by $v$ to a minimum one containing it. Every component of $J-v$ contains one of its $2d$ neighbors. Consequently

```math
p(J)=p(J-v)+3+2d\ge 3.
```

In particular every point of $H$ is available. Also every edge of $H$ is critical, in the sense that removing just that edge reduces $\tau$ by one. Otherwise removing the edge gives a system of value $p(H)-2\le-4$ with at most three smaller components.

We use the following observation repeatedly. In an edge-critical system, delete some points and the edges meeting them. If a remaining component with all points available touches just one removed edge $f$, then in the system with **only** $f$ removed that component is still separate. Choose its minimum transversal through a point on $f$. Together with minima on the rest this contradicts criticality.

## Two copies exclude small tight systems with leaves

Let $K$ be a smaller connected tight system such that $2m(K)-1\lt M$. We show that it has no point of degree one. Suppose $z$ is such a point, on $`f=\{z,a,b\}`$. If removing $f$ preserves $\tau$, the resulting value is $-3$ despite one isolated point and at most two more components. Thus removing $f$ decreases $\tau$ by one.

Delete $f$ and discard $z$, retaining the other points. The resulting system $R$ has

```math
p(R)=-1-2-3+11=5.
```

Both $a,b$ are unavailable in $R$, since a minimum transversal through either would cover $K$ too. Every component contains one of them. A component containing an unavailable point has value at least 3, also true for an isolate. Hence $R$ is connected, with $a,b$ distinct and nonadjacent by linearity of $K$.

Take two disjoint copies of $R$, identify their copies of $a$ to a single point $u$, and insert $`g=\{u,b_1,b_2\}`$, using the two copies of $b$. Call the result $D$. It is connected and linear because $a,b$ were nonadjacent.

Here is a check of the forbidden configuration. The incidence graph of $F_7$ is a subdivision of $K_{3,3}$. On one side put the three edges through 0, and on the other put 0 and the two edges avoiding 0. Subdivide just the six links to these latter edges, once each. This graph remains connected upon removing any one node, and also upon removing the two ends of any single link. For the latter assertion, removing the ends of an unsubdivided link leaves a subdivided $K_{2,2}$ with possible pendant nodes. On a subdivided link one deletes a branch node and an adjacent subdivision node, leaving a subdivided $K_{2,3}$ with possible pendant nodes. Thus a copy avoiding $g$ could not straddle the two sides of $u$. A copy using $g$ would disconnect on deletion of the incident nodes $u,g$, with $b_1,b_2$ on opposite sides. Both alternatives are impossible.

Write $t=\tau(R)$. A transversal of $D$ through $u$ needs at least $t+1$ points on each side, counting $u$ twice. One avoiding $u$ must use some $b_i$ and therefore needs at least $t+1$ points on that side and $t$ on the other. Hence

```math
\tau(D)\ge 2t+1,\qquad p(D)\le 2p(R)-3+2-11=-2.
```

But $m(D)=2m(K)-1\lt M$, a contradiction.

## Every pair in a small tight system is compatible

Continue with the same size condition on $K$, and use induction on its number of edges. If an edge is noncritical, its removal gives total value $-3$, necessarily three tight components. Each contains one point of the removed edge. Each component is smaller and has the same size condition. For two prescribed points choose minima containing them in their respective components, using induction if both are in one component. A spare component can cover the removed edge since all its points are available. This gives a minimum transversal of $K$.

Now let $K$ be edge-critical and let $a,b$ be an incompatible pair. The preceding argument about leaves gives both degrees at least two. Let $D$ now denote the number of edges meeting $`\{a,b\}`$, and put $\epsilon=1$ if they share an edge and 0 otherwise. Deleting both drops $\tau$ by exactly one, since either point is available but they are incompatible. The resulting total value is

```math
-1-6-2D+11=4-2D.
```

There are at least $2D-4$ tight components. By criticality each tight component meets at least two distinct removed edges. There are only $2D-\epsilon$ incidences of remaining points with removed edges, so

```math
2(2D-4)\le 2D-\epsilon.
```

For nonadjacent points we must have $D=4$. The four tight components use all eight incidences, two each. Each can meet both corresponding edges in a minimum transversal, by induction. If the same point realizes both incidences, availability suffices. This would cover $K$ after paying for only $\tau(K)-1$ points.

For adjacent points we must have $D=3$. Two tight components use at least four of five incidences. There is no third component, since it would have value zero by the total count, so all its points would be available and it would need two incidences too. Between them the two tight components touch all three removed edges. Assign two distinct edges to the first and the remaining edge to the second, choosing the assignment so that each assigned edge touches its component. This is possible since each touches at least two. Induction again gives a transversal one point too small.

## Using all the components of a vertex deletion

Fix a point $x$ of degree $d$ in $H$. For each component $C$ of $H-x$ with $p(C)\le 2$, give it one slot. Give it a second slot if it is tight and $2m(C)-1\lt M$. Other components get none. A slot can be assigned to any edge through $x$ meeting its component. By the two preceding sections, each component can meet its assigned edges with a single minimum transversal, provided it has at most one assignment per slot.

**The total number of slots is at most $d-1$.** Suppose there are at least $d$ slots and take a maximum matching from slots to the $d$ edges. Matching all edges is impossible since $\tau(H-x)=\tau(H)-1$. Start from the unmatched slots and follow alternating paths, going from slots to incident edges and from matched edges to their partners. All reached edges are matched, or there would be an augmenting path. Let $\mathcal C$ be the components of reached slots. The two slots of a component, if present, have identical neighborhoods. Thus **every** edge touching a member of $\mathcal C$ among the edges through $x$ is matched to a slot in $\mathcal C$.

Remove these $u$ edges and the members of $\mathcal C$ from $H$, keeping $x$. Write $G$ for what remains, and $t$ for the total incidences of points in $\mathcal C$ with those $u$ edges. Every component of $G$ other than the one containing $x$ uses at least one of the other $2u-t$ incidences. The minimum transversals of the removed components can be chosen to cover the $u$ edges. Combining with a minimum transversal of $G$ gives

```math
p(H)\ge \sum_{C\in\mathcal C}p(C)+2u+p(G)
     \ge -|\mathcal C|+2u-(1+2u-t)\ge-1.
```

The last step uses $t\ge|\mathcal C|$. This contradicts the choice of $H$.

Finally let $r$ be the number of tight components of $H-x$. Since $x$ is available,

```math
-r\le p(H-x)=p(H)+8-2d\le 6-2d.
```

At most one component can fail the size condition, since together they have only $M-d$ edges. Thus $2r-1\le d-1$, and $2d-6\le r\le d/2$ yields $d\le4$. At degree four, $r=2$ and both bounds are equalities. The two tight components use three slots and any additional component would have value zero, requiring another slot. This proves the claim.
