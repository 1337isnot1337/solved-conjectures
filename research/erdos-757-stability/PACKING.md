# A local improvement to the transversal bound

**Unreviewed proof draft, 11 December 2026.** See the [source audit](SOURCES.md) for attribution. In particular, the base inequality and the idea of replacing small boundaries come from Ouahchi.

## Configuration

Work with finite linear 3-uniform hypergraphs. Linearity means two edges share at most one point. Forbid the configuration $F_7$ with triples 012, 034, 056, 135, 246. Require that every set of $s\ge 2$ vertices spans at most $s-2$ triples. Drop isolated vertices throughout, and write $n,m,c,\tau$ for the vertex, edge, component and minimum transversal counts. A transversal meets every edge. Adjacency means membership in a common edge.

A mark consists of a degree-three point $v$ and two ordered nonadjacent degree-three neighbors $x,y$ on distinct edges through $v$. Require the following.

1. Every neighbor of $x$ or $y$ has degree three. Their only common neighbor is $v$.
2. On the third edge through $v$, the other two points $z,z'$ have degree three and are adjacent to neither $x$ nor $y$.
3. No neighbor $p$ of $y$ is adjacent to both other points of a different edge through $y$. More explicitly, for any two edges through $y$, neither point apart from $y$ on the first is adjacent to both points apart from $y$ on the second.

Use as support the closed ball of radius **five** about $v$ in the adjacency graph. Require the supports of distinct marks to be disjoint. For instance, a degree-three ball through distance two with no Berge triangles or quadrilaterals meeting the ball supplies a mark. A Berge cycle uses distinct points in cyclic order and distinct edges for the successive pairs.

**Claim.** For $b$ such marks,

```math
60\tau+b \le 13n+15m+6c.
```

Indeed, with no marks this follows from Ouahchi's $15\tau\le 3n+4m+2c$ on multiplying by four and using $n-m\ge 2c$. In an arithmetic progression hypergraph of a (4,5)-set the hypotheses follow from Gyárfás–Lehel and Ma–Tang. Each progression has a unique middle and the extremes of any subset cannot be middles there, giving sparsity. The Sidon number including the isolates is exactly the original number of points minus $\tau$.

## Local accounting

Induct on the number of marks. If there is a counterexample we may take it connected by additivity. Forget one mark, retaining its notation. In the rest of the proof use the slack

```math
s(J)=13n(J)+15m(J)+6c(J)-60\tau(J)-b(J),
```

where only retained marks in $J$ count. By induction the initial slack is exactly zero. All smaller systems of marks obtained below have nonnegative slack, including the empty graph. For deletions we work in components, so a retained support stays together unless the whole component is discarded. The principal deletions are at distance at most three from $v$, and edges removed for the single-edge tests have such a point. The tests adding edges use old points at distance at most two. All affected edges at distance at most three have their vertices inside the forgotten ball. In a replacement all marks of the discarded piece are discarded as well. One can equivalently keep the original balls as protected sets since deletions cannot enlarge a ball and added edges have no old endpoint in a retained ball.

Call a component light if its slack is below 20. Each local point of positive degree in a light component belongs to some minimum transversal. Otherwise deleting that point, of degree $d$, leaves $\tau$ unchanged. With $k$ remaining components and $i$ new isolates, $k+i\le 2d$ by counting neighbors. The loss in slack is at least

```math
13+15d+13i-6(k-1) \ge 19+3d \ge 22.
```

We use this observation only at points in the local edits or the boundary of a deletion. In particular, to test a neighbor of a deleted point at distance three, one may delete a point at distance four. Its incident edges have that point inside the forgotten ball, and all its endpoints are inside the radius-five support. The retained configurations persist and their new balls remain disjoint.

Suppose a local vertex set is deleted in a connected graph $J$. If a light remaining component meets only one removed edge $e$, its minimum transversal can be chosen to hit $e$. In $J-e$ this piece is still a component. Thus $\tau(J-e)=\tau(J)$, since its choice can be made independently. Removing one edge produces at most three components, so

```math
s(J-e)\le s(J)-15+2\cdot6=s(J)-3.
```

Consequently, when $s(J)\le 2$, every light piece must meet **at least two** removed edges.

## Three edges through one point

Let $u$ have degree three in connected $J$ of slack at most 2. Deleting it lowers $\tau$ by one. Let $k$ count remaining components, $i$ new isolates and $h$ non-light components. The sum of remaining slacks is

```math
s(J)+2+6(k-1)-13i.
```

Since $2k-h+i\le6$ and the sum is at least $20h$, we get $17h+16i\le16$. Equality with $i=1,h=0$ would require $2k=5$. Thus no point becomes isolated and all components are light.

There cannot be three components. Each would have exactly two neighbors of $u$, on distinct incident edges. The incidence graph between the components and the three edges is 2-regular and bipartite, hence has a perfect matching. Choosing a minimum transversal through each matched neighbor covers all of $J$ without paying for $u$, a contradiction.

We will also need the following leaf test. If a connected piece has slack at most 4, it cannot contain a leaf on an edge whose two other points have degree three. Delete one of these two points. If all light components meet at least two removed edges, the same calculation gives $17h+16i\le18$ with $i\ge1$. Thus $h=0$, $i=1$ and $k\le2$, giving total slack at most $4+2+6-13<0$. Otherwise the preceding single-edge test removes an edge at a cost of at least three units of slack. It cannot be the leaf edge, since an isolate there costs 13 more units. By linearity the other degree-three point is untouched. Its component now has slack at most one and still contains the leaf, contrary to the preceding paragraph. For slack at most two even **one** degree-three neighbor of a leaf is impossible.

## Compatibility

Two vertices are compatible if a minimum transversal contains both. We need two tests in a connected piece $L$.

- If $s(L)\le2$, any two vertices of degree two are compatible.
- Suppose $p$ is incompatible with each of $q,r$, where $q,r$ are nonadjacent and the three points are distinct. Then $s(L)\ge4$. If $s(L)\le6$, any incompatible pair of degree-two points among these three must be adjacent, and $s(L)\ge5$ if there is such a pair.

For the lower bound 4, add edges $`\{q,r,w\}`$ and $`\{w,p,w'\}`$ with fresh points. The new graph is linear and sparse, since each successive edge introduces a fresh vertex. It avoids $F_7$ by successively peeling the new edges at leaves, as $F_7$ has minimum degree two. A transversal of the old minimum size would use only old points and contain $p$ and one of $q,r$. Thus the transversal number goes up by one (adding $w$ suffices), at a cost of $26+30=56$ in weight. Induction yields the stated bound.

For either test delete an incompatible pair of degree-two points. Its deletion lowers $\tau$ by exactly one, since either point occurs in a minimum transversal but they do not occur together. Again every light component must touch at least two deleted edges. For the first test this was proved above. For the second test a violation would give an edge $e$ with $\tau(L-e)=\tau(L)$ and $s(L-e)\le 3$. In fact $L-e$ has exactly three components and no new isolate, since even two components would cost nine units. All are light. If $p$ and either forbidden partner lie in different components, choose them in minimum transversals and use the third component to hit $e$. Otherwise all three lie in one component, where both incompatibilities persist because a second component can cover $e$. This contradicts the lower bound 4.

For an adjacent pair, three edges disappear, leaving five boundary points. For a nonadjacent pair the corresponding numbers are four and eight. With $j$ removed edges and $a$ boundary points we have

```math
20h\le s(L)+34-15j+6(k-1)-13i,\qquad
2k-h+i\le a.
```

For $s(L)\le6$ these give $h=i=0$ (the right side after moving $3h$ and $3i$ is bounded by $s(L)+28-15j+3a$). Thus $k\le2$ or $k\le4$ respectively, requiring slack at least 5 or 8. This proves the tests.

## When deleting a cubic point disconnects the graph

Return to $J,u$ with slack at most two. If deletion disconnects, it leaves exactly two light components whose slacks sum to $s(J)+8$. Call their neighbors of $u$ terminals. Each piece meets at least two of the three removed edges. We first record a replacement rule.

A piece with two terminals, or three terminals on three different edges, can be replaced by a single triple on the terminals, using one new point in the two-terminal case. The triple costs exactly $3\cdot13+15+6=60$ as a standalone component. In the reassembled graph the component count is unchanged. The new minimum transversal meets the triple. If it takes a terminal, extend that terminal to a minimum transversal of the old piece, keeping all other selected terminals too. If it takes only the new point there, exchange it for a minimum transversal of the piece. Thus if the old piece was $L$, the old transversal number is at most the new one plus $\tau(L)-1$. The new slack is at most $s(J)-s(L)$, so whenever the replacement is admissible, $s(L)\le s(J)$.

Linearity follows from the distinct incident edges. In the two-terminal case sparsity and exclusion of $F_7$ follow by removing the new leaf. In the three-terminal case the only new issue for sparsity is a subset containing all three terminals. With $d$ points in the opposite piece it spans at most the new edge, at most $\min(d,3)$ edges through $u$ if present, and at most $\max(0,d-2)$ opposite edges. This is at most the subset size minus two, also if $u$ is absent. A new $F_7$ must use the triple and all three edges through $u$, because the terminals now have degree two. The opposite three terminals must therefore form an edge. In particular, if both pieces have three terminals on distinct edges, at least one replacement is admissible, since triples on both sides would already give $F_7$.

We apply this analysis in the following two situations.

1. $J$ has slack zero and all six neighbors of $u$ have degree three.
2. $J$ has slack two. Just one neighbor $v$ has degree two and the other five have degree three. The edge through $v$ avoiding $u$ has two other points which stay cubic after deleting $u$. Condition 3 of the configuration holds with $u$ in place of $y$.

After deleting $u$, all terminals except possibly $v$ have degree two in their pieces. We claim neither situation permits a split.

**Two terminals against four.** The two-terminal piece has slack at most two by replacement. It cannot contain $v$ in situation 2, since this would leave a leaf next to a cubic point. Thus both terminals have degree two and are compatible. Choose them together and hit the remaining edge from the opposite piece. This contradicts the loss of one transversal point on deleting $u$.

**Three against three with all three edges crossing.** On a replaceable side at least two terminals have degree two and the slack is at most two. Use these two together and hit the third edge on the opposite side.

**Three against three with just one edge crossing.** On each side let $p$ be the terminal on the crossing edge and $q,r$ the two terminals of the side's private edge through $u$. The last two are nonadjacent in the piece. A minimum transversal through $p$ and either partner, together with one hitting the opposite private edge, would cover all three edges for free. Thus the two incompatibilities hold on each side. Both slacks are at least four, hence at most $s(J)+4$. In situation 1 both must equal four, impossible by the degree-two test. In situation 2 use the side avoiding $v$. All three terminals there have degree two and the slack is at most six. Hence $p$ must be adjacent to both $q,r$, contrary to condition 3.

## Finish

Delete $x$ first. Situation 1 gives one component of slack two, with no new isolate. Since the only common neighbor is $v$, the point $y$ now satisfies situation 2. Delete $y$. The remaining connected piece has slack four and contains $v$ as a leaf with both $z,z'$ still cubic. This violates the leaf test and proves the claim.
