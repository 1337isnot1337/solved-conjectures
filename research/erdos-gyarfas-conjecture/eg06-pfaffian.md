# Perfect matching switches and the bipartite double cover

**Partial result, 12 December 2026.** eg06 for [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7658377480). No claim of independent review, formal verification or priority. [Source and overlap notes](eg06-sources.md).

For a finite simple graph $G$, let $B$ have a left and a right copy of each vertex, with $u_L v_R$ an edge exactly when $uv$ is an edge of $G$. This is the bipartite double cover. A connected graph is matching covered if every edge belongs to a perfect matching. For a balanced bipartite graph, being Pfaffian is equivalent to the existence of a signing of the biadjacency matrix for which all nonzero determinant terms have the same sign.

**Theorem.** If $G$ has minimum degree at least three and a component of $B$ is matching covered and Pfaffian, then $G$ has a simple cycle of length four or eight. There is no upper bound on the order or maximum degree in this statement.

**Consequence for Erdős–Gyárfás.** Suppose $G$ is a nonempty counterexample of least order among *all* finite simple graphs of minimum degree at least three. Then $B$ is connected, matching covered and non-Pfaffian. In particular, it contains a subdivision of $K_{3,3}$ with all nine paths odd whose vertex deletion leaves a perfect matching. For every perfect matching of $B$ there is a simple alternating cycle of length divisible by four. The matching and subdivision conclusions also apply componentwise to the double cover of any regular graph of degree at least three without 4- or 8-cycles. In either setting one can also satisfy arbitrary signed two-colour constraints on the open neighborhoods, as detailed below.

The proof uses a refinement of the argument of [Gorsky, Johanni and Wiederrecht, §3](https://arxiv.org/abs/2408.08128v3) to keep a contracted vertex off the cycle. The projection of the exceptional Heawood fragment needs a separate argument.

## A 4-cycle avoiding a prescribed vertex

A brace is a matching covered bipartite graph with no nontrivial tight cut. A tight cut is crossed exactly once by each perfect matching. A cut is nontrivial if both shores have at least two vertices. Use simple graphs after contraction, suppressing parallel copies.

Let $D$ be a Pfaffian brace of order at least six other than the Heawood graph. Then

1. for each vertex $x$ there is a 4-cycle avoiding $x$,
2. for every 4-cycle $Q$ and vertex $x$ on $Q$ there is a 4-cycle avoiding $x$ and all four edges of $Q$.

These two statements strengthen the avoidance needed in [Gorsky–Johanni–Wiederrecht, Theorem 1.7 and Lemmas 3.1–3.4](https://arxiv.org/pdf/2408.08128v3). We give the details since edge avoidance by itself would not suffice.

A brace of this order is 3-connected by 2-extendability and Plummer’s theorem (see Theorem 1.5 and the preceding paragraph in the same paper). In the plane case write $n,m,f$ for the vertex, edge and face counts, and $q$ for the number of quadrilateral faces. Faces have simple boundary. From $2m\ge 6f-2q$ and Euler's formula,

```math
q\ge 6+2m-3n=6+\sum_{v\in V(D)}(d(v)-3)\ge d(x)+3.
```

At most $d(x)$ faces contain $x$, proving the first assertion. For the second, if $Q$ bounds a face, a face avoiding $x$ but using an edge of $Q$ can use only one or both of the two edges away from $x$. Each is incident to at most one other face, leaving at least one quadrilateral available. If $Q$ separates, either closed side is a planar brace by McCuaig's separating-square lemma (cited as Lemma 3.2 there). Each side has vertices off $Q$ and hence at least six vertices. Apply the facial case in one side.

For nonplanar $D$, use the [Robertson–Seymour–Thomas and McCuaig structure theorem](https://arxiv.org/pdf/math/9911268), Theorem 6.8. The last trisum joins three smaller Pfaffian braces along a common 4-cycle $S$ and may delete edges of $S$. Each piece has vertices off $S$ and contains $S$, so none is the Heawood graph or the 4-cycle. Induct on order. For the first assertion, if $x$ is on $S$, use assertion 2 with $S,x$ in any piece. Otherwise choose a piece missing $x$ and use assertion 2 with $S$ and any vertex of $S$.

For the second assertion, $Q$ uses vertices off $S$ in at most two pieces. Indeed a simple cycle visiting three such pieces needs at least three off-separator vertices and three separator vertices. Choose an unused piece. Within it apply assertion 2 to $S$ with $x$ if $x$ is on $S$, and with any vertex of $S$ otherwise. The resulting square survives deletion of the seam edges, avoids $x$ and shares no edge with $Q$. This proves both assertions.

## Projecting a Heawood fragment

Suppose $B$ contains the Heawood graph minus a vertex. Then $G$ contains a 4-cycle or an 8-cycle. Only injectivity within each side of this fragment is required of the projection.

The Heawood graph is the incidence graph of the Fano plane. By point-line duality take the deleted vertex to be a point. The four lines missing that point give four branch vertices. Their six pairwise intersections are distinct, and the three remaining lines each join a pair of opposite intersections. Equivalently the fragment consists of a once-subdivided $K_4$ with an additional vertex on a two-edge path joining the midpoints of each pair of opposite edges. This description also follows by labeling points and lines by the nonzero binary triples with incidence given by zero dot product.

Use labels $1,2,3,4$ for the projected branch vertices and $m_{ij}$ for the projected midpoint of $ij$. The six midpoints are distinct. The four branch vertices and the three additional vertices are also pairwise distinct, all in the other class. A midpoint cannot equal either of its endpoints. Assume $G$ has no 4-cycle, so any two vertices have at most one common neighbor.

Consider the graph induced by the four branch vertices in $G$. A branch vertex $x$ adjacent to two other branch vertices $i,j$ must equal $m_{ij}$, by uniqueness of the common neighbor. Consequently its degree there is at most two. Conversely every midpoint identified with a branch vertex arises this way.

If this graph is not a triangle plus an isolated vertex, all pairs $ij$ whose midpoint is identified with a branch vertex lie in a matching on the four labels. To see this, a path on four labels gives two disjoint pairs, a 4-cycle is excluded, and the remaining cases have at most one degree-two vertex. Extend that matching to a perfect matching of $K_4$. Its complement is a 4-cycle whose four midpoints all avoid the branch vertices. Subdividing it gives a simple 8-cycle in $G$.

In the remaining case label the triangle $1,2,3$. Now $m_{23}=1$, $m_{13}=2$ and $m_{12}=3$. Let $z_i$ be the additional vertex joining $m_{i4}$ to its opposite midpoint $i$. Then

```math
4,\ m_{14},\ z_1,\ 1,\ 3,\ 2,\ z_2,\ m_{24},\ 4
```

is a simple 8-cycle. In particular $m_{14}$ and $m_{24}$ avoid all branch vertices by the triangle description and cannot equal $z_1$ or $z_2$. Indeed, if $z_i=m_{j4}$ with $i\ne j$, then $4$ and $i$ have two different common neighbors $m_{i4}$ and $m_{j4}$. Equality for $i=j$ would give a loop. This handles all identifications.

## Proof of the theorem

Take the component in the hypothesis. If it has no nontrivial tight cut it is itself a brace. Otherwise choose an inclusion-minimal shore $X$ among all shores of nontrivial tight cuts, and contract its complement to $x$. The resulting graph is a bipartite matching covered graph. Indeed the single crossing in each perfect matching implies that the two colour classes of $X$ differ in size by one and that every cut edge is incident with the larger class in $X$, since every edge is allowed. Each perfect matching projects to a perfect matching. A nontrivial tight cut of the contraction, taking its shore missing $x$, would therefore give a nontrivial tight cut with a strictly smaller shore in the original component. Thus the contraction is a brace. By the tight cut theorem of Vazirani and Yannakakis ([Theorem 1.3 here](https://arxiv.org/abs/2408.08128v3)) it is Pfaffian.

This brace has at least six vertices. Without a contraction the degree bound suffices. With a contraction, a nontrivial tight shore is odd and has at least three vertices. A four-vertex brace would be a square, and its vertex opposite $x$ would have degree two already in the original component. For a brace other than Heawood, the first lemma gives a 4-cycle missing $x$ (avoid any vertex if there was no contraction). In the double cover, its two left and two right labels are all distinct, since every left label on this square is adjacent to both right labels and $G$ is loopless. Hence the square projects to a simple square. In the Heawood case remove $x$ or any vertex if no contraction was needed. The preceding projection argument applies to the uncontracted subgraph. This proves the theorem.

## Deducing the matching obstruction

A minimum-order counterexample is connected. The [strict independent-set expansion in Prixkuri, §6.8](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.en.md) gives $|N(I)|>|I|$ for every nonempty independent set $I$. Here $N$ is the union of open neighborhoods. For clarity, that argument chooses three neighbors of every vertex in a hypothetical violating $I$. On the selected incidences use Boolean edge variables over the two-element field. Multiply the even-parity indicators at vertices of $I$ by factors excluding selected degrees one and two at all but one vertex in $N(I)$. The latter factors can be taken to be $1+\sum x_e+\sum_{e\lt f} x_e x_f$ since it suffices that they vanish at one and two. Total degree is at most $|I|+2(|N(I)|-1)<3|I|$, so summing over the cube gives zero, and the all-zero solution has a nonzero companion. Project each selected pair at a vertex in $I$ to an edge on $N(I)$. This gives a nonempty simple graph (no 4-cycle) with every nonisolated vertex except possibly one of degree at least three. Cycles lift simply at twice the length using distinct labels in $I$. Discard isolates and remove the exceptional vertex if it has degree one. There is still a nonempty graph with at most one degree-two vertex and all other degrees at least three. If needed identify the exceptional degree-two vertices in two copies. The order is at most $2|N(I)|-1<|V(G)|$ in the doubled case, contradicting minimality.

In fact every proper nonempty $T$ has $|N(T)|>|T|$. Otherwise $I=T\setminus N(T)$, if nonempty, is independent with neighborhood contained in $N(T)\setminus T$ of size at most $|I|$. If empty, $N(T)=T$ contradicts connectivity. This strict Hall inequality makes $B$ connected and matching covered. Hall gives a perfect matching even after prescribing any one edge, by deleting its two endpoints. Separate components would be balanced, contradicting strictness. For regular graphs of positive degree, a decomposition into perfect matchings already makes each component of $B$ matching covered.

By the theorem the component under consideration must be non-Pfaffian. The odd subdivision assertion now follows from [Little's theorem, stated as Theorem 1.2 here](https://arxiv.org/abs/2408.08128v3). Given any perfect matching $M$, take a perfect matching of the opposite permutation sign, which exists by considering the all-positive matrix. The symmetric difference splits into simple alternating cycles. A component of length $2r$ contributes sign $(-1)^{r-1}$, so some component has length divisible by four. For an arbitrary signing the same argument gives a component on which the signed term changes sign when switched.

## A signed neighborhood consequence

In either setting of the consequence, assign signs $s_{uv}$ independently for every ordered adjacent pair of $G$. Then there is a single labeling $c$ of the vertices by signs for which

```math
\{s_{uv}c(v):v\in N(u)\}=\{-1,1\}\qquad\text{for every }u.
```

For all signs positive this gives two disjoint total dominating sets. The argument is the signed variant of the diagonal-incidence argument of Seymour and the cubic correspondence of [Choi, Kwon and Park, Theorem 1.4 and §3](https://arxiv.org/abs/2609.33902v1). See also [Robertson, Seymour and Thomas, §7](https://arxiv.org/pdf/math/9911268) on even digraphs.

Work in one component of $B$. Number the columns and rows to make a chosen perfect matching diagonal, then multiply rows by signs to make the diagonal positive. Write $a_{ij}$ for the resulting entries. Form a digraph with an arc from $i$ to $j$ for each nonzero off-diagonal entry. Every arc is on a directed cycle, by taking a perfect matching containing the edge and decomposing its permutation. The digraph is weakly connected, hence strongly connected.

By non-Pfaffianness there is a negative term in this signed determinant expansion. Some permutation cycle of length $r$ contributes a negative factor, so along its arcs

```math
(-1)^{r-1}\prod a_{ij}=-1,\qquad \prod(-a_{ij})=1.
```

Thus one may consistently assign column signs satisfying $c_i=-a_{ij}c_j$ along the cycle. Extend this assignment in order of increasing directed distance to the cycle, choosing for each new $i$ an arc to a vertex $j$ one step closer and using the same equation. In each row, its diagonal and chosen outgoing arc now give opposite signs. Row normalization did not affect this property. Each right copy belongs to exactly one component, so the component labelings give the required global labeling on the original graph.

Conversely, whenever all signed rows see both signs, choosing an opposing arc in every row gives a directed cycle on which the switch changes term sign. This equivalence concerns signs and gives no size bound on the switching cycle.

## Why conformal cycles alone can fail

A cycle is conformal here if it is alternating for some perfect matching. [Gebendorfer, §8, Conjectures 9 and 14](https://doi.org/10.5281/zenodo.18644575) uses absence of *conformal* power-of-two cycles as the definition of dyadic-free in Conjecture 9. Under that definition the proposed subexponential bound of Conjecture 14 for bridgeless cubic graphs fails. The following example is an application of the known Heawood family. It says nothing against a statement requiring absence of *all* power-of-two cycles, or a restriction to nonbipartite bricks.

Starting with the Heawood graph, repeatedly take a vertex-sum with a fresh Heawood graph, deleting one vertex on either side of the join and matching their three former neighbors across the join. These are cubic bipartite graphs, hence bridgeless by decomposition into three perfect matchings. See [McCuaig’s classification quoted by Choi, Kwon and Park, Theorem 1.1](https://arxiv.org/abs/2609.33902v1). With $k$ copies the order is $12k+2$. Every perfect matching crosses each new join precisely once, since the tips on each shore have the same color there and its classes differ in size by one.

The Heawood biadjacency matrix $A$ has $AA^{\mathsf T}=2I+J$, with $J$ the all-ones matrix, so its absolute determinant is $24$. There are $24$ perfect matchings, eight through each edge (also checked by enumeration below). For a direct count, choose one point and one incident line for its matched edge. Of the remaining six points, the two on that line each have two choices with no collision, leaving four points and four lines. Each of the four remaining lines contains two of the four points. As edges on those four points the six lines other than the chosen line form a complete graph, paired into three opposite pairs by their intersection with the chosen line. The two choices already made remove two edges of different pairs, hence two adjacent edges. The remaining connected graph is unicyclic with a triangle. There are exactly two assignments of its edges to distinct endpoints, one for each cyclic orientation. Thus each specified edge has eight extensions. The total equals the absolute determinant, so all permutation signs agree.

Inductively each old matching extends in exactly eight ways at the next join. The common sign property persists. Indeed the ratio of signs of two matchings using the same joining edge factors as the product of their sign ratios on the two capped shores, by their disjoint alternating cycles. If they use different joining edges, one alternating cycle crosses the join. On capping, this splits into cycles of lengths $2a,2b$ on the two shores. Its physical length is $2a+2b-2$, giving the same sign factor $(-1)^{a+b-2}$ as the product of the two capped factors. All other cycles are internal. Thus the number of perfect matchings is $3\cdot8^k$ and every conformal cycle has length two modulo four. The newest Heawood fragment still contains an ordinary 8-cycle.

The [finite check](eg06-check.py) independently enumerates all loopless identifications across the two classes of the Heawood fragment, as well as the perfect matchings of the Heawood graph. Among 3,905 identifications, 59 have no 4-cycle and each retains at least three of the original nine 8-cycles.

## Remaining obstruction

**Gap.** A multiple of four can have an odd factor, and a cycle in the double cover can project to a nonsimple closed walk. Even a conformal subdivision can have unrelated odd path lengths. No implication from these remaining configurations to an unrestricted power-of-two simple cycle is asserted.
