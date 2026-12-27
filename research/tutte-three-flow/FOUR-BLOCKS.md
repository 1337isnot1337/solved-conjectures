# How far a signed count can fall below the top degree

Companion to the signed-count tests in the investigation of Tutte's 3-flow conjecture at <https://github.com/1337isnot1337/solved-conjectures/issues/375>. This result shows a limitation even within the 4-edge-connected graphs in question.

Fix reference directions on a finite loopless multigraph. The sign $y_e$ of an edge is one if its orientation follows the reference and minus one otherwise. For each edge subset $S$ put

```math
W_G(S)=\sum_{\partial y=0}\ \prod_{e\in S}y_e\quad\text{in }\mathbb F_3,
```

where the sum is over sign vectors with divergence zero modulo three at every vertex. These orientations exist exactly when there is a nowhere-zero 3-flow. If there is an orientation then at least one of these sums is nonzero. Indeed the products of subsets of the signs are an orthogonal basis of functions on the sign cube over this field. The square of each basis function sums to the size of the cube, a unit. Apply this to the indicator of the permitted orientations.

Write $D(G)$ for the largest $|S|$ yielding a nonzero sum when such a sum exists. The number is even by global reversal. It is at most $2|V(G)|-2$ by applying the coefficient formula to $S$ after fixing the directions outside $S$. Equality is equivalent to success of the usual top-degree graph permanent test. When that test fails, a value $2|V(G)|-4$ corresponds to success of the quadratic test.

## A formula for replacement by four-cliques

Let $Q$ be a loopless multigraph with a nonempty set $C$ of $k$ degree-four vertices. Assume $Q[C]$ is connected and every edge has at least one end in $C$. Make $G$ by replacing each vertex in $C$ by a separate complete graph on four vertices. Attach its four old edges at four different vertices, one at each. Call the old edges links. Put $m=|E(G)|$.

**Theorem.** The graph $G$ admits a nowhere-zero 3-flow exactly when $Q$ does. If such flows exist, $D(G)$ is the largest even integer at most $m-k$.

At a degree-four vertex the orientation must have indegree and outdegree two. Therefore in any permitted orientation of $G$ there are two links in each direction at each replacement, by summing the integer divergences. Conversely, given these link directions, the required internal outdegrees in a replacement are one at two vertices and two at two vertices. They are realized by directing a four-cycle cyclically and choosing its two diagonals from vertices that need outdegree two to those that need one, arranging the four-cycle to permit this. This proves the equivalence.

In a sum $W_G(S)$ fix the directions on all links. Internal sums now factor, one for each replacement. If all six internal edges of a replacement belong to $S$, that local sum vanishes. Indeed the signed enumerator by internal outdegree is the Vandermonde product

```math
\prod_{i<j}(x_i-x_j)
```

up to an overall sign, since we select the variable of the tail of each edge. Two specified outdegrees are equal, so the corresponding coefficient is zero. Thus at least one edge has to be omitted at every replacement, giving the upper bound.

For the reverse bound, omit just the internal edge $ab$ in a replacement with other vertices $c,d$. The local enumerator now replaces $x_a-x_b$ by $x_a+x_b$, up to sign. The coefficient is zero if the outdegrees at $c,d$ agree, by alternation in those variables. If they differ, the two outdegrees are one and two, leaving exponents zero and three at $a,b$ in the original Vandermonde determinant. Consequently the coefficient before extraction at $a,b$ is, up to sign,

```math
(x_a+x_b)\frac{x_a^3-x_b^3}{x_a-x_b}
=x_a^3+2x_a^2x_b+2x_ax_b^2+x_b^3 .
```

In this case the outdegrees at $a,b$ differ as well. The wanted coefficient is $2$ up to sign. It is unchanged on exchanging the two outdegrees at $a,b$ and changes sign on exchanging those at $c,d$. In other words the local sum requires opposite link directions in each of the pairs $ab$ and $cd$. Subject to this, it is a fixed nonzero constant times the sign of the link at $c$.

Take a permitted orientation of $Q$. At each vertex of $C$ pair the incoming links with the outgoing links in either order. Follow these pairings through all vertices of $C$, breaking the walks at vertices outside $C$. This partitions the links into trails between outside vertices and closed trails using only vertices of $C$. The ends of an open trail in this description may be the same outside vertex. Each trail now has one independent sign variable for its direction. Exactly those assignments giving divergence zero modulo three at the outside vertices are permitted. At least one assignment works, and reversing all signs preserves the requirements.

At a replacement choose one of its two paired passages and omit the edge between the two vertices of the other passage. By the local calculation, after summing all internal orientations we have precisely the just-described sign system on trails. The chosen passage contributes its trail variable to the product being summed, up to a nonzero factor. Include every link in $S$, except for one arbitrary link if $m-k$ is odd, to make $|S|$ even. Each included link contributes its own trail variable as well.

The graph whose vertices are the trails and whose edges join the two passages at each replacement is connected, allowing loops. Indeed neighbouring vertices of $Q[C]$ have an incident trail in common, and every trail meets $C$. Changing the chosen passage toggles the exponent parities of the two incident trail variables. These changes generate every even parity vector, by adding along paths. The starting product has even total degree modulo two, since every internal factor involves five signs. Thus we can realize **every** product of an even number of distinct trail variables.

The nonempty sign system on trails has some nonzero signed sum by the same basis argument as before. It must use an even number of variables by global reversal. Realize this product by the passage choices. All local factors are units, so the resulting $W_G(S)$ is nonzero. This proves the theorem.

## A simple 4-edge-connected family with arbitrarily many odd vertices

Let $u$ be any positive even integer. Around a cycle of $u$ vertices replace alternate edges by two and three parallel copies respectively. At $u=2$ take two vertices and five parallel edges. This gives a 5-regular 4-edge-connected graph. To see the orientation condition, direct all edges from the even to the odd class except a perfect matching chosen from the triple groups. Every divergence is then three or minus three.

Subdivide every edge once and join the $k=5u/2$ subdivision vertices by a simple cycle in any order. These vertices form $C$ in a graph $Q$ as above. The orientation extends by directing the new cycle cyclically. Any cut splitting the old vertices costs at least four from the subdivided paths alone. A cut whose one side consists of subdivision vertices costs at least four as well, by counting the two incidences at each of these vertices to old vertices and, for a singleton, the cycle edges.

The resulting replacement graph $G$ is simple. It is still 4-edge-connected. Splitting two replacement cliques costs at least six internal edges. Splitting one costs at least four unless one vertex of the clique is separated from the other three. Rounding this clique to its majority side removes three internal cut edges and can add at most one cut link. If that leaves a trivial cut the original cut isolated one vertex of degree four.

Here $G$ has $u+4k$ vertices, exactly $u$ of odd degree, and $9k$ edges. Hence

```math
D(G)=8k,\qquad 2|V(G)|-2-D(G)=2u-2 .
```

At $u=2$ the quadratic test succeeds while the top test fails. As $u$ grows, no bounded number of degrees below the top suffices for all the graphs. This family does not rule out a theorem specific to 5-edge-connected graphs.
