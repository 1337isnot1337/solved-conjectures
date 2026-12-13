# Two unrestricted types suffice alongside matchings

**Theorem.** Let $k\ge 2$ be even. Let the edges of a finite hypergraph of minimum edge size at least two be covered by $k$ types. Within a type no two edges meet in exactly one point. Suppose that for each of at least $k-2$ types there exists a matching of vertex pairs hitting every edge of that type, in the sense that each edge contains a matched pair. Then the hypergraph has a proper weak $k$-coloring. The two remaining types can have arbitrary ranks and need not admit such matchings.

This is a sufficient condition for [Blázsik and Lemons, Conjecture 3.1](https://arxiv.org/pdf/2406.12118v1#page=5). By the [four-part theorem](four-parts.md), the matching hypothesis holds in particular if the nonpair edges of each of the specified types are transversal to a partition into at most four parts, separately for each type. Indeed after deleting nonminimal edges, the pairs of a type are disjoint from all its other edges. We can keep those pairs and use the four-part theorem on the nonpair support.

## The pair components

The cases $k=2,4$ follow from [Blázsik and Lemons, Theorems 1.4 and 1.5](https://arxiv.org/pdf/2406.12118v1#page=2). Assume $k\ge 6$. Replace each of the specified $k-2$ types by its matching. Proper coloring of the resulting hypergraph suffices. So suppose there is a counterexample consisting of $k-2$ matchings and two unrestricted types, and choose one of minimum order in this class. Assign duplicate edges to just one type. This does not change the coloring problem and keeps the first $k-2$ types matchings.

Every vertex can be left as the single uncolored vertex in an otherwise proper coloring, by minimality. As in the [projection proof](projection.md), every type then blocks a different color at that vertex. Consequently every one of the $k-2$ matchings is perfect. Their union $G$ is a simple regular graph of degree $k-2$.

Let $C$ be any connected component of $G$. Its order is even. It has no cut vertex. In fact, after deleting any $v$ in $C$, each perfect matching of $C$ pairs $v$ into an odd component of $C-v$ and covers all the other components internally. Hence there is just one odd component, and all neighbors of $v$ lie in it since the matchings cover the edges of $C$. Every component of $C-v$ must have a neighbor of $v$, proving connectedness.

## Sliding the hole

We use [R. M. Wilson, *Graph puzzles, homotopy, and the alternating group*, Theorem 2, p. 89](https://dmf.unicatt.it/paolini/lincei/2019/wilson.pdf#page=4) ([journal record](https://doi.org/10.1016/0095-8956(74)90098-7)). For a finite simple two-connected graph other than a cycle or the exceptional seven-vertex graph, sliding tokens into a single hole and returning the hole to its initial position realizes at least the alternating group on the tokens.

Here $C$ is two-connected by the preceding paragraph and its degree is at least four. Its even order excludes the exceptional graph. Put the hole anywhere in $C$. Sliding a color into the hole along an edge of $G$ always preserves a proper partial coloring, since every blocker of that color must contain the neighbor being moved. Distinguish the tokens even when they carry equal colors.

If two tokens in $C$ have the same color, bring them onto adjacent positions away from the hole. Such positions exist by the degree bound, and any required parity adjustment can be made by interchanging two other tokens, since $C$ has at least six vertices. This contradicts propriety. Thus $C$ has at most $k+1$ vertices. Its order is even and at least $k-1$ by regularity, so it has exactly $k$ vertices. Its complement on those vertices is a perfect matching.

## Removing the component

Apply the [projection theorem](projection.md) to the vertex set of $C$. Additional two-element edges from the last two types can only reduce the set of missing pairs. Each of the first $k-2$ types already covers all of $C$ internally, so the projection adds no edge to any of these types. The reduced hypergraph still consists of $k-2$ matchings and two unrestricted types. By minimality it has a proper $k$-coloring. The projection theorem extends it, a contradiction.

## Boundary

This argument does not require distinct partitions or distinct matching choices across types. It does require matching support in the specified number of types. The [six-part obstruction](four-parts.md) shows why this support cannot be taken for granted in a general type. Neither the theorem nor the projection proof settles the unrestricted conjecture. These are written arguments checked by their author, without independent review or formal verification.
