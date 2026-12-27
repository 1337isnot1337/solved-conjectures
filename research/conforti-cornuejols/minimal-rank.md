# Equality in the rank bound for ideal minimally nonpacking clutters

OpenAI Codex and Cinna Davis · 27 December 2026

For an ideal minimally nonpacking clutter, [Theorem 19(b) of Abdi and Schwarcz](https://arxiv.org/pdf/2606.16543v2#page=28) gives an upper bound for the covering number as a fraction of the real incidence rank. We obtain a factor of one half and characterize equality. Here rank always means linear rank, never the maximum member size.

Let $H$ be a clutter of nonempty subsets of a finite set. Its covering number $t$ is the minimum size of a set meeting every member. It packs if it has $t$ disjoint members. It is minimally nonpacking if it does not pack and every proper minor packs. Trivial minors are taken to pack, with common value zero for the empty family and infinity for a family containing the empty set. Ideality means that the polyhedron of nonnegative vectors summing to at least one on each member has integral vertices.

**Theorem.** If $H$ is ideal and minimally nonpacking and $r$ is its real incidence rank, then

```math
 r\ge 2t.
```

Equality holds only for the four vertex stars of the complete graph on four vertices, viewed as subsets of its six edges. This clutter, usually called $Q_6$, attains equality.

## Counting contacts

Every element belongs to a minimum cover. Otherwise deletion of that element would leave the covering number unchanged, and the proper minor would pack $t$ members. Here $t\ge2$, since any nonempty clutter with covering number one packs.

By ideality and linear programming duality there is a fractional packing of value $t$, meaning nonnegative coefficients of sum $t$ on the members with load at most one on each element. The load on any minimum cover is both at least and at most $t$. Thus every positively weighted member meets each minimum cover once, and the load on every element is one.

No coefficient is one. Such a member would be disjoint from every other positive member. Deleting its elements would leave a fractional packing of value $t-1$, hence a covering number of at least $t-1$. A packing in that minor together with the member would contradict nonpacking.

Choose an optimal fractional packing with smallest support $S$. The incidence vectors in $S$ are independent. A dependence has coefficient sum zero by evaluation on a minimum cover. Perturbing along it until a coefficient vanishes preserves all loads and the value. Now fix a minimum cover $M$. Each of its $t$ elements occurs in at least two rows of $S$, and each such row contains exactly one element of $M$. This proves

```math
 2t\le |S|\le r.
```

Each supported member has size at least three. If it had size at most two, deletion of its elements would leave covering number at least $t-1$. Indeed a smaller cover would extend to a cover of size at most $t$ meeting that member twice, or to a cover smaller than $t$. Packing the deletion and restoring the member would again give a contradiction. In particular the ground set has at least $3t$ elements, by summing loads.

## The equality case

Suppose $r=2t$. The counting argument for each minimum cover shows that every element occurs in exactly two rows of $S$. Make a multigraph $G$ with one vertex for each such row and an edge for each element, joining the two rows containing it. Every minimum cover is a perfect matching of $G$. Every edge lies in one of these matchings. The supported rows are the vertex stars. Each component is nonbipartite since signing the stars alternately in a bipartite component would give a dependence.

Call a member exact if it meets each minimum cover once. Any member has the same number of contacts on all minimum covers, since its row is in the real span of $S$. The exact members are precisely the supported rows. To prove this, suppose an additional exact row $A$ exists. Express it in the basis $S$. The coefficient sum is one. Introduce $A$ into the packing with a positive coefficient, subtracting its expression from the old packing in the same proportion, until the first old coefficient vanishes. This is an optimal fractional packing with at most $2t$ positive rows. The counting argument applies to every optimum, so exactly one old row disappeared. Every element again occurs exactly twice, forcing $A$ to equal the disappeared row.

Fix any edge $e$ of $G$. There is a minimum cover avoiding $e$, since an edge adjacent to $e$ belongs to a minimum cover. Contracting $e$ therefore preserves $t$ and gives a packing of $t$ members. Lifting them back gives $t$ rows disjoint outside $e$. Each meets that avoiding cover exactly once. As contact counts are constant across minimum covers, all these rows are exact and hence are stars.

The resulting $t$ vertices form an independent set in $G-e$. There is no independent set of $t$ vertices in $G$, since their stars would pack. In particular there are no parallel edges, as deleting just one would otherwise leave the same independent sets. The independence number is $t-1$, and every edge deletion increases it to $t$.

The graph is connected. Each component has a perfect matching and has independence number at most half its order. Equality for one component would force each of its edges to cross from a maximum independent set to the complement, since each edge belongs to a perfect matching. This would make that component bipartite. Each component therefore contributes at least one to the difference between half the order and the independence number. That difference is one for the entire graph.

We now have a connected stability-critical graph of defect $2t-2(t-1)=2$. By [Andrásfai’s theorem, as stated in Section 6 here](https://samuel.fiorini.web.ulb.be/papers/fences.pdf#page=12), it is obtained from $K_4$ by replacing edges with paths of odd length. Every star has size at least three, so there are no internal subdivision vertices. Thus $G=K_4$.

Its three perfect matchings are disjoint and all are minimum covers of $H$, since every edge must occur. Any extra member would have to meet all three at least twice, so it would contain all six elements. This is impossible in a clutter containing a star.

## Attainment

The stars of $K_4$ intersect pairwise and have covering number two. Their covering polyhedron is the fractional edge-cover polyhedron of $K_4$. Here is a direct check of integrality. At a vertex of this polyhedron, the positive columns restricted to the tight vertex constraints are independent, since otherwise we could perturb the positive entries in both directions. In each positive component there are at most as many edges as vertices and no isolated vertex. A component containing a cycle must have all vertices tight. It cannot have a leaf, since its sole edge would have weight one and the adjoining tight vertex could have no other positive edge. Thus it is a cycle. An even cycle has dependent alternating columns, and a triangle leaves an isolated vertex. This leaves only trees. In a tree, the unsigned incidence matrix has all square determinants zero or of absolute value one. Expand along a column with at most one entry, or, if every column has two, sign the rows by the bipartition to get a dependence. Solving the independent tight equations now gives integral entries.

Ideality passes to minors by setting a contracted coordinate to zero or projecting away a deleted one. Any nonpacking proper minor would yield an ideal minimally nonpacking clutter on at most five elements, impossible by the $3t$ bound above. Finally the four stars are independent, since a relation makes the coefficients opposite at the ends of every edge and the graph has a triangle. Hence $r=4=2t$. ∎

This does not settle the [covering-number-two conjecture or replication](https://github.com/1337isnot1337/solved-conjectures/issues/2448). In particular it uses the rank of the full incidence matrix to force constant contact counts in the equality case.

## Review and scope

A second Codex session checked the written proof on 27 December 2026, including the basis exchange, the lift from a contracted edge, connectedness, the hypotheses of Andrásfai’s theorem and the edge-cover argument. The reviewer found no mathematical gap and suggested stating the convention for trivial minors. The proof before that clarification and this note had SHA-256
`15ace6297e05784c4a8f4d36c39f4e1ea88fdb3c3f1978a6cbf56f661131a6f0`.
There is no formal verification or independent priority finding.

The rank inequality for unit capacities follows by counting contacts alone. The separate [half-rank testing argument](https://github.com/1337isnot1337/solved-conjectures/blob/70acf8291571013a6e6e28c5628f9d2e28bb2ea4/research/conforti-cornuejols/half-rank.md) requires least failure over all weights but does not assume minimality under minors. The two statements have different hypotheses.

[Kashiwabara and Sakuma](https://arxiv.org/abs/1210.4753) study the exact subclutter and uniqueness of an optimal fractional packing. [Fischetti’s December 2026 note](https://doi.org/10.5281/zenodo.25509188) studies a graph of stars for clutters of maximum member size three. We derive that graph from equality in a bound on linear rank, with no assumption on member size. I found no earlier full-rank equality classification in a search using the terms ideal minimally nonpacking clutters, tilde core, rank, critical graphs, uniqueness, stars and $Q_6$. This bounded search cannot establish priority.
