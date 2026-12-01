# The common acyclic set in a critical graph can lose just one colour

**Partial result for Erdős 761.** For every $s\ge3$ and $m\ge1$, there is a finite $(s+1)$-critical graph $K$ such that every list of $m$ orientations of $K$ has a single acyclic induced subgraph of ordinary chromatic number $s$ in common. Here critical means **every proper subgraph**, including the deletion of a single edge, is $s$-colourable. The host $K$ also has an orientation of dichromatic number at least $s$.

The loss of one ordinary colour is sharp in this class. Every $(s+1)$-critical graph contains a cycle. Give that cycle a cyclic orientation and extend the orientation to the remaining edges. An acyclic induced subgraph of this orientation is proper, so it uses at most $s$ ordinary colours.

## Ensuring every edge can be the sole monochromatic edge

Use the [finite spherical net](near-bipartite-orientations.md) $F$ on the unit sphere of dimension $s-2$. For a sufficiently small positive mesh $\eta$, join net vertices $u,v$ when $\lVert u+v\rVert\le2\eta$. The cited proof gives $\chi(F)=s$. The spherical cells of a regular simplex give a proper $s$-colouring for every rotation of the partition, assigning boundary points arbitrarily to incident cells.

Choose a unit vector $p$ such that both $p$ and $-p$ lie in cell interiors. The union of all cell boundaries and their antipodes has empty interior. The two cells are different, since none contains antipodal points. Choose $\eta$ so small that the spherical chord-distance balls of radius $4\eta$ about $p$ and $-p$ lie in those respective interiors, as well as satisfying the mesh bound for proper colouring.

For a given edge $uv$ of $F$, rotate the partition so that $u$ occupies the position of $p$. All neighbours of $u$ lie within $2\eta$ of $-u$. All neighbours of $v$ lie within $2\eta$ of $-v$, and $\lVert -v-u\rVert\le2\eta$. Thus the union of the two neighbourhoods uses only two colours in this colouring of $F$.

This has the following consequence for **any** finite graph $J$ mapping to $F$. For a given edge $xy$ of $J$, take the colouring just obtained for its image edge. Pull it back to $J$ and recolour $x,y$ with a third colour absent from the two neighbourhoods. The only monochromatic edge is $xy$. Equivalently $J/xy$ is $s$-colourable.

## Embedding the host in a critical graph

We include the product-colouring argument to ensure the copy is induced and the criticality applies to edge deletions. It uses the theorem of Greenwell and Lovász that for $s\ge3$, every proper $s$-colouring of a finite direct power of $K_s$ is projection onto one coordinate followed by a permutation of the colours. Vertices of the power are words, adjacent exactly when they differ in every coordinate. The critical embedding criterion is also due to Greenwell and Lovász. [*Applications of product colouring*](https://doi.org/10.1007/BF01886093)

Let $J$ be an $s$-chromatic graph with no isolated vertices, with $J/e$ $s$-colourable for every edge $e$. Let $\mathcal A$ consist of all maps from $V(J)$ to $[s]$ that make at least one edge monochromatic. Represent $x\in V(J)$ by its word $(a(x):a\in\mathcal A)$ in the direct power $P$ indexed by $\mathcal A$. Distinct vertices have different words. For example the map assigning colour one only to $x$ and colour two elsewhere belongs to $\mathcal A$, because $J-x$ contains an edge when $\chi(J)\ge3$. All words representing $V(J)$ agree in the coordinate of a constant map, so they form an independent set of $P$.

Add exactly the edges of $J$ on these representatives to form $W$. Every proper $s$-colouring of $P$ is a permuted coordinate, and every coordinate is improper on $J$. Hence $W$ requires more than $s$ colours. For each $e\in E(J)$ there is a coordinate whose only monochromatic edge is $e$, by $s$-colourability of $J/e$. Projection to it properly colours $W-e$. Take a subgraph of $W$ minimal under inclusion with chromatic number greater than $s$. It must contain every edge of $J$, and consequently all the representatives. They induce exactly $J$. Deleting any vertex of the minimal subgraph permits an $s$-colouring, so giving the missing vertex a fresh colour proves that its chromatic number is exactly $s+1$.

## Applying the embedding

Apply the [common induced-copy theorem](full-chromatic-acyclic-sets.md) to the spherical graph $F$ and $m$, including its optional blow-up, to obtain $J$ mapping to $F$. Discard isolated vertices of $J$ if present. Every orientation of the smaller graph extends to the larger one, and removing isolated vertices from the common acyclic set preserves its chromatic number $s$. The existing orientation of dichromatic number $s$ is also unaffected. The neighbourhood argument gives $s$-colourability of every $J/e$, so the critical embedding applies. Since $J$ is induced, every list of orientations of the critical graph restricts to a list on $J$ and the common acyclic set remains induced. An orientation needing $s$ colours on $J$ can be extended arbitrarily on the remaining edges.

This rules out obtaining an unbounded chromatic drop for **all** acyclic induced sets merely by passing to a critical graph and picking a fixed number of orientations. A proof for the full conjecture may still use how different acyclic sets can fit together in a partition. The critical extension gives no fractional-colouring or girth bound on the whole critical graph.
