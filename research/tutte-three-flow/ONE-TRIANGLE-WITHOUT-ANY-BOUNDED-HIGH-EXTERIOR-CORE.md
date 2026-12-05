# One triangle without any bounded high exterior core

There is an absolute $`\eta>0`$ and an infinite family of simple four-edge-connected quintic graphs $`G`$, each with a nowhere-zero three-flow and exactly one triangle $`S`$, such that **every exterior core satisfying the internal degree conditions below has at least $`|V(G)|^\eta`$ vertices**. The ordinary exterior $`X=G-S`$ is four-edge-connected and has minimum degree four. Thus every exterior vertex is high, no cubic low site is available, and the [high-core criterion](ELIMINATING-UNBOUNDED-CUBIC-CORES-IN-THE-HIGH-EXTERIOR.md) asks for a connected induced subgraph of minimum degree at least three, with at least one vertex of internal degree four or more. The whole exterior qualifies. The triangle itself is the only shore containing a spanning triangle-tree.

## A bipartite graph with small cuts only at single vertices

Paredes gives quintic graphs on arbitrarily large orders $`N`$ with girth $`\Omega(\log N)`$ and all adjacency eigenvalues other than the simple eigenvalue five bounded in absolute value by $`4+\varepsilon`$. Take $`\varepsilon=1/2`$. Use the bipartite double cover $`B`$, with two copies of each site and both lifts of every edge. Its adjacency matrix has blocks zero on the diagonal and the original adjacency matrix off diagonal, giving both signs of the original eigenvalues. The original graph is connected and nonbipartite by the eigenvalue hypothesis, so $`B`$ is connected and its second-largest eigenvalue is at most $`9/2`$. Its girth is at least that of the base: a simple cycle in the cover projects to a closed walk with no immediate reversals, which contains a base cycle. [Pedro Paredes, *Spectrum preserving short cycle removal on regular graphs*](https://arxiv.org/abs/2002.07211).

For a vertex subset $`U`$ of $`B`$ of size at most half the order, apply the Laplacian Rayleigh bound to its indicator minus its mean. This gives

```math
|\delta_B(U)|\ge (5-\lambda_2)|U|\left(1-\frac{|U|}{|V(B)|}\right)\ge\frac{|U|}{4}.
```

Hence any cut of size at most seven has a shore of size at most 28. Take girth $`g>28`$. That small shore induces a forest; if it has $`s`$ vertices and $`b`$ nonempty connected components its boundary has size $`3s+2b`$. Thus every cut of size at most seven isolates a single vertex.

## Closing nine sockets by one triangle

Choose a perfect matching of $`B`$, which exists by Hall's theorem for regular bipartite graphs. Write its two sides as $`L,R`$, and orient matching edges from $`R`$ to $`L`$ and all others from $`L`$ to $`R`$. Each vertex has integer divergence three or minus three, giving a nowhere-zero ternary flow.

Remove a chosen $`a\in L`$ and also two matching edges. Choose the edges at distance at least three from $`a`$ and at least two from each other, measuring the distance to or between their nearest endpoints. This is possible for all sufficiently large graphs because a bounded-radius neighborhood in degree five has bounded size, and the perfect matching covers all sites. Write $`X`$ for what remains. There are nine distinct owners of missing incidences. They are independent in $`X`$: the five neighbors of $`a`$ belong to $`R`$, the two endpoints of each removed edge are no longer adjacent, and the distance conditions exclude all other adjacencies. Every site in $`X`$ has degree four or five.

Any cut of $`X`$ of width at most three would have at least two vertices on each side by the minimum degree. Put $`a`$ on the side of at least three of its five neighbors and restore the two matching edges. The cut of $`B`$ then has width at most $`3+2+2=7`$ with at least two vertices on each side, which was excluded. Thus $`X`$ is four-edge-connected, including connectedness itself.

At the nine sockets use the old signed currents outward from $`X`$. At the neighbors of $`a`$ one is positive and four negative. Each removed matching edge supplies one of each sign. Partition the three positive sockets and six negative sockets into three triples, each of a constant sign. Add three new vertices forming a triangle $`S`$ and attach one triple to each. Orient the triangle cyclically. Every new site has socket divergence three or minus three and zero triangle divergence, and every old site retains its original ternary conservation. This supplies a physical three-flow on the resulting simple quintic graph $`G`$.

A cut splitting $`X`$ already costs four. A cut keeping $`X`$ intact and separating $`k\in\{1,2,3\}`$ new sites costs $`3k+k(3-k)\ge5`$. There is no other triangle: $`X`$ is bipartite, each exterior site owns at most one socket, and no two socket owners are adjacent in $`X`$. Since adding any vertex in the construction of a triangle-tree creates a second triangle, $`S`$ is the only nonempty spanning-triangle-tree shore. [Finite check of the surgery, the explicit flow, both edge connectivities and triangle uniqueness](verify_single_triangle_core_construction.py).

## Minimum possible order of a witness

Every proposed exterior witness $`A`$ has minimum internal degree at least three, since $`X`$ has no low site to support any degree-two exception. Start at a vertex of $`A`$ of internal degree at least four. All nonbacktracking outward branches through radius $`r=\lfloor(g-1)/2\rfloor`$ have distinct vertices, as a collision creates a cycle of length at most $`2r<g`$ in the subgraph of $`B`$. The root has at least four children and preceding levels below radius $`r`$ have at least two children per nonroot. Therefore

```math
|A|\ge 1+4(2^r-1).
```

The girth $`g=\Omega(\log |V(G)|)`$ gives the claimed power bound after discarding finitely many orders. This construction satisfies the degree obstruction simultaneously across every spanning-triangle-tree shore while its smallest possible witness grows. A finite-order deduction from counterexample minimality would have to use further information, such as restrictions on the actual boundary words that coexist across the shore.
