# Four exterior edges separate the uncovered triangle components

In a globally vertex-minimum four-edge-connected quintic counterexample, let $`G[S]`$ contain a spanning triangle-tree. Its additional edges use pairwise disjoint sets of triangles along the [chord paths](EXACT-TERNARY-BOUNDARIES-ON-A-SPANNING-TRIANGLE-TREE.md#chords-as-paths-on-the-triangles). Retain all vertices of $`S`$ and the edges of the triangles left uncovered. **At most four physical edges outside $`G[S]`$ then suffice to separate every two distinct components of this retained graph in the exterior.** More precisely, after the deletion each connected component of the exterior meets at most one of the retained components. There is no upper bound assumed on the number of sites, triangles, chords or boundary ports.

A second consequence covers arbitrary proper subgraphs on at least three vertices, with no triangle hypothesis. If a subgraph realizes every nonzero balanced ternary demand and misses zero, it can meet the exterior only at **two or three vertices, with two exterior edges at each**. Combined with the triangle-tree density bound, this implies that every subgraph of a simple quintic minimum that contains a spanning triangle-tree has a nowhere-zero three-flow of its own.

## A sharp cut average for any terminal network

Let $`J`$ be a finite undirected graph or multigraph with $`t\ge2`$ distinct terminals. For a nonempty proper terminal set $`A`$, let $`\lambda(A)`$ be the least number of edges in a cut whose terminal intersection is exactly $`A`$. Write $`d_i=\lambda(\{i\})`$. For any $`1\le a<t`$,

```math
\frac{1}{\binom{t}{a}}\sum_{|A|=a}\lambda(A)
\ \ge\ \frac{a(t-a)}{t(t-1)}\sum_i d_i.
```

The complete graph on the terminals attains equality for every $`a`$. The bound for integer capacities also follows by doubling all edges, applying the Lovász–Cherkassky free multiflow theorem, and averaging which pairs of terminal ends are separated. [Statement of the finite Lovász–Cherkassky theorem](https://londmathsoc.onlinelibrary.wiley.com/doi/10.1112/tlm3.70001).

To prove the bound, choose one minimum cut for each $`a`$-element set and encode a vertex by its membership in the chosen shores. Distinct terminals have Hamming distance $`2R`$ where $`R=\binom{t-2}{a-1}`$. For terminal $`i`$ give vertex $`v`$ the integer value $`h_i(v)=\max(0,R-\mathrm{dist}(v,i))`$, using distance between the two membership vectors. At most one of these values is positive at any vertex. If the same index is positive at both ends of an edge, its change is at most the Hamming length of that edge. If different indices are positive, the sum of the two changes is at most that length by the triangle inequality and the terminal separation $`2R`$. The same bound holds with at most one positive endpoint.

For each of the $`R`$ positive integer levels of $`h_i`$, its upper level set isolates terminal $`i`$ and costs at least $`d_i`$. Summing over edges and levels gives $`R\sum_i d_i\le\sum_{|A|=a}\lambda(A)`$ because the total Hamming length counts all chosen cut edges with multiplicity. Division gives the formula. This proof also works with nonnegative real edge capacities.

## A four-edge separation certificate

Suppose every binary terminal partition in a unit-capacity network has minimum cut at most two. In each connected component with $`t_j\ge2`$ terminals, a spanning tree pairs any chosen even number of them by edge-disjoint paths. For example, retain each tree edge for which one side contains an odd number of the chosen terminals; pair its incidences at every even-degree site and leave one path end at each odd-degree site. There can be no residual circuit in the tree. Choosing opposite sides for the endpoints of each resulting pair shows

```math
\sum_j\left\lfloor\frac{t_j}{2}\right\rfloor\le2.
```

Hence at most two connected components have more than one terminal. A single such component has at most five terminals; two have at most three each. Discard all components with zero or one terminal, which require no separator. Let $`t`$ be the remaining terminal count, so $`2\le t\le6`$ whenever work remains. The cut average with $`a=\lfloor t/2\rfloor`$ gives

```math
\sum_i d_i\le\frac{2t(t-1)}{\lfloor t^2/4\rfloor}<7.
```

The largest right side over this interval is $`20/3`$. Each retained terminal has integer $`d_i\ge1`$. In each connected component omit one terminal having largest $`d_i`$. Delete the edges of one minimum isolating cut for every other retained terminal. Every two terminals in the same component are now separated, since a cut isolating at least one of them was deleted. With two connected components the cost is at most $`6-2=4`$. With one it is at most four if some $`d_i\ge2`$, and otherwise is $`t-1\le4`$. The ordinary star with five terminal leaves attains four, while every binary cut of that star has minimum at most two. [Finite cut and separator replay](verify_terminal_cut_separation.py).

## Applying the certificate to a triangle-tree bank

In the simple quintic minimum, form the retained graph on $`S`$ using only the uncovered triangles, including all isolated sites. Remove all of $`G[S]`$'s edges from $`G`$. Identify each retained component to one terminal of the resulting exterior $`J`$. Every missed demand in $`G[S]`$ is a sum of signed columns of the uncovered triangles. Each column is supported on one retained component and has sum zero modulo three, so every missed demand totals zero on each component separately.

Suppose some terminal partition in $`J`$ has minimum cut at least three. Replace the bank by two vertices representing the two groups and add one edge between them. Every cut separating those vertices has at least three exterior edges and the new edge. Every cut keeping them together is an old cut of the same width. The replacement is therefore four-edge-connected and has fewer vertices. A flow on it has nonzero total on either group of old sites, so its induced demand is realized on $`G[S]`$. It would lift to a three-flow of the original graph. Thus all terminal partitions have minimum cut at most two. The preceding certificate deletes at most four actual edges of $`J`$, each coming from the original exterior. It separates every pair of retained components there. If only one retained component exists, no edges need be deleted.

## A subgraph realizing every demand except zero

Let $`H`$ be any proper subgraph on at least three vertices in a globally minimum simple quintic counterexample, with every nonzero balanced demand realizable and zero missing. It is connected, since otherwise a demand joining two components is impossible. It is induced: an additional edge between two old sites leaves two different possible residuals on $`H`$, at least one nonzero. The induced bank would then realize every demand and lift any flow of the smaller contraction. If $`H`$ spans $`G`$ but omits some edge, this argument gives a flow of $`G`$ directly.

The internal minimum degree of $`H`$ is at least three. A degree-one site forbids a demand which is zero there and nonzero at two other sites. If a site $`x`$ has degree two, giving it demand one fixes both incident currents. Varying the other entries shows that $`H-x`$ realizes every balanced demand, since each of these prescribed full demands is nonzero. Now orient the two edges oppositely at $`x`$ and meet their opposite residual on $`H-x`$. This would realize zero on $`H`$.

Consequently each active exterior owner has at most two external edges. If any has just one, a flow of the smaller contraction of $`H`$ induces a nonzero demand there and already lifts. Thus every active owner has exactly two exterior edges. In the exterior obtained by deleting $`E(H)`$, take the active owners as distinct terminals. Every single-terminal cut has width at least two. A shore consisting of that owner has width two. If it contains ordinary exterior sites, moving the owner outside changes the width by at most two and leaves an ordinary shore of width at least four in $`G`$. Inactive old sites are isolated and may be omitted.

If there are $`t\ge4`$ terminals, the balanced cut average gives a binary terminal partition of width strictly greater than two, since $`2\lfloor t^2/4\rfloor/(t-1)>2`$. Replace $`H`$ by two sites joined by an edge using this partition and assign inactive sites to either group. The preceding connectivity proof applies. The replacement's edge forces a nonzero residual and the subgraph lifts it. This contradiction leaves at most three active sites. Four-edge connectivity requires at least two. A single edge is the exception at order two, since it misses only zero. For orders at least three this proves that $`|\delta_G(V(H))|\in\{4,6\}`$. Both shores contain a cycle: a nonempty forest of order $`s`$ and $`c`$ components in a quintic graph has width $`3s+2c`$, which cannot be four or six.

Finally suppose an arbitrary subgraph $`K`$ with a spanning triangle-tree has no three-flow. By the [exact boundary formula](EXACT-TERNARY-BOUNDARIES-ON-A-SPANNING-TRIANGLE-TREE.md#chords-as-paths-on-the-triangles), its chord paths partition all its triangles and zero is its only missed demand. An additional induced chord would make the bank realize every demand. In the proper induced case the bound just proved gives width at most six, while the [triangle-tree density bound](EXACT-TERNARY-BOUNDARIES-ON-A-SPANNING-TRIANGLE-TREE.md#consequences-for-a-minimum-four-edge-connected-obstruction) gives width at least $`|V(K)|/2+7`$. If $`K=G`$, the same density bound contradicts width zero. Therefore such a subgraph cannot occur. Four-edge-connected graphs lacking a spanning triangle-tree still include the unresolved general case.
