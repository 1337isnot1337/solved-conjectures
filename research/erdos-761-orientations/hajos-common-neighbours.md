# Common neighbours in a Hajós construction

**Partial structural result for Erdős 761.** Consider a construction from $m$ disjoint copies of $K_s$, using ordinary Hajós joins and identifications of pairs of nonadjacent vertices. At an identification let $h$ be the number of common neighbours immediately before the identification. Count operations in the expression tree, using separate copies when an operand is reused. Write $G$ for the final graph and $w=\omega(G)$.

- If every identification has $h\le b$ for an integer $b\ge1$, then $G$ contains a clique of order at least $s/(2b+1)$.
- If every identification has $h\le1$, then $G$ contains a clique of order at least $\lceil(s-1)/2\rceil$, irrespective of the number or arrangement of the joins and identifications.
- In general the construction must satisfy
```math
\sum_{\rm identifications}h \ \ge\ \frac{ms(s-w)}{2w}-2(m-1).
```

Thus even if the final graph is triangle-free, intermediate identifications in a construction from large cliques must have linearly many common neighbours at some step. In the controlled case the surviving clique itself gives an orientation of growing dichromatic number whenever $s/b\to\infty$. The usual Hajós characterization only asserts that an $s$-chromatic graph contains a constructible subgraph. It supplies no upper bound on these intermediate common neighbourhoods. [Hajós constructions and the earlier join calculation](hajos-joins.md) · [Classical characterization and directed counterpart](https://doi.org/10.37236/8942)

## Tracking edges of the original cliques

Each original vertex keeps an image at every later operation. Track each original edge until it is deleted in a join. During an identification its image may merge with another edge but continues as a single real edge with the new endpoints. Once its image is deleted in a join, record that deletion permanently. Each join has two separate deletion records and inserts one new edge, initially representing no original edges. There are $2(m-1)$ such records.

For each original clique $i$, let $R_i$ be the graph of its original edges that ended in a deletion record. An independent set of $R_i$ maps injectively to a clique in $G$. Every pair in it is still joined by its surviving original edge, and the final graph has no loops. In particular $\alpha(R_i)\le w$.

Initially every original edge is alone. Merging two real edges at a common neighbour can join two nonempty groups of original edges, increasing by one the total excess of group sizes above one. Moving a group from a real edge to its permanent deletion record preserves the excess. Count excess on both current real edges and the permanent records. It is at most $\sum h$ throughout. Thus
```math
\sum_i |E(R_i)|\le 2(m-1)+\sum h .
```
Every graph on $s$ vertices and $e$ edges has independence number at least $s^2/(s+2e)$. To see this, take the vertices preceding all their neighbours in a random order and apply Cauchy–Schwarz to the sum of their selection probabilities. Consequently $|E(R_i)|\ge s(s-w)/(2w)$ for every $i$. This proves the lower bound on total common neighbours.

## The cycle-space bound

Write $\beta(R)=|E(R)|-|V(R)|+c(R)$ for the dimension of its binary cycle space, where $c(R)$ counts components, including isolated vertices. Put $K=\sum(h-1)_+$ over all the identifications. A stronger bound on the cycles in the lost edges is
```math
\sum_i\beta(R_i)\le 2(m-1)+K.
```

For each partial construction, start with the direct sum of the binary cycle spaces of its original cliques. Map a vector linearly to the parities with which its edges use each current real edge and each previous deletion record. The dimension of the kernel is at most the sum $K$ charged so far. It starts at zero. In a join the real edges from the two operands remain distinct apart from the two deleted edges, which get separate new coordinates. The new edge has initial coordinate zero. Identifying the two join vertices introduces no equality between edge coordinates. Hence the kernel dimensions add.

Consider instead a pair identification. For any vector with zero parity in every previous deletion record, its current real-edge coordinates form an even subgraph. Indeed all copies of an edge in a deleted group had the same endpoint images at deletion, and those endpoint images stay equal under subsequent vertex maps. Even multiplicity in that record therefore contributes zero boundary. The whole original vector has zero boundary as a sum of cycles.

On the current graph the map of binary cycle spaces induced by identifying the pair has kernel dimension $\max(h-1,0)$. Any vector mapped to zero can use only the two edges to a common neighbour, taken together or both omitted. At the two vertices being identified an even number of these pairs must be taken, which is the only further restriction. This proves the dimension formula, including $h=0$. A vector newly in the kernel of the tracking map has zero old deletion coordinates, and its previous real-edge vector lies in precisely this cycle-space kernel. The latter map from the new kernel has the old kernel as its kernel, so nullity increases by at most $\max(h-1,0)$.

At the end, cycles supported in the disjoint $R_i$ map entirely into the $2(m-1)$ deletion coordinates. Rank-nullity gives the claimed bound on the sum of their dimensions. If $K=0$, some $R_i$ has cycle rank at most one, since $2(m-1)<2m$. Deleting at most one vertex makes it a forest. One side of a bipartition of that forest has size at least $\lceil(s-1)/2\rceil$ and survives as a clique.

If every $h\le b$, the number of identifications is at most $ms$, since each consumes a vertex and none are added beyond the original cliques. Thus $K\le(b-1)ms$. Some $R_i$ has $\beta(R_i)<2+(b-1)s$ and consequently has at most $s-1+\beta(R_i)\le bs$ edges. The independence bound yields a surviving clique of size at least $s/(2b+1)$.

## Consequence for a possible counterexample

For large $w$ a random tournament on $w$ vertices has no transitive set of size $\lceil 3\log_2 w\rceil$ with positive probability, by the first-moment bound $\binom{w}{k}k!2^{-\binom{k}{2}}$. Hence a host with maximum dichromatic number at most $q$ has clique number $O(q\log(2q))$. If such a host has ordinary chromatic number $s$, every construction from $K_s$ of a subgraph supplied by Hajós's theorem needs an identification with $\Omega(s/(q\log(2q)))$ common neighbours as that ratio tends to infinity. Their edges can merge or be deleted later in the proof, so this conclusion by itself does not place a large oriented witness inside the final host.
