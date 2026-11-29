# Alternating spokes at heterogeneous terminal interfaces

Partial result for [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). In the [shared-terminal lift](SHARED-TERMINALS.md), let $`B`$ be the private graph on $`N`$ vertices. For a private vertex $`x`$, let $`d_x`$ be the number of its terminal neighbors. Write $`D=|\{x:d_x>0\}|`$ and $`q=N-D`$. Edges joining two terminals are set aside until the end.

## Two copy types

Fix a partition of the private edges into nonempty simple paths. Make two abstract copies, A and B, of each base path. The permitted ownership at a private vertex $`x`$ is:
- Type U ($`d_x=0`$): it cannot own any path.
- Type O ($`d_x`$ odd): it can own at most one path per copy type.
- Type E ($`d_x>0`$ even): it can own up to two distinct paths of one copy type, chosen at $`x`$, and none of the other.

A path in either copy type can have at most one owner, who must be an endpoint. Let $`M`$ count the unowned path occurrences across both types. For every even $`r\ge2(\lfloor\max_x d_x/2\rfloor+1)`$, the lifted graph without shared edges admits a partition into exactly
```math
\frac{r(D+M)}{2}
```
simple paths. In particular $`M\le q`$ suffices for the conjectured shared rate $`\lambda\le N/2`$. If the graph on the terminals has its own Gallai partition, restore those edges separately to obtain the ordinary bound on all these even lifts. This proviso holds automatically for two terminals, including when their edge is absent. The case with no private vertices is vacuous here.

Order the distinct terminal neighbors of each vertex $`x`$ as $`m_1,\ldots,m_d`$. Make one pattern with a ray attached to $`m_1`$, successive transits $`m_j,x,m_{j+1}`$, and a ray attached to $`m_d`$. For $`d=1`$, the pattern has just two rays at the same terminal. The pieces are slots, initially drawn from alternating copy types, starting with either type. Thus every spoke of $`x`$ occurs once in each local copy: at each terminal in the pattern its two incident slots have opposite types. For odd $`d`$ one ray belongs to each type; for even $`d`$ both rays are in the same type, which can be chosen independently at $`x`$. Extend each owned ray by its base path. This is legal because the path is simple, private, and ends at $`x`$.

Take $`r/2`$ copies of each type. Number a pattern's slots separately within each type, starting at zero. For the output pattern indexed by $`i`$, draw slot $`j`$ of its type from replica $`i+j`$ modulo $`r/2`$ of that type. Each slot uses each of its occurrences once. There are at most $`\lfloor d/2\rfloor+1`$ slots in one type, so the output pattern draws its pieces from distinct copies. Its ordered terminals are distinct, so the result is simple even when the private parts of different slots would intersect in a single copy. Each positive-degree vertex supplies $`r/2`$ assembled paths and each unowned occurrence contributes $`r/2`$ free paths. This proves the count.

In particular, if a matching assigns all but $`f`$ original base paths to distinct O endpoints, use that same matching in both copy types. It yields $`M=2f`$ and rate at most $`D/2+f`$. The full ownership model also uses even-degree vertices and may choose different endpoints in the two copies.

## Exact shortage for a cap-two endpoint graph

Suppose the supplied private partition has at most two path ends at every vertex. Such a partition exists by [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), based on Lovász's theorem. Its endpoint multigraph has one edge per base path, with that path's ends as the edge ends. Its nontrivial components are paths or cycles, with a parallel pair counted as a cycle. Ignore isolated vertices. Let:
- $`g`$ count gaps between consecutive U vertices along the components, including wraparound in a cycle and the full circuit when a cycle has exactly one U;
- $`b`$ count nonempty exterior branches of path components meeting U that contain an E vertex. Such a branch runs from a component end to its nearest U, and exists only if the component end is not U;
- $`c`$ count cycle components avoiding U that contain an odd number of E vertices.

Then the **exact minimum** unowned count in the two-copy ownership model is
```math
M=2g+b+c.
```
The formula does not purport to optimize general shared-terminal partitions.

To prove it, split at every U. Adjacent segments can share only a U vertex with no capacity, so the optima add. For the upper bounds below, the following assignment is useful on a linear segment: give one occurrence of each edge to each end, in opposite types. Choose the types from left to right so that a degree-two O vertex receives opposite types at its two incidences, and a degree-two E vertex receives the same type at both. This uniquely specifies the next type once an initial type is chosen. Any assignments at U are then deleted.

1. **U-to-U gap.** With $`k`$ interior vertices there are $`2(k+1)`$ path occurrences and only $`2k`$ ownership capacity. The linear assignment loses exactly two. When the two boundary occurrences represent the same U on a cycle, it still only loses the two assignments at that vertex.
2. **Exterior branch.** An all-O branch has no loss: give both copies of each edge to the end farther from U. If a branch contains E, a lossless assignment is impossible. The neighbor of U would need to take both copies of its edge to U, exhausting its two slots. This forces the next vertex to take both copies of the next edge, and so on back to the outer end. Every vertex would therefore have to be O. The linear assignment loses exactly one.
3. **Path avoiding U.** The linear assignment loses nothing; a component end receives at most one occurrence.
4. **Cycle avoiding U.** With no E, a cyclic orientation gives each vertex both copies of one edge, with no losses. Otherwise any full assignment exhausts every vertex's two slots. In a cyclic order, let $`t_i`$ be the number of occurrences of the next edge taken by vertex $`i`$. Then $`(2-t_{i-1})+t_i=2`$, so $`t_i`$ is constant. An E vertex cannot take both copies of one edge, forcing $`t_i=1`$. Thus every edge must give one copy to each end. In a cyclic scan the type assigned by a vertex on its next edge equals the preceding vertex's next-edge type at O, and is the opposite at E. Consistency is therefore equivalent to an even count of E. In the odd case follow the linear rule except at the closing edge, where both vertices demand the same type; discard one of those two demands. The assignment loses exactly one.

## Consequences and a boundary example

- **Arbitrary neighborhood parities:** If each undominated vertex occurs at most once in the endpoint multigraph, then $`M\le q+c`$. Indeed each U-to-U gap spends two distinct U vertices and each penalized exterior branch spends one distinct U vertex. Hence $`c=0`$ suffices for the Gallai ceiling in the stated lifts. In particular the U condition holds when their private degrees are all odd, and [one even exception can be removed by parity augmentation](DOMINATING-PAIR.md#allowing-one-undominated-private-vertex). The absence of bad cycles is a separate condition on the chosen partition.
- **Forest private graph, arbitrary terminal neighborhoods:** At each private vertex of even degree pair its incident edges; at an odd vertex leave just one unpaired. Following these pairs produces trails. A forest admits no nontrivial closed trail or trail revisiting a vertex, so every trail is a simple path. The endpoint multigraph is a matching with isolated vertices, hence $`c=0`$ and no U occurs twice. This gives $`M\le q`$ with no parity assumption on either private degrees or terminal degrees.
- **All positive terminal degrees odd:** Here $`b=c=0`$, so the exact shortage is twice the number of U-to-U gaps. Equivalently for the single matching, a component $`K`$ with $`g_K`$ eligible endpoints has shortage $`\max(0,|E(K)|-g_K)`$: orient a cycle cyclically, orient a path toward any ineligible vertex if one exists, and otherwise orient it along the path. The same parity augmentation gives the bound in the all-odd-neighborhood case with at most one even undominated private vertex.
- **Mixed parity that defeats the odd-only matching but not the new rule:** Take a private cycle of even length, with every private vertex adjacent to exactly two terminals; the two neighbors can vary with the vertex. The single matching to odd-degree owners is empty. With the singleton-edge base partition, the endpoint cycle has an even number of E vertices and the new rule gives $`M=0`$. More generally the base forest result can use arbitrary even neighborhoods and odd neighborhoods together.

The construction and its shortage formula were developed in two research passes. [Reproducible checks](verify_alternating_spokes.py) compare the shortage formula to exhaustive phase selection and maximum matching on 6,555 endpoint components. They also check exact edge coverage, simplicity and counts for 16,075 paths in 600 sampled finite lifts. The remaining issue is choosing or modifying private partitions that avoid or can afford the penalized cycles and gaps in all graphs. No general resolution or priority claim is made.
