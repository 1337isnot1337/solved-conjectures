# Kelly–Ulam: recovering original-degree labels on induced motifs

**Status:** proved reconstruction invariant for the ordinary deck with an explicit support bound. This does not reconstruct the general graph or assert that surviving vertices of an ordinary one-deletion card can be degree-labeled. Direct written self-audit only; no independent review, formal verification, or priority claim.

## 1. Degree moments are proper-support counts

Let $G$ have $n\ge3$ vertices, let $F$ be a labelled induced motif on $k$ positions, and mark any subset $I$ of those positions to receive original degrees. Write $d$ for degrees in $G$, not in $F$ or in a card. For nonnegative exponents $\alpha_i$ with $k+\sum_{i\in I}\alpha_i<n$, the ordinary vertex deck determines
```math
 \sum_{\phi:F\hookrightarrow G\text{ induced}}
    \prod_{i\in I}d(\phi(i))^{\alpha_i}.
```

Each degree power counts ordered choices of $\alpha_i$ neighbors of $\phi(i)$, allowing repeats. Record the equality partition of these auxiliary positions and all original positions. Retain only partitions in which the core positions remain distinct and no required incidence makes a loop. Each partition gives a finitely specified injective pattern on at most $k+\sum\alpha_i$ positions, with its original core induced, auxiliary incidences required, and other edges free. For each such pattern, counts follow from Kelly averaging: an injection with support of size $m<n$ appears in exactly $n-m$ cards. Count each equality partition once, including partitions with an auxiliary neighbor coinciding with a different core vertex. Thus overlaps between neighbor lists preserve the degree-power identity rather than requiring new disjoint neighbors. Linear combinations allow every polynomial in the marked original degrees within the support budget.

## 2. A Newton basis that uses multiplicities

The degree multiset itself is already known by the edge deficit of each single card. Order its distinct values $d_1,\ldots,d_s$. Let $\mathcal A\subseteq\lbrace 1,\ldots,s\rbrace^I$ be a deck-known set containing every admissible ordered degree-index tuple for embeddings of $F$. At minimum respect the multiplicity of each original degree, and for each marked position its internal degree and its maximum possible degree after adding the $n-k$ other vertices. One can use any further proven support restrictions.

**Theorem.** The ordinary deck determines the exact number of induced embeddings of $F$ with every marked original-degree tuple in $\mathcal A$ whenever
```math
 k+\max_{\mathbf j\in\mathcal A}\sum_{i\in I}(j_i-1)\lt n .
```
If the support is empty all counts are zero. Any order of distinct degree values is valid; one can choose the order that gives the best stated bound.

To prove this, use the univariate Newton polynomials $p_j(X)=\prod_{h<j}(X-d_h)$ and the tensor products $p_{\mathbf j}=\prod_{i\in I}p_{j_i}$. The degree of $p_{\mathbf j}$ is the stated sum. Its evaluation at tuple $\mathbf q$ vanishes unless $q_i\ge j_i$ for every marked position, and its evaluation at $\mathbf j$ is nonzero because the degree values are distinct. Thus in any linear extension of the coordinatewise order on $\mathcal A$, the square evaluation matrix is triangular after ordering its rows and columns alike, with nonzero diagonal. Apply Section 1 to each Newton polynomial and invert this exact system. No independence or uniformity among embedding degrees is assumed.

If all $k$ vertices are marked, this gives the exact multiset of induced $k$-vertex graphs decorated by the vertices' **original** degrees, under the displayed budget. To pass from labelled count to multiset counts, use one labelled representative of each decorated isomorphism type and divide by the number of its decoration-preserving automorphisms. This is not the multiset of degree labels of **omitted** vertices from the degree-tagged two-deletion method; it labels vertices retained in smaller induced subgraphs.

### Concrete bounds

- With $s$ original degree values, marking only $t$ positions costs at most $t(s-1)$ beyond the $k$ motif vertices, independent of the degrees' sizes or gaps.
- If there are exactly two degrees with multiplicities $n-b,b$ and $b\le n-b$, put the majority degree first. Full decoration costs at most $\min(k,b)$. Thus $k+\min(k,b)<n$ suffices, including all orders $k\le n-b-1$ regardless of the actual degree gap. Naive interpolation at each position costs $k$.
- Generally attach to each original vertex the rank of its degree in the chosen order, starting with rank zero. For $t$ marked positions, the sum of the $t$ largest ranks in the multiset bounds the interpolation cost; using motif constraints may reduce it. This addresses motifs largely populated by the majority degree without pretending that every vertex's surviving card degree already labels its original degree.

## 3. A way to pin probes without card-visible anchors

If a vertex $v$ has a singleton original degree, marking just one position in a motif and selecting that degree identifies embeddings rooted exactly at $v$. The degree need not be separated by a gap from other degrees, so this is different from identifying $v$ within each ordinary card. With $s$ distinct degrees, such pinned induced motif counts are determined for every motif of order $k$ with $k+s-1<n$, or at the improved bound when fewer values are possible at the marked position. With several singleton degrees one can pin their roles simultaneously under the same multivariate budget. Partly specified patterns are obtained by summing over the induced realizations.

For example, the two leaf extensions in the [rooted-motif probe comparison](ROOTED-MOTIF-ROW-PROBES.md) can be distinguished even from their **ordinary**, uncolored decks. The new leaf is the unique degree-one vertex and there are just three degrees (1, 22, 23) in either parent. The five-position pattern with a leaf attached to a distinguished position of a 4-clique, rooted at the degree-one vertex, fits the support bound $5+2<33$. Its exact count differs by 12, as in the earlier comparison. This is a check of the ordinary-deck transfer, not a new small-order reconstruction claim.

## Attribution and limits

Kelly averaging and linear algebra of proper subgraph counts are classical. See [Dufresne, Jeronimo, Kenkel, Lindo and Villamizar](https://arxiv.org/abs/2604.16567) for the proper-support invariant framework and [Gonçalves and Thatte](https://arxiv.org/abs/2312.17022) for the limitations of unrestricted rooting at a deleted vertex. The specific contribution here is the overlap-safe degree-moment formula paired with a triangular interpolation on the feasible degree tuples, and the resulting multiplicity-sensitive order bound. It might follow from earlier invariant-theoretic arguments; priority is not claimed. A large number of distinct degrees or a near-spanning motif can exhaust the support budget, so this gives no universal recovery of the ordinary colored deck. The audit checked coincident auxiliary vertices, partial-edge patterns, the strict support inequality, triangularity on a non-product set, counts of decorated copies, and the singleton-degree application.
