# Ordered group products

The obstruction for block weights also applies to a noncommutative dimension lift. The relevant blocks can vary across vertices. Their coordinate slices then partition the edges, while different slices can share vertices.

Let $G$ be a group, and fix $g_1,\ldots,g_n\in G$. Define the ordered product $P(x)=g_1^{x_1}\cdots g_n^{x_n}$ at each cube vertex $x$. A model edge set $M$ may select an edge using its direction and the two endpoint products, ordered by the bit in the edge direction. Each direction may use an arbitrary lookup rule.

For each vertex and direction, let $h_i(x)=L_i(x)g_i L_i(x)^{-1}$, where $L_i(x)=g_1^{x_1}\cdots g_{i-1}^{x_{i-1}}$. Write $c(x)$ for the number of distinct values among the $h_i(x)$ at $x$. For every four-cycle-free subgraph $H$,
```math
e(H)\le n2^{n-2}+\frac14\sum_{x\in Q_n}c(x)
 +3\lvert M\setminus E(H)\rvert+\lvert E(H)\setminus M\rvert.
```
Thus the density of a four-cycle-free model on a finite group is at most $1/2+\lvert G\rvert/(2n)$. The more precise bound uses the average of $c(x)$ in place of $\lvert G\rvert$, and applies to infinite groups as well.

## Proof

Flipping bit $i$ left-multiplies $P(x)$ by $h_i(x)^{1-2x_i}$. The same flip leaves $h_j(x)$ unchanged for $j\le i$ and conjugates $h_j(x)$ by $h_i(x)^{1-2x_i}$ for $j\gt i$. In particular, if $h_i(x)=h$, the set $`B_h(x)=\{j:h_j(x)=h\}`$ is unchanged by flipping $i$. Conjugation by a power of $h$ fixes $h$ and cannot map another element to $h$.

For each fixed $h$, a vertex $x$ and the coordinates in $B_h(x)$ determine a coordinate subcube on which the set $B_h$ is constant. Any two such subcubes for the same $h$ are disjoint or coincide. For every direction edge, its value $h_i$ agrees at both endpoints, and it belongs to exactly one of these subcubes for that value of $h$. For each vertex $x$, the positive-dimensional subcubes containing it from all values of $h$ number exactly $c(x)$. There are only finitely many values to consider at any finite $n$.

In a subcube of dimension $k$ with value $h$, take its base vertex $z$ with every free bit zero. Every path in the subcube that turns free bits from zero to one left-multiplies by $h$ at each step. At weight $t$ in its free coordinates, the endpoint product is $h^t P(z)$. Accordingly, for direction $i$ in this subcube the selector in $M$ depends only on $i$ and the weight of the other free bits. Apply the single-slice estimate in the [block-weight proof](block-weight-bound.md) to this subcube.

The error terms sum over the edge partition. Each vertex belongs to subcubes whose dimensions sum to $n$, since their free-coordinate sets partition the directions there. Thus the base term, summed over the positive-dimensional subcubes, equals
```math
\sum_{\text{slices }S}\frac{\dim(S)+1}{4}\lvert V(S)\rvert
=\frac14\sum_{x\in Q_n}(n+c(x)).
```

## Remaining route

A finite-state construction based on arbitrary ordered group multiplication, even a noncommutative product with a different selector for each coordinate, cannot maintain a constant density excess with $o(n)$ group elements. To escape this obstruction, a product lift needs linearly many effective conjugate increments on average, or its selectors need information beyond the two endpoint products and the direction. The proof gives no estimate for arbitrary automata with noninvertible transitions.

The algebra and bound were cross-checked on 900 independently generated models in the permutation group on three letters, in dimensions 1 through 9. For each model the check computed both endpoint products, checked that the direction class stays fixed across its edge, and compared the bound against a square-free graph obtained by deleting edges from an independently perturbed model. A separate exhaustive check in dimension 3 compared all 512 block-weight rules with every square-free graph, for 1,485,824 pairs.
