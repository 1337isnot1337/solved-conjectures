# Exact path partition across a ring of edge cuts

This is a separator formula for [Gallai's path decomposition conjecture](README.md). It concerns cuts in **edges between disjoint vertex sets**, rather than the earlier gluing of two sides sharing two vertices.

Let $`H_1,\ldots,H_r`$ be disjoint connected graphs, $`r\ge2`$. Add one connector edge between consecutive pieces in a cyclic order, with two distinct connector edges for the case $`r=2`$. The resulting graph $`G`$ must be simple. Each piece has two connector incidences, which may be at the same vertex. Replace each of its incidences by an edge to its own new leaf to obtain $`H_i^+`$. In a path partition of this augmented piece, the two marked leaf edges have one of three types:

- **Transit:** both lie on one path.
- **Separated:** they lie on different paths, which may intersect in the piece.
- **Clean separated:** the two paths are vertex-disjoint.

Let $`a_i=p(H_i^+)`$, let $`s_i`$ be the least partition size subject to separation, and let $`g_i`$ be the least size subject to clean separation. If clean separation is impossible set $`g_i=+\infty`$. Then
```math
p(G)=\sum_i a_i-r+\delta,\qquad
\delta=\min\left\{\min_i(g_i-a_i),\
\min_{i\lt j}\big((s_i-a_i)+(s_j-a_j)\big)\right\}.
```
Here $`\delta\in\{0,1,2\}`$ and all three values occur.

## Composition proof

Cut all connector edges in a global path partition and give their two ends the corresponding virtual leaf edges in the local pieces. The original partition induces local partitions, including singleton virtual edges when an original path had no other edge at that end. Cutting one connector into two stubs adds precisely one to the sum of path counts. Conversely the full joins delete both stubs and connect the two local paths along the real edge. Valid full joins recover a graph path partition at a saving of exactly $`r`$.

The full joins are valid precisely when at least two pieces are separated or at least one piece is clean separated. To verify this, follow the sequence of connectors used by a joined component: it follows the cyclic order until it reaches a separated piece. With no separation, the connector component is a circuit and is not a path. With two or more separations, each such segment has distinct first and last pieces, visits each piece at most once, and is a simple path because the pieces are vertex-disjoint. With exactly one separation, the single connector path visits that piece twice, using both of its marked paths. It is simple if and only if those two local paths are vertex-disjoint. Removing a virtual leaf cannot remove a shared original vertex, even for a singleton stub. Paths in the local partitions not touching a stub are unaffected.

To minimize the path count, force either a clean separation in one piece or some separation in two pieces and take arbitrary minima in the others. This proves the displayed equality. Always $`s_i\le a_i+1`$ since splitting a transit path at any original vertex of the transit produces two marked paths at cost one. Thus the penalty is at most two. It is two exactly when all minimum partitions at every piece are transit and no piece admits clean separation at cost at most $`a_i+1`$. For sharpness, take a ring of three singleton pieces, i.e. a triangle, and attach zero, one or two pendant leaves at distinct vertices (the new leaf belongs to the same piece as its neighbor). The penalties are respectively two, one and zero: the augmented singleton is a two-edge path with transit optimum, while the augmented singleton with a pendant leaf is a three-spoke star with separated optima but no possible clean separation.

## Relation to Gallai's budget

Write $`n_i=|V(H_i)|`$, $`n=\sum_i n_i`$, and let $`o`$ count the odd $`n_i`$. Define the aggregate slack $`\sigma=\sum_i(\lceil n_i/2\rceil+1-a_i)`$. The exact ring formula gives
```math
p(G)-\lceil n/2\rceil=\lfloor o/2\rfloor+\delta-\sigma.
```
In particular, when every $`n_i`$ is even and every leaf-augmented piece is strictly smaller than a hypothetical minimum counterexample, the local Gallai bounds imply $`\sigma\ge0`$. A counterexample then has $`\sigma\le1`$ and no clean separated optimum or two separated optima on distinct pieces. If $`\sigma=1`$, every optimum in every piece must be transit, and clean separation is impossible even with one extra path per candidate piece. This is an exact obstruction rather than a claim that such forced-transit families cannot occur.

## Bridge trees

For comparison, cut any set of bridges of a connected graph. Augment each resulting piece by one virtual leaf at each cut incidence. If there are $`b`$ cut bridges, then
```math
p(G)=\sum_i p(H_i^+)-b.
```
The quotient is a tree, so every connector component of the full joins projects to a walk with distinct edges in that tree; it cannot revisit a piece or form a circuit. There is consequently no compatibility penalty. This also follows by iterating the [single-bridge identity](BRANCH-REPLACEMENT.md#exact-bridge-criterion). In a ring, the penalty is exactly what must be paid for the one quotient circuit.

## Adding an ear and subdivision length

Let # Exact path partition across a ring of edge cuts

This is a separator formula for [Gallai's path decomposition conjecture](README.md). It concerns cuts in **edges between disjoint vertex sets**, rather than the earlier gluing of two sides sharing two vertices.

Let $`H_1,\ldots,H_r`$ be disjoint connected graphs, $`r\ge2`$. Add one connector edge between consecutive pieces in a cyclic order, with two distinct connector edges for the case $`r=2`$. The resulting graph $`G`$ must be simple. Each piece has two connector incidences, which may be at the same vertex. Replace each of its incidences by an edge to its own new leaf to obtain $`H_i^+`$. In a path partition of this augmented piece, the two marked leaf edges have one of three types:

- **Transit:** both lie on one path.
- **Separated:** they lie on different paths, which may intersect in the piece.
- **Clean separated:** the two paths are vertex-disjoint.

Let $`a_i=p(H_i^+)`$, let $`s_i`$ be the least partition size subject to separation, and let $`g_i`$ be the least size subject to clean separation. If clean separation is impossible set $`g_i=+\infty`$. Then
```math
p(G)=\sum_i a_i-r+\delta,\qquad
\delta=\min\left\{\min_i(g_i-a_i),\
\min_{i\lt j}\big((s_i-a_i)+(s_j-a_j)\big)\right\}.
```
Here $`\delta\in\{0,1,2\}`$ and all three values occur.

## Composition proof

Cut all connector edges in a global path partition and give their two ends the corresponding virtual leaf edges in the local pieces. The original partition induces local partitions, including singleton virtual edges when an original path had no other edge at that end. Cutting one connector into two stubs adds precisely one to the sum of path counts. Conversely the full joins delete both stubs and connect the two local paths along the real edge. Valid full joins recover a graph path partition at a saving of exactly $`r`$.

The full joins are valid precisely when at least two pieces are separated or at least one piece is clean separated. To verify this, follow the sequence of connectors used by a joined component: it follows the cyclic order until it reaches a separated piece. With no separation, the connector component is a circuit and is not a path. With two or more separations, each such segment has distinct first and last pieces, visits each piece at most once, and is a simple path because the pieces are vertex-disjoint. With exactly one separation, the single connector path visits that piece twice, using both of its marked paths. It is simple if and only if those two local paths are vertex-disjoint. Removing a virtual leaf cannot remove a shared original vertex, even for a singleton stub. Paths in the local partitions not touching a stub are unaffected.

To minimize the path count, force either a clean separation in one piece or some separation in two pieces and take arbitrary minima in the others. This proves the displayed equality. Always $`s_i\le a_i+1`$ since splitting a transit path at any original vertex of the transit produces two marked paths at cost one. Thus the penalty is at most two. It is two exactly when all minimum partitions at every piece are transit and no piece admits clean separation at cost at most $`a_i+1`$. For sharpness, take a ring of three singleton pieces, i.e. a triangle, and attach zero, one or two pendant leaves at distinct vertices (the new leaf belongs to the same piece as its neighbor). The penalties are respectively two, one and zero: the augmented singleton is a two-edge path with transit optimum, while the augmented singleton with a pendant leaf is a three-spoke star with separated optima but no possible clean separation.

## Relation to Gallai's budget

Write $`n_i=|V(H_i)|`$, $`n=\sum_i n_i`$, and let $`o`$ count the odd $`n_i`$. Define the aggregate slack $`\sigma=\sum_i(\lceil n_i/2\rceil+1-a_i)`$. The exact ring formula gives
```math
p(G)-\lceil n/2\rceil=\lfloor o/2\rfloor+\delta-\sigma.
```
In particular, when every $`n_i`$ is even and every leaf-augmented piece is strictly smaller than a hypothetical minimum counterexample, the local Gallai bounds imply $`\sigma\ge0`$. A counterexample then has $`\sigma\le1`$ and no clean separated optimum or two separated optima on distinct pieces. If $`\sigma=1`$, every optimum in every piece must be transit, and clean separation is impossible even with one extra path per candidate piece. This is an exact obstruction rather than a claim that such forced-transit families cannot occur.

## Bridge trees

For comparison, cut any set of bridges of a connected graph. Augment each resulting piece by one virtual leaf at each cut incidence. If there are $`b`$ cut bridges, then
```math
p(G)=\sum_i p(H_i^+)-b.
```
The quotient is a tree, so every connector component of the full joins projects to a walk with distinct edges in that tree; it cannot revisit a piece or form a circuit. There is consequently no compatibility penalty. This also follows by iterating the [single-bridge identity](BRANCH-REPLACEMENT.md#exact-bridge-criterion). In a ring, the penalty is exactly what must be paid for the one quotient circuit.
H`$ be connected and choose distinct vertices # Exact path partition across a ring of edge cuts

This is a separator formula for [Gallai's path decomposition conjecture](README.md). It concerns cuts in **edges between disjoint vertex sets**, rather than the earlier gluing of two sides sharing two vertices.

Let $`H_1,\ldots,H_r`$ be disjoint connected graphs, $`r\ge2`$. Add one connector edge between consecutive pieces in a cyclic order, with two distinct connector edges for the case $`r=2`$. The resulting graph $`G`$ must be simple. Each piece has two connector incidences, which may be at the same vertex. Replace each of its incidences by an edge to its own new leaf to obtain $`H_i^+`$. In a path partition of this augmented piece, the two marked leaf edges have one of three types:

- **Transit:** both lie on one path.
- **Separated:** they lie on different paths, which may intersect in the piece.
- **Clean separated:** the two paths are vertex-disjoint.

Let $`a_i=p(H_i^+)`$, let $`s_i`$ be the least partition size subject to separation, and let $`g_i`$ be the least size subject to clean separation. If clean separation is impossible set $`g_i=+\infty`$. Then
```math
p(G)=\sum_i a_i-r+\delta,\qquad
\delta=\min\left\{\min_i(g_i-a_i),\
\min_{i\lt j}\big((s_i-a_i)+(s_j-a_j)\big)\right\}.
```
Here $`\delta\in\{0,1,2\}`$ and all three values occur.

## Composition proof

Cut all connector edges in a global path partition and give their two ends the corresponding virtual leaf edges in the local pieces. The original partition induces local partitions, including singleton virtual edges when an original path had no other edge at that end. Cutting one connector into two stubs adds precisely one to the sum of path counts. Conversely the full joins delete both stubs and connect the two local paths along the real edge. Valid full joins recover a graph path partition at a saving of exactly $`r`$.

The full joins are valid precisely when at least two pieces are separated or at least one piece is clean separated. To verify this, follow the sequence of connectors used by a joined component: it follows the cyclic order until it reaches a separated piece. With no separation, the connector component is a circuit and is not a path. With two or more separations, each such segment has distinct first and last pieces, visits each piece at most once, and is a simple path because the pieces are vertex-disjoint. With exactly one separation, the single connector path visits that piece twice, using both of its marked paths. It is simple if and only if those two local paths are vertex-disjoint. Removing a virtual leaf cannot remove a shared original vertex, even for a singleton stub. Paths in the local partitions not touching a stub are unaffected.

To minimize the path count, force either a clean separation in one piece or some separation in two pieces and take arbitrary minima in the others. This proves the displayed equality. Always $`s_i\le a_i+1`$ since splitting a transit path at any original vertex of the transit produces two marked paths at cost one. Thus the penalty is at most two. It is two exactly when all minimum partitions at every piece are transit and no piece admits clean separation at cost at most $`a_i+1`$. For sharpness, take a ring of three singleton pieces, i.e. a triangle, and attach zero, one or two pendant leaves at distinct vertices (the new leaf belongs to the same piece as its neighbor). The penalties are respectively two, one and zero: the augmented singleton is a two-edge path with transit optimum, while the augmented singleton with a pendant leaf is a three-spoke star with separated optima but no possible clean separation.

## Relation to Gallai's budget

Write $`n_i=|V(H_i)|`$, $`n=\sum_i n_i`$, and let $`o`$ count the odd $`n_i`$. Define the aggregate slack $`\sigma=\sum_i(\lceil n_i/2\rceil+1-a_i)`$. The exact ring formula gives
```math
p(G)-\lceil n/2\rceil=\lfloor o/2\rfloor+\delta-\sigma.
```
In particular, when every $`n_i`$ is even and every leaf-augmented piece is strictly smaller than a hypothetical minimum counterexample, the local Gallai bounds imply $`\sigma\ge0`$. A counterexample then has $`\sigma\le1`$ and no clean separated optimum or two separated optima on distinct pieces. If $`\sigma=1`$, every optimum in every piece must be transit, and clean separation is impossible even with one extra path per candidate piece. This is an exact obstruction rather than a claim that such forced-transit families cannot occur.

## Bridge trees

For comparison, cut any set of bridges of a connected graph. Augment each resulting piece by one virtual leaf at each cut incidence. If there are $`b`$ cut bridges, then
```math
p(G)=\sum_i p(H_i^+)-b.
```
The quotient is a tree, so every connector component of the full joins projects to a walk with distinct edges in that tree; it cannot revisit a piece or form a circuit. There is consequently no compatibility penalty. This also follows by iterating the [single-bridge identity](BRANCH-REPLACEMENT.md#exact-bridge-criterion). In a ring, the penalty is exactly what must be paid for the one quotient circuit.
u,v`$. Add a new # Exact path partition across a ring of edge cuts

This is a separator formula for [Gallai's path decomposition conjecture](README.md). It concerns cuts in **edges between disjoint vertex sets**, rather than the earlier gluing of two sides sharing two vertices.

Let $`H_1,\ldots,H_r`$ be disjoint connected graphs, $`r\ge2`$. Add one connector edge between consecutive pieces in a cyclic order, with two distinct connector edges for the case $`r=2`$. The resulting graph $`G`$ must be simple. Each piece has two connector incidences, which may be at the same vertex. Replace each of its incidences by an edge to its own new leaf to obtain $`H_i^+`$. In a path partition of this augmented piece, the two marked leaf edges have one of three types:

- **Transit:** both lie on one path.
- **Separated:** they lie on different paths, which may intersect in the piece.
- **Clean separated:** the two paths are vertex-disjoint.

Let $`a_i=p(H_i^+)`$, let $`s_i`$ be the least partition size subject to separation, and let $`g_i`$ be the least size subject to clean separation. If clean separation is impossible set $`g_i=+\infty`$. Then
```math
p(G)=\sum_i a_i-r+\delta,\qquad
\delta=\min\left\{\min_i(g_i-a_i),\
\min_{i\lt j}\big((s_i-a_i)+(s_j-a_j)\big)\right\}.
```
Here $`\delta\in\{0,1,2\}`$ and all three values occur.

## Composition proof

Cut all connector edges in a global path partition and give their two ends the corresponding virtual leaf edges in the local pieces. The original partition induces local partitions, including singleton virtual edges when an original path had no other edge at that end. Cutting one connector into two stubs adds precisely one to the sum of path counts. Conversely the full joins delete both stubs and connect the two local paths along the real edge. Valid full joins recover a graph path partition at a saving of exactly $`r`$.

The full joins are valid precisely when at least two pieces are separated or at least one piece is clean separated. To verify this, follow the sequence of connectors used by a joined component: it follows the cyclic order until it reaches a separated piece. With no separation, the connector component is a circuit and is not a path. With two or more separations, each such segment has distinct first and last pieces, visits each piece at most once, and is a simple path because the pieces are vertex-disjoint. With exactly one separation, the single connector path visits that piece twice, using both of its marked paths. It is simple if and only if those two local paths are vertex-disjoint. Removing a virtual leaf cannot remove a shared original vertex, even for a singleton stub. Paths in the local partitions not touching a stub are unaffected.

To minimize the path count, force either a clean separation in one piece or some separation in two pieces and take arbitrary minima in the others. This proves the displayed equality. Always $`s_i\le a_i+1`$ since splitting a transit path at any original vertex of the transit produces two marked paths at cost one. Thus the penalty is at most two. It is two exactly when all minimum partitions at every piece are transit and no piece admits clean separation at cost at most $`a_i+1`$. For sharpness, take a ring of three singleton pieces, i.e. a triangle, and attach zero, one or two pendant leaves at distinct vertices (the new leaf belongs to the same piece as its neighbor). The penalties are respectively two, one and zero: the augmented singleton is a two-edge path with transit optimum, while the augmented singleton with a pendant leaf is a three-spoke star with separated optima but no possible clean separation.

## Relation to Gallai's budget

Write $`n_i=|V(H_i)|`$, $`n=\sum_i n_i`$, and let $`o`$ count the odd $`n_i`$. Define the aggregate slack $`\sigma=\sum_i(\lceil n_i/2\rceil+1-a_i)`$. The exact ring formula gives
```math
p(G)-\lceil n/2\rceil=\lfloor o/2\rfloor+\delta-\sigma.
```
In particular, when every $`n_i`$ is even and every leaf-augmented piece is strictly smaller than a hypothetical minimum counterexample, the local Gallai bounds imply $`\sigma\ge0`$. A counterexample then has $`\sigma\le1`$ and no clean separated optimum or two separated optima on distinct pieces. If $`\sigma=1`$, every optimum in every piece must be transit, and clean separation is impossible even with one extra path per candidate piece. This is an exact obstruction rather than a claim that such forced-transit families cannot occur.

## Bridge trees

For comparison, cut any set of bridges of a connected graph. Augment each resulting piece by one virtual leaf at each cut incidence. If there are $`b`$ cut bridges, then
```math
p(G)=\sum_i p(H_i^+)-b.
```
The quotient is a tree, so every connector component of the full joins projects to a walk with distinct edges in that tree; it cannot revisit a piece or form a circuit. There is consequently no compatibility penalty. This also follows by iterating the [single-bridge identity](BRANCH-REPLACEMENT.md#exact-bridge-criterion). In a ring, the penalty is exactly what must be paid for the one quotient circuit.
u`$–# Exact path partition across a ring of edge cuts

This is a separator formula for [Gallai's path decomposition conjecture](README.md). It concerns cuts in **edges between disjoint vertex sets**, rather than the earlier gluing of two sides sharing two vertices.

Let $`H_1,\ldots,H_r`$ be disjoint connected graphs, $`r\ge2`$. Add one connector edge between consecutive pieces in a cyclic order, with two distinct connector edges for the case $`r=2`$. The resulting graph $`G`$ must be simple. Each piece has two connector incidences, which may be at the same vertex. Replace each of its incidences by an edge to its own new leaf to obtain $`H_i^+`$. In a path partition of this augmented piece, the two marked leaf edges have one of three types:

- **Transit:** both lie on one path.
- **Separated:** they lie on different paths, which may intersect in the piece.
- **Clean separated:** the two paths are vertex-disjoint.

Let $`a_i=p(H_i^+)`$, let $`s_i`$ be the least partition size subject to separation, and let $`g_i`$ be the least size subject to clean separation. If clean separation is impossible set $`g_i=+\infty`$. Then
```math
p(G)=\sum_i a_i-r+\delta,\qquad
\delta=\min\left\{\min_i(g_i-a_i),\
\min_{i\lt j}\big((s_i-a_i)+(s_j-a_j)\big)\right\}.
```
Here $`\delta\in\{0,1,2\}`$ and all three values occur.

## Composition proof

Cut all connector edges in a global path partition and give their two ends the corresponding virtual leaf edges in the local pieces. The original partition induces local partitions, including singleton virtual edges when an original path had no other edge at that end. Cutting one connector into two stubs adds precisely one to the sum of path counts. Conversely the full joins delete both stubs and connect the two local paths along the real edge. Valid full joins recover a graph path partition at a saving of exactly $`r`$.

The full joins are valid precisely when at least two pieces are separated or at least one piece is clean separated. To verify this, follow the sequence of connectors used by a joined component: it follows the cyclic order until it reaches a separated piece. With no separation, the connector component is a circuit and is not a path. With two or more separations, each such segment has distinct first and last pieces, visits each piece at most once, and is a simple path because the pieces are vertex-disjoint. With exactly one separation, the single connector path visits that piece twice, using both of its marked paths. It is simple if and only if those two local paths are vertex-disjoint. Removing a virtual leaf cannot remove a shared original vertex, even for a singleton stub. Paths in the local partitions not touching a stub are unaffected.

To minimize the path count, force either a clean separation in one piece or some separation in two pieces and take arbitrary minima in the others. This proves the displayed equality. Always $`s_i\le a_i+1`$ since splitting a transit path at any original vertex of the transit produces two marked paths at cost one. Thus the penalty is at most two. It is two exactly when all minimum partitions at every piece are transit and no piece admits clean separation at cost at most $`a_i+1`$. For sharpness, take a ring of three singleton pieces, i.e. a triangle, and attach zero, one or two pendant leaves at distinct vertices (the new leaf belongs to the same piece as its neighbor). The penalties are respectively two, one and zero: the augmented singleton is a two-edge path with transit optimum, while the augmented singleton with a pendant leaf is a three-spoke star with separated optima but no possible clean separation.

## Relation to Gallai's budget

Write $`n_i=|V(H_i)|`$, $`n=\sum_i n_i`$, and let $`o`$ count the odd $`n_i`$. Define the aggregate slack $`\sigma=\sum_i(\lceil n_i/2\rceil+1-a_i)`$. The exact ring formula gives
```math
p(G)-\lceil n/2\rceil=\lfloor o/2\rfloor+\delta-\sigma.
```
In particular, when every $`n_i`$ is even and every leaf-augmented piece is strictly smaller than a hypothetical minimum counterexample, the local Gallai bounds imply $`\sigma\ge0`$. A counterexample then has $`\sigma\le1`$ and no clean separated optimum or two separated optima on distinct pieces. If $`\sigma=1`$, every optimum in every piece must be transit, and clean separation is impossible even with one extra path per candidate piece. This is an exact obstruction rather than a claim that such forced-transit families cannot occur.

## Bridge trees

For comparison, cut any set of bridges of a connected graph. Augment each resulting piece by one virtual leaf at each cut incidence. If there are $`b`$ cut bridges, then
```math
p(G)=\sum_i p(H_i^+)-b.
```
The quotient is a tree, so every connector component of the full joins projects to a walk with distinct edges in that tree; it cannot revisit a piece or form a circuit. There is consequently no compatibility penalty. This also follows by iterating the [single-bridge identity](BRANCH-REPLACEMENT.md#exact-bridge-criterion). In a ring, the penalty is exactly what must be paid for the one quotient circuit.
v`$ ear of length # Exact path partition across a ring of edge cuts

This is a separator formula for [Gallai's path decomposition conjecture](README.md). It concerns cuts in **edges between disjoint vertex sets**, rather than the earlier gluing of two sides sharing two vertices.

Let $`H_1,\ldots,H_r`$ be disjoint connected graphs, $`r\ge2`$. Add one connector edge between consecutive pieces in a cyclic order, with two distinct connector edges for the case $`r=2`$. The resulting graph $`G`$ must be simple. Each piece has two connector incidences, which may be at the same vertex. Replace each of its incidences by an edge to its own new leaf to obtain $`H_i^+`$. In a path partition of this augmented piece, the two marked leaf edges have one of three types:

- **Transit:** both lie on one path.
- **Separated:** they lie on different paths, which may intersect in the piece.
- **Clean separated:** the two paths are vertex-disjoint.

Let $`a_i=p(H_i^+)`$, let $`s_i`$ be the least partition size subject to separation, and let $`g_i`$ be the least size subject to clean separation. If clean separation is impossible set $`g_i=+\infty`$. Then
```math
p(G)=\sum_i a_i-r+\delta,\qquad
\delta=\min\left\{\min_i(g_i-a_i),\
\min_{i\lt j}\big((s_i-a_i)+(s_j-a_j)\big)\right\}.
```
Here $`\delta\in\{0,1,2\}`$ and all three values occur.

## Composition proof

Cut all connector edges in a global path partition and give their two ends the corresponding virtual leaf edges in the local pieces. The original partition induces local partitions, including singleton virtual edges when an original path had no other edge at that end. Cutting one connector into two stubs adds precisely one to the sum of path counts. Conversely the full joins delete both stubs and connect the two local paths along the real edge. Valid full joins recover a graph path partition at a saving of exactly $`r`$.

The full joins are valid precisely when at least two pieces are separated or at least one piece is clean separated. To verify this, follow the sequence of connectors used by a joined component: it follows the cyclic order until it reaches a separated piece. With no separation, the connector component is a circuit and is not a path. With two or more separations, each such segment has distinct first and last pieces, visits each piece at most once, and is a simple path because the pieces are vertex-disjoint. With exactly one separation, the single connector path visits that piece twice, using both of its marked paths. It is simple if and only if those two local paths are vertex-disjoint. Removing a virtual leaf cannot remove a shared original vertex, even for a singleton stub. Paths in the local partitions not touching a stub are unaffected.

To minimize the path count, force either a clean separation in one piece or some separation in two pieces and take arbitrary minima in the others. This proves the displayed equality. Always $`s_i\le a_i+1`$ since splitting a transit path at any original vertex of the transit produces two marked paths at cost one. Thus the penalty is at most two. It is two exactly when all minimum partitions at every piece are transit and no piece admits clean separation at cost at most $`a_i+1`$. For sharpness, take a ring of three singleton pieces, i.e. a triangle, and attach zero, one or two pendant leaves at distinct vertices (the new leaf belongs to the same piece as its neighbor). The penalties are respectively two, one and zero: the augmented singleton is a two-edge path with transit optimum, while the augmented singleton with a pendant leaf is a three-spoke star with separated optima but no possible clean separation.

## Relation to Gallai's budget

Write $`n_i=|V(H_i)|`$, $`n=\sum_i n_i`$, and let $`o`$ count the odd $`n_i`$. Define the aggregate slack $`\sigma=\sum_i(\lceil n_i/2\rceil+1-a_i)`$. The exact ring formula gives
```math
p(G)-\lceil n/2\rceil=\lfloor o/2\rfloor+\delta-\sigma.
```
In particular, when every $`n_i`$ is even and every leaf-augmented piece is strictly smaller than a hypothetical minimum counterexample, the local Gallai bounds imply $`\sigma\ge0`$. A counterexample then has $`\sigma\le1`$ and no clean separated optimum or two separated optima on distinct pieces. If $`\sigma=1`$, every optimum in every piece must be transit, and clean separation is impossible even with one extra path per candidate piece. This is an exact obstruction rather than a claim that such forced-transit families cannot occur.

## Bridge trees

For comparison, cut any set of bridges of a connected graph. Augment each resulting piece by one virtual leaf at each cut incidence. If there are $`b`$ cut bridges, then
```math
p(G)=\sum_i p(H_i^+)-b.
```
The quotient is a tree, so every connector component of the full joins projects to a walk with distinct edges in that tree; it cannot revisit a piece or form a circuit. There is consequently no compatibility penalty. This also follows by iterating the [single-bridge identity](BRANCH-REPLACEMENT.md#exact-bridge-criterion). In a ring, the penalty is exactly what must be paid for the one quotient circuit.
L\ge2`$, with fresh internal vertices. Compute # Exact path partition across a ring of edge cuts

This is a separator formula for [Gallai's path decomposition conjecture](README.md). It concerns cuts in **edges between disjoint vertex sets**, rather than the earlier gluing of two sides sharing two vertices.

Let $`H_1,\ldots,H_r`$ be disjoint connected graphs, $`r\ge2`$. Add one connector edge between consecutive pieces in a cyclic order, with two distinct connector edges for the case $`r=2`$. The resulting graph $`G`$ must be simple. Each piece has two connector incidences, which may be at the same vertex. Replace each of its incidences by an edge to its own new leaf to obtain $`H_i^+`$. In a path partition of this augmented piece, the two marked leaf edges have one of three types:

- **Transit:** both lie on one path.
- **Separated:** they lie on different paths, which may intersect in the piece.
- **Clean separated:** the two paths are vertex-disjoint.

Let $`a_i=p(H_i^+)`$, let $`s_i`$ be the least partition size subject to separation, and let $`g_i`$ be the least size subject to clean separation. If clean separation is impossible set $`g_i=+\infty`$. Then
```math
p(G)=\sum_i a_i-r+\delta,\qquad
\delta=\min\left\{\min_i(g_i-a_i),\
\min_{i\lt j}\big((s_i-a_i)+(s_j-a_j)\big)\right\}.
```
Here $`\delta\in\{0,1,2\}`$ and all three values occur.

## Composition proof

Cut all connector edges in a global path partition and give their two ends the corresponding virtual leaf edges in the local pieces. The original partition induces local partitions, including singleton virtual edges when an original path had no other edge at that end. Cutting one connector into two stubs adds precisely one to the sum of path counts. Conversely the full joins delete both stubs and connect the two local paths along the real edge. Valid full joins recover a graph path partition at a saving of exactly $`r`$.

The full joins are valid precisely when at least two pieces are separated or at least one piece is clean separated. To verify this, follow the sequence of connectors used by a joined component: it follows the cyclic order until it reaches a separated piece. With no separation, the connector component is a circuit and is not a path. With two or more separations, each such segment has distinct first and last pieces, visits each piece at most once, and is a simple path because the pieces are vertex-disjoint. With exactly one separation, the single connector path visits that piece twice, using both of its marked paths. It is simple if and only if those two local paths are vertex-disjoint. Removing a virtual leaf cannot remove a shared original vertex, even for a singleton stub. Paths in the local partitions not touching a stub are unaffected.

To minimize the path count, force either a clean separation in one piece or some separation in two pieces and take arbitrary minima in the others. This proves the displayed equality. Always $`s_i\le a_i+1`$ since splitting a transit path at any original vertex of the transit produces two marked paths at cost one. Thus the penalty is at most two. It is two exactly when all minimum partitions at every piece are transit and no piece admits clean separation at cost at most $`a_i+1`$. For sharpness, take a ring of three singleton pieces, i.e. a triangle, and attach zero, one or two pendant leaves at distinct vertices (the new leaf belongs to the same piece as its neighbor). The penalties are respectively two, one and zero: the augmented singleton is a two-edge path with transit optimum, while the augmented singleton with a pendant leaf is a three-spoke star with separated optima but no possible clean separation.

## Relation to Gallai's budget

Write $`n_i=|V(H_i)|`$, $`n=\sum_i n_i`$, and let $`o`$ count the odd $`n_i`$. Define the aggregate slack $`\sigma=\sum_i(\lceil n_i/2\rceil+1-a_i)`$. The exact ring formula gives
```math
p(G)-\lceil n/2\rceil=\lfloor o/2\rfloor+\delta-\sigma.
```
In particular, when every $`n_i`$ is even and every leaf-augmented piece is strictly smaller than a hypothetical minimum counterexample, the local Gallai bounds imply $`\sigma\ge0`$. A counterexample then has $`\sigma\le1`$ and no clean separated optimum or two separated optima on distinct pieces. If $`\sigma=1`$, every optimum in every piece must be transit, and clean separation is impossible even with one extra path per candidate piece. This is an exact obstruction rather than a claim that such forced-transit families cannot occur.

## Bridge trees

For comparison, cut any set of bridges of a connected graph. Augment each resulting piece by one virtual leaf at each cut incidence. If there are $`b`$ cut bridges, then
```math
p(G)=\sum_i p(H_i^+)-b.
```
The quotient is a tree, so every connector component of the full joins projects to a walk with distinct edges in that tree; it cannot revisit a piece or form a circuit. There is consequently no compatibility penalty. This also follows by iterating the [single-bridge identity](BRANCH-REPLACEMENT.md#exact-bridge-criterion). In a ring, the penalty is exactly what must be paid for the one quotient circuit.
s,g`$ for # Exact path partition across a ring of edge cuts

This is a separator formula for [Gallai's path decomposition conjecture](README.md). It concerns cuts in **edges between disjoint vertex sets**, rather than the earlier gluing of two sides sharing two vertices.

Let $`H_1,\ldots,H_r`$ be disjoint connected graphs, $`r\ge2`$. Add one connector edge between consecutive pieces in a cyclic order, with two distinct connector edges for the case $`r=2`$. The resulting graph $`G`$ must be simple. Each piece has two connector incidences, which may be at the same vertex. Replace each of its incidences by an edge to its own new leaf to obtain $`H_i^+`$. In a path partition of this augmented piece, the two marked leaf edges have one of three types:

- **Transit:** both lie on one path.
- **Separated:** they lie on different paths, which may intersect in the piece.
- **Clean separated:** the two paths are vertex-disjoint.

Let $`a_i=p(H_i^+)`$, let $`s_i`$ be the least partition size subject to separation, and let $`g_i`$ be the least size subject to clean separation. If clean separation is impossible set $`g_i=+\infty`$. Then
```math
p(G)=\sum_i a_i-r+\delta,\qquad
\delta=\min\left\{\min_i(g_i-a_i),\
\min_{i\lt j}\big((s_i-a_i)+(s_j-a_j)\big)\right\}.
```
Here $`\delta\in\{0,1,2\}`$ and all three values occur.

## Composition proof

Cut all connector edges in a global path partition and give their two ends the corresponding virtual leaf edges in the local pieces. The original partition induces local partitions, including singleton virtual edges when an original path had no other edge at that end. Cutting one connector into two stubs adds precisely one to the sum of path counts. Conversely the full joins delete both stubs and connect the two local paths along the real edge. Valid full joins recover a graph path partition at a saving of exactly $`r`$.

The full joins are valid precisely when at least two pieces are separated or at least one piece is clean separated. To verify this, follow the sequence of connectors used by a joined component: it follows the cyclic order until it reaches a separated piece. With no separation, the connector component is a circuit and is not a path. With two or more separations, each such segment has distinct first and last pieces, visits each piece at most once, and is a simple path because the pieces are vertex-disjoint. With exactly one separation, the single connector path visits that piece twice, using both of its marked paths. It is simple if and only if those two local paths are vertex-disjoint. Removing a virtual leaf cannot remove a shared original vertex, even for a singleton stub. Paths in the local partitions not touching a stub are unaffected.

To minimize the path count, force either a clean separation in one piece or some separation in two pieces and take arbitrary minima in the others. This proves the displayed equality. Always $`s_i\le a_i+1`$ since splitting a transit path at any original vertex of the transit produces two marked paths at cost one. Thus the penalty is at most two. It is two exactly when all minimum partitions at every piece are transit and no piece admits clean separation at cost at most $`a_i+1`$. For sharpness, take a ring of three singleton pieces, i.e. a triangle, and attach zero, one or two pendant leaves at distinct vertices (the new leaf belongs to the same piece as its neighbor). The penalties are respectively two, one and zero: the augmented singleton is a two-edge path with transit optimum, while the augmented singleton with a pendant leaf is a three-spoke star with separated optima but no possible clean separation.

## Relation to Gallai's budget

Write $`n_i=|V(H_i)|`$, $`n=\sum_i n_i`$, and let $`o`$ count the odd $`n_i`$. Define the aggregate slack $`\sigma=\sum_i(\lceil n_i/2\rceil+1-a_i)`$. The exact ring formula gives
```math
p(G)-\lceil n/2\rceil=\lfloor o/2\rfloor+\delta-\sigma.
```
In particular, when every $`n_i`$ is even and every leaf-augmented piece is strictly smaller than a hypothetical minimum counterexample, the local Gallai bounds imply $`\sigma\ge0`$. A counterexample then has $`\sigma\le1`$ and no clean separated optimum or two separated optima on distinct pieces. If $`\sigma=1`$, every optimum in every piece must be transit, and clean separation is impossible even with one extra path per candidate piece. This is an exact obstruction rather than a claim that such forced-transit families cannot occur.

## Bridge trees

For comparison, cut any set of bridges of a connected graph. Augment each resulting piece by one virtual leaf at each cut incidence. If there are $`b`$ cut bridges, then
```math
p(G)=\sum_i p(H_i^+)-b.
```
The quotient is a tree, so every connector component of the full joins projects to a walk with distinct edges in that tree; it cannot revisit a piece or form a circuit. There is consequently no compatibility penalty. This also follows by iterating the [single-bridge identity](BRANCH-REPLACEMENT.md#exact-bridge-criterion). In a ring, the penalty is exactly what must be paid for the one quotient circuit.
H`$ augmented with one marked leaf at each of # Exact path partition across a ring of edge cuts

This is a separator formula for [Gallai's path decomposition conjecture](README.md). It concerns cuts in **edges between disjoint vertex sets**, rather than the earlier gluing of two sides sharing two vertices.

Let $`H_1,\ldots,H_r`$ be disjoint connected graphs, $`r\ge2`$. Add one connector edge between consecutive pieces in a cyclic order, with two distinct connector edges for the case $`r=2`$. The resulting graph $`G`$ must be simple. Each piece has two connector incidences, which may be at the same vertex. Replace each of its incidences by an edge to its own new leaf to obtain $`H_i^+`$. In a path partition of this augmented piece, the two marked leaf edges have one of three types:

- **Transit:** both lie on one path.
- **Separated:** they lie on different paths, which may intersect in the piece.
- **Clean separated:** the two paths are vertex-disjoint.

Let $`a_i=p(H_i^+)`$, let $`s_i`$ be the least partition size subject to separation, and let $`g_i`$ be the least size subject to clean separation. If clean separation is impossible set $`g_i=+\infty`$. Then
```math
p(G)=\sum_i a_i-r+\delta,\qquad
\delta=\min\left\{\min_i(g_i-a_i),\
\min_{i\lt j}\big((s_i-a_i)+(s_j-a_j)\big)\right\}.
```
Here $`\delta\in\{0,1,2\}`$ and all three values occur.

## Composition proof

Cut all connector edges in a global path partition and give their two ends the corresponding virtual leaf edges in the local pieces. The original partition induces local partitions, including singleton virtual edges when an original path had no other edge at that end. Cutting one connector into two stubs adds precisely one to the sum of path counts. Conversely the full joins delete both stubs and connect the two local paths along the real edge. Valid full joins recover a graph path partition at a saving of exactly $`r`$.

The full joins are valid precisely when at least two pieces are separated or at least one piece is clean separated. To verify this, follow the sequence of connectors used by a joined component: it follows the cyclic order until it reaches a separated piece. With no separation, the connector component is a circuit and is not a path. With two or more separations, each such segment has distinct first and last pieces, visits each piece at most once, and is a simple path because the pieces are vertex-disjoint. With exactly one separation, the single connector path visits that piece twice, using both of its marked paths. It is simple if and only if those two local paths are vertex-disjoint. Removing a virtual leaf cannot remove a shared original vertex, even for a singleton stub. Paths in the local partitions not touching a stub are unaffected.

To minimize the path count, force either a clean separation in one piece or some separation in two pieces and take arbitrary minima in the others. This proves the displayed equality. Always $`s_i\le a_i+1`$ since splitting a transit path at any original vertex of the transit produces two marked paths at cost one. Thus the penalty is at most two. It is two exactly when all minimum partitions at every piece are transit and no piece admits clean separation at cost at most $`a_i+1`$. For sharpness, take a ring of three singleton pieces, i.e. a triangle, and attach zero, one or two pendant leaves at distinct vertices (the new leaf belongs to the same piece as its neighbor). The penalties are respectively two, one and zero: the augmented singleton is a two-edge path with transit optimum, while the augmented singleton with a pendant leaf is a three-spoke star with separated optima but no possible clean separation.

## Relation to Gallai's budget

Write $`n_i=|V(H_i)|`$, $`n=\sum_i n_i`$, and let $`o`$ count the odd $`n_i`$. Define the aggregate slack $`\sigma=\sum_i(\lceil n_i/2\rceil+1-a_i)`$. The exact ring formula gives
```math
p(G)-\lceil n/2\rceil=\lfloor o/2\rfloor+\delta-\sigma.
```
In particular, when every $`n_i`$ is even and every leaf-augmented piece is strictly smaller than a hypothetical minimum counterexample, the local Gallai bounds imply $`\sigma\ge0`$. A counterexample then has $`\sigma\le1`$ and no clean separated optimum or two separated optima on distinct pieces. If $`\sigma=1`$, every optimum in every piece must be transit, and clean separation is impossible even with one extra path per candidate piece. This is an exact obstruction rather than a claim that such forced-transit families cannot occur.

## Bridge trees

For comparison, cut any set of bridges of a connected graph. Augment each resulting piece by one virtual leaf at each cut incidence. If there are $`b`$ cut bridges, then
```math
p(G)=\sum_i p(H_i^+)-b.
```
The quotient is a tree, so every connector component of the full joins projects to a walk with distinct edges in that tree; it cannot revisit a piece or form a circuit. There is consequently no compatibility penalty. This also follows by iterating the [single-bridge identity](BRANCH-REPLACEMENT.md#exact-bridge-criterion). In a ring, the penalty is exactly what must be paid for the one quotient circuit.
u,v`$. Then
```math
p(H+\text{ear of length }L)=\min\{s,g-1\}.
```
Indeed the ear interiors are # Exact path partition across a ring of edge cuts

This is a separator formula for [Gallai's path decomposition conjecture](README.md). It concerns cuts in **edges between disjoint vertex sets**, rather than the earlier gluing of two sides sharing two vertices.

Let $`H_1,\ldots,H_r`$ be disjoint connected graphs, $`r\ge2`$. Add one connector edge between consecutive pieces in a cyclic order, with two distinct connector edges for the case $`r=2`$. The resulting graph $`G`$ must be simple. Each piece has two connector incidences, which may be at the same vertex. Replace each of its incidences by an edge to its own new leaf to obtain $`H_i^+`$. In a path partition of this augmented piece, the two marked leaf edges have one of three types:

- **Transit:** both lie on one path.
- **Separated:** they lie on different paths, which may intersect in the piece.
- **Clean separated:** the two paths are vertex-disjoint.

Let $`a_i=p(H_i^+)`$, let $`s_i`$ be the least partition size subject to separation, and let $`g_i`$ be the least size subject to clean separation. If clean separation is impossible set $`g_i=+\infty`$. Then
```math
p(G)=\sum_i a_i-r+\delta,\qquad
\delta=\min\left\{\min_i(g_i-a_i),\
\min_{i\lt j}\big((s_i-a_i)+(s_j-a_j)\big)\right\}.
```
Here $`\delta\in\{0,1,2\}`$ and all three values occur.

## Composition proof

Cut all connector edges in a global path partition and give their two ends the corresponding virtual leaf edges in the local pieces. The original partition induces local partitions, including singleton virtual edges when an original path had no other edge at that end. Cutting one connector into two stubs adds precisely one to the sum of path counts. Conversely the full joins delete both stubs and connect the two local paths along the real edge. Valid full joins recover a graph path partition at a saving of exactly $`r`$.

The full joins are valid precisely when at least two pieces are separated or at least one piece is clean separated. To verify this, follow the sequence of connectors used by a joined component: it follows the cyclic order until it reaches a separated piece. With no separation, the connector component is a circuit and is not a path. With two or more separations, each such segment has distinct first and last pieces, visits each piece at most once, and is a simple path because the pieces are vertex-disjoint. With exactly one separation, the single connector path visits that piece twice, using both of its marked paths. It is simple if and only if those two local paths are vertex-disjoint. Removing a virtual leaf cannot remove a shared original vertex, even for a singleton stub. Paths in the local partitions not touching a stub are unaffected.

To minimize the path count, force either a clean separation in one piece or some separation in two pieces and take arbitrary minima in the others. This proves the displayed equality. Always $`s_i\le a_i+1`$ since splitting a transit path at any original vertex of the transit produces two marked paths at cost one. Thus the penalty is at most two. It is two exactly when all minimum partitions at every piece are transit and no piece admits clean separation at cost at most $`a_i+1`$. For sharpness, take a ring of three singleton pieces, i.e. a triangle, and attach zero, one or two pendant leaves at distinct vertices (the new leaf belongs to the same piece as its neighbor). The penalties are respectively two, one and zero: the augmented singleton is a two-edge path with transit optimum, while the augmented singleton with a pendant leaf is a three-spoke star with separated optima but no possible clean separation.

## Relation to Gallai's budget

Write $`n_i=|V(H_i)|`$, $`n=\sum_i n_i`$, and let $`o`$ count the odd $`n_i`$. Define the aggregate slack $`\sigma=\sum_i(\lceil n_i/2\rceil+1-a_i)`$. The exact ring formula gives
```math
p(G)-\lceil n/2\rceil=\lfloor o/2\rfloor+\delta-\sigma.
```
In particular, when every $`n_i`$ is even and every leaf-augmented piece is strictly smaller than a hypothetical minimum counterexample, the local Gallai bounds imply $`\sigma\ge0`$. A counterexample then has $`\sigma\le1`$ and no clean separated optimum or two separated optima on distinct pieces. If $`\sigma=1`$, every optimum in every piece must be transit, and clean separation is impossible even with one extra path per candidate piece. This is an exact obstruction rather than a claim that such forced-transit families cannot occur.

## Bridge trees

For comparison, cut any set of bridges of a connected graph. Augment each resulting piece by one virtual leaf at each cut incidence. If there are $`b`$ cut bridges, then
```math
p(G)=\sum_i p(H_i^+)-b.
```
The quotient is a tree, so every connector component of the full joins projects to a walk with distinct edges in that tree; it cannot revisit a piece or form a circuit. There is consequently no compatibility penalty. This also follows by iterating the [single-bridge identity](BRANCH-REPLACEMENT.md#exact-bridge-criterion). In a ring, the penalty is exactly what must be paid for the one quotient circuit.
L-1`$ additional singleton pieces in a ring. Each has arbitrary cost one, separated cost two, and infinite clean cost. In the ring formula the minimum is the lesser of clean separation at # Exact path partition across a ring of edge cuts

This is a separator formula for [Gallai's path decomposition conjecture](README.md). It concerns cuts in **edges between disjoint vertex sets**, rather than the earlier gluing of two sides sharing two vertices.

Let $`H_1,\ldots,H_r`$ be disjoint connected graphs, $`r\ge2`$. Add one connector edge between consecutive pieces in a cyclic order, with two distinct connector edges for the case $`r=2`$. The resulting graph $`G`$ must be simple. Each piece has two connector incidences, which may be at the same vertex. Replace each of its incidences by an edge to its own new leaf to obtain $`H_i^+`$. In a path partition of this augmented piece, the two marked leaf edges have one of three types:

- **Transit:** both lie on one path.
- **Separated:** they lie on different paths, which may intersect in the piece.
- **Clean separated:** the two paths are vertex-disjoint.

Let $`a_i=p(H_i^+)`$, let $`s_i`$ be the least partition size subject to separation, and let $`g_i`$ be the least size subject to clean separation. If clean separation is impossible set $`g_i=+\infty`$. Then
```math
p(G)=\sum_i a_i-r+\delta,\qquad
\delta=\min\left\{\min_i(g_i-a_i),\
\min_{i\lt j}\big((s_i-a_i)+(s_j-a_j)\big)\right\}.
```
Here $`\delta\in\{0,1,2\}`$ and all three values occur.

## Composition proof

Cut all connector edges in a global path partition and give their two ends the corresponding virtual leaf edges in the local pieces. The original partition induces local partitions, including singleton virtual edges when an original path had no other edge at that end. Cutting one connector into two stubs adds precisely one to the sum of path counts. Conversely the full joins delete both stubs and connect the two local paths along the real edge. Valid full joins recover a graph path partition at a saving of exactly $`r`$.

The full joins are valid precisely when at least two pieces are separated or at least one piece is clean separated. To verify this, follow the sequence of connectors used by a joined component: it follows the cyclic order until it reaches a separated piece. With no separation, the connector component is a circuit and is not a path. With two or more separations, each such segment has distinct first and last pieces, visits each piece at most once, and is a simple path because the pieces are vertex-disjoint. With exactly one separation, the single connector path visits that piece twice, using both of its marked paths. It is simple if and only if those two local paths are vertex-disjoint. Removing a virtual leaf cannot remove a shared original vertex, even for a singleton stub. Paths in the local partitions not touching a stub are unaffected.

To minimize the path count, force either a clean separation in one piece or some separation in two pieces and take arbitrary minima in the others. This proves the displayed equality. Always $`s_i\le a_i+1`$ since splitting a transit path at any original vertex of the transit produces two marked paths at cost one. Thus the penalty is at most two. It is two exactly when all minimum partitions at every piece are transit and no piece admits clean separation at cost at most $`a_i+1`$. For sharpness, take a ring of three singleton pieces, i.e. a triangle, and attach zero, one or two pendant leaves at distinct vertices (the new leaf belongs to the same piece as its neighbor). The penalties are respectively two, one and zero: the augmented singleton is a two-edge path with transit optimum, while the augmented singleton with a pendant leaf is a three-spoke star with separated optima but no possible clean separation.

## Relation to Gallai's budget

Write $`n_i=|V(H_i)|`$, $`n=\sum_i n_i`$, and let $`o`$ count the odd $`n_i`$. Define the aggregate slack $`\sigma=\sum_i(\lceil n_i/2\rceil+1-a_i)`$. The exact ring formula gives
```math
p(G)-\lceil n/2\rceil=\lfloor o/2\rfloor+\delta-\sigma.
```
In particular, when every $`n_i`$ is even and every leaf-augmented piece is strictly smaller than a hypothetical minimum counterexample, the local Gallai bounds imply $`\sigma\ge0`$. A counterexample then has $`\sigma\le1`$ and no clean separated optimum or two separated optima on distinct pieces. If $`\sigma=1`$, every optimum in every piece must be transit, and clean separation is impossible even with one extra path per candidate piece. This is an exact obstruction rather than a claim that such forced-transit families cannot occur.

## Bridge trees

For comparison, cut any set of bridges of a connected graph. Augment each resulting piece by one virtual leaf at each cut incidence. If there are $`b`$ cut bridges, then
```math
p(G)=\sum_i p(H_i^+)-b.
```
The quotient is a tree, so every connector component of the full joins projects to a walk with distinct edges in that tree; it cannot revisit a piece or form a circuit. There is consequently no compatibility penalty. This also follows by iterating the [single-bridge identity](BRANCH-REPLACEMENT.md#exact-bridge-criterion). In a ring, the penalty is exactly what must be paid for the one quotient circuit.
H`$ or separation at # Exact path partition across a ring of edge cuts

This is a separator formula for [Gallai's path decomposition conjecture](README.md). It concerns cuts in **edges between disjoint vertex sets**, rather than the earlier gluing of two sides sharing two vertices.

Let $`H_1,\ldots,H_r`$ be disjoint connected graphs, $`r\ge2`$. Add one connector edge between consecutive pieces in a cyclic order, with two distinct connector edges for the case $`r=2`$. The resulting graph $`G`$ must be simple. Each piece has two connector incidences, which may be at the same vertex. Replace each of its incidences by an edge to its own new leaf to obtain $`H_i^+`$. In a path partition of this augmented piece, the two marked leaf edges have one of three types:

- **Transit:** both lie on one path.
- **Separated:** they lie on different paths, which may intersect in the piece.
- **Clean separated:** the two paths are vertex-disjoint.

Let $`a_i=p(H_i^+)`$, let $`s_i`$ be the least partition size subject to separation, and let $`g_i`$ be the least size subject to clean separation. If clean separation is impossible set $`g_i=+\infty`$. Then
```math
p(G)=\sum_i a_i-r+\delta,\qquad
\delta=\min\left\{\min_i(g_i-a_i),\
\min_{i\lt j}\big((s_i-a_i)+(s_j-a_j)\big)\right\}.
```
Here $`\delta\in\{0,1,2\}`$ and all three values occur.

## Composition proof

Cut all connector edges in a global path partition and give their two ends the corresponding virtual leaf edges in the local pieces. The original partition induces local partitions, including singleton virtual edges when an original path had no other edge at that end. Cutting one connector into two stubs adds precisely one to the sum of path counts. Conversely the full joins delete both stubs and connect the two local paths along the real edge. Valid full joins recover a graph path partition at a saving of exactly $`r`$.

The full joins are valid precisely when at least two pieces are separated or at least one piece is clean separated. To verify this, follow the sequence of connectors used by a joined component: it follows the cyclic order until it reaches a separated piece. With no separation, the connector component is a circuit and is not a path. With two or more separations, each such segment has distinct first and last pieces, visits each piece at most once, and is a simple path because the pieces are vertex-disjoint. With exactly one separation, the single connector path visits that piece twice, using both of its marked paths. It is simple if and only if those two local paths are vertex-disjoint. Removing a virtual leaf cannot remove a shared original vertex, even for a singleton stub. Paths in the local partitions not touching a stub are unaffected.

To minimize the path count, force either a clean separation in one piece or some separation in two pieces and take arbitrary minima in the others. This proves the displayed equality. Always $`s_i\le a_i+1`$ since splitting a transit path at any original vertex of the transit produces two marked paths at cost one. Thus the penalty is at most two. It is two exactly when all minimum partitions at every piece are transit and no piece admits clean separation at cost at most $`a_i+1`$. For sharpness, take a ring of three singleton pieces, i.e. a triangle, and attach zero, one or two pendant leaves at distinct vertices (the new leaf belongs to the same piece as its neighbor). The penalties are respectively two, one and zero: the augmented singleton is a two-edge path with transit optimum, while the augmented singleton with a pendant leaf is a three-spoke star with separated optima but no possible clean separation.

## Relation to Gallai's budget

Write $`n_i=|V(H_i)|`$, $`n=\sum_i n_i`$, and let $`o`$ count the odd $`n_i`$. Define the aggregate slack $`\sigma=\sum_i(\lceil n_i/2\rceil+1-a_i)`$. The exact ring formula gives
```math
p(G)-\lceil n/2\rceil=\lfloor o/2\rfloor+\delta-\sigma.
```
In particular, when every $`n_i`$ is even and every leaf-augmented piece is strictly smaller than a hypothetical minimum counterexample, the local Gallai bounds imply $`\sigma\ge0`$. A counterexample then has $`\sigma\le1`$ and no clean separated optimum or two separated optima on distinct pieces. If $`\sigma=1`$, every optimum in every piece must be transit, and clean separation is impossible even with one extra path per candidate piece. This is an exact obstruction rather than a claim that such forced-transit families cannot occur.

## Bridge trees

For comparison, cut any set of bridges of a connected graph. Augment each resulting piece by one virtual leaf at each cut incidence. If there are $`b`$ cut bridges, then
```math
p(G)=\sum_i p(H_i^+)-b.
```
The quotient is a tree, so every connector component of the full joins projects to a walk with distinct edges in that tree; it cannot revisit a piece or form a circuit. There is consequently no compatibility penalty. This also follows by iterating the [single-bridge identity](BRANCH-REPLACEMENT.md#exact-bridge-criterion). In a ring, the penalty is exactly what must be paid for the one quotient circuit.
H`$ plus one singleton; using two singletons instead cannot do better since # Exact path partition across a ring of edge cuts

This is a separator formula for [Gallai's path decomposition conjecture](README.md). It concerns cuts in **edges between disjoint vertex sets**, rather than the earlier gluing of two sides sharing two vertices.

Let $`H_1,\ldots,H_r`$ be disjoint connected graphs, $`r\ge2`$. Add one connector edge between consecutive pieces in a cyclic order, with two distinct connector edges for the case $`r=2`$. The resulting graph $`G`$ must be simple. Each piece has two connector incidences, which may be at the same vertex. Replace each of its incidences by an edge to its own new leaf to obtain $`H_i^+`$. In a path partition of this augmented piece, the two marked leaf edges have one of three types:

- **Transit:** both lie on one path.
- **Separated:** they lie on different paths, which may intersect in the piece.
- **Clean separated:** the two paths are vertex-disjoint.

Let $`a_i=p(H_i^+)`$, let $`s_i`$ be the least partition size subject to separation, and let $`g_i`$ be the least size subject to clean separation. If clean separation is impossible set $`g_i=+\infty`$. Then
```math
p(G)=\sum_i a_i-r+\delta,\qquad
\delta=\min\left\{\min_i(g_i-a_i),\
\min_{i\lt j}\big((s_i-a_i)+(s_j-a_j)\big)\right\}.
```
Here $`\delta\in\{0,1,2\}`$ and all three values occur.

## Composition proof

Cut all connector edges in a global path partition and give their two ends the corresponding virtual leaf edges in the local pieces. The original partition induces local partitions, including singleton virtual edges when an original path had no other edge at that end. Cutting one connector into two stubs adds precisely one to the sum of path counts. Conversely the full joins delete both stubs and connect the two local paths along the real edge. Valid full joins recover a graph path partition at a saving of exactly $`r`$.

The full joins are valid precisely when at least two pieces are separated or at least one piece is clean separated. To verify this, follow the sequence of connectors used by a joined component: it follows the cyclic order until it reaches a separated piece. With no separation, the connector component is a circuit and is not a path. With two or more separations, each such segment has distinct first and last pieces, visits each piece at most once, and is a simple path because the pieces are vertex-disjoint. With exactly one separation, the single connector path visits that piece twice, using both of its marked paths. It is simple if and only if those two local paths are vertex-disjoint. Removing a virtual leaf cannot remove a shared original vertex, even for a singleton stub. Paths in the local partitions not touching a stub are unaffected.

To minimize the path count, force either a clean separation in one piece or some separation in two pieces and take arbitrary minima in the others. This proves the displayed equality. Always $`s_i\le a_i+1`$ since splitting a transit path at any original vertex of the transit produces two marked paths at cost one. Thus the penalty is at most two. It is two exactly when all minimum partitions at every piece are transit and no piece admits clean separation at cost at most $`a_i+1`$. For sharpness, take a ring of three singleton pieces, i.e. a triangle, and attach zero, one or two pendant leaves at distinct vertices (the new leaf belongs to the same piece as its neighbor). The penalties are respectively two, one and zero: the augmented singleton is a two-edge path with transit optimum, while the augmented singleton with a pendant leaf is a three-spoke star with separated optima but no possible clean separation.

## Relation to Gallai's budget

Write $`n_i=|V(H_i)|`$, $`n=\sum_i n_i`$, and let $`o`$ count the odd $`n_i`$. Define the aggregate slack $`\sigma=\sum_i(\lceil n_i/2\rceil+1-a_i)`$. The exact ring formula gives
```math
p(G)-\lceil n/2\rceil=\lfloor o/2\rfloor+\delta-\sigma.
```
In particular, when every $`n_i`$ is even and every leaf-augmented piece is strictly smaller than a hypothetical minimum counterexample, the local Gallai bounds imply $`\sigma\ge0`$. A counterexample then has $`\sigma\le1`$ and no clean separated optimum or two separated optima on distinct pieces. If $`\sigma=1`$, every optimum in every piece must be transit, and clean separation is impossible even with one extra path per candidate piece. This is an exact obstruction rather than a claim that such forced-transit families cannot occur.

## Bridge trees

For comparison, cut any set of bridges of a connected graph. Augment each resulting piece by one virtual leaf at each cut incidence. If there are $`b`$ cut bridges, then
```math
p(G)=\sum_i p(H_i^+)-b.
```
The quotient is a tree, so every connector component of the full joins projects to a walk with distinct edges in that tree; it cannot revisit a piece or form a circuit. There is consequently no compatibility penalty. This also follows by iterating the [single-bridge identity](BRANCH-REPLACEMENT.md#exact-bridge-criterion). In a ring, the penalty is exactly what must be paid for the one quotient circuit.
s-a\le1`$.

In particular, for a nonbridge edge of a connected graph, subdividing it once gives the same path number as subdividing it any positive number of times. For a bridge, even the first subdivision preserves the path number: the bridge tree formula gives the same two leaf-augmentation costs, and each new interior singleton contributes one while increasing the number of connectors by one. A single subdivision cannot increase path number (expand the original covering path), and it cannot decrease it by more than one. In a partition after subdivision, either the two new edges are in the same path and can be suppressed, or they are in two paths ending at the subdivision vertex. Trim both stub edges and add the original edge as a singleton, at cost at most one. Thus in a smallest counterexample no path of length at least three can have distinct endpoints and only degree-two internal vertices: shorten the path to length two, using the ring formula if its removal leaves the rest connected and the bridge-tree formula otherwise. To justify the latter dichotomy, after deleting the internal vertices and ear edges every component must meet an endpoint, by original connectedness. If the endpoints become disconnected then every edge of the ear was a bridge.

The [checker](verify_connector_rings.py) computes the local three costs and compares the formula to direct enumeration in the entire glued graph. The cut literature has related switching arguments, for example [Botler et al. on treewidth at most three](https://arxiv.org/abs/1706.04334) and [Bensmail et al. on prescribed path lengths in edge-connected graphs](https://doi.org/10.1016/j.jctb.2022.05.001). These are different goals from an exact optimum for unrestricted simple-path partitions. The basic operation of cutting paths and joining along edges is not claimed as new.
