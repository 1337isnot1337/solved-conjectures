# Exact orientation spectra of traceable joins

**Theorem.** Let $`G=J\vee K`$ be a finite simple graph formed by adding every edge between two nonempty graphs. If $`G`$ has a Hamilton path, its general position spectrum over all orientations is
```math
[2,c(J)+c(K)],
```
where $`c(F)`$ is the largest order of an induced subgraph admitting a transitive orientation, with $`c(\varnothing)=0`$. Equivalently this proves the interval conjecture for every traceable graph with disconnected complement.

This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878). We use the join, transitivity and Hamilton path arguments of [Chandran et al., Lemma 2.15, Theorem 4.4 and Lemma 4.9](https://arxiv.org/html/2604.15909v1). Write $`g(D)`$ for the maximum number of vertices that can be selected in an orientation $`D`$ with at most two selected vertices on every shortest directed path.

Any general position set induces a transitive orientation. Two consecutive arcs without a forward shortcut would give a forbidden geodesic. Conversely a largest induced comparability subgraph can be oriented transitively and its boundary outward to attain $`c(F)`$. Thus the upper endpoint follows by restriction to the factors and directing every cross edge from one maximum orientation to the other.

For a **core** path, direct the path forward and its chords backward, making it geodesic since no arc advances by more than one position. Direct every edge between the core and the remainder outward. No path leaves the core and returns.

## Paths covering an entire factor

If a core covers all of $`J`$ and $`|V(J)|\ge2`$, an orientation attaining the maximum on the remainder gives exactly
```math
2+c(K-V(P)),
```
where $`P`$ is the core and the deletion removes its vertices in $`K`$. The geodesic bounds its contribution by two. Any two core vertices from $`J`$ and a maximum set of the remainder attain equality, since both selected core vertices point to every residual vertex. Thus deleting one core vertex at a time while keeping such a path changes the score by zero or one.

First suppose $`J`$ is independent of order at least two. From a Hamilton path delete endpoints while keeping two vertices of $`J`$ until the endpoints are its two remaining $`J`$ vertices. Shorten the segment between them to one vertex by repeatedly deleting its first vertex, using the join edges. Here the core need no longer cover $`J`$. The same formula holds with $`|V(J)\setminus V(P)|`$ added, by taking all residual $`J`$ vertices as sources within the remainder and including them in the selection. A path from a selected core vertex to a residual $`J`$ vertex must end via a core vertex of $`K`$, and its first step must also go to a core vertex of $`K`$, so every such geodesic has length two with unselected middle vertex. The scores run from two to at least $`c(J)+c(K)-1`$.

## Both factors have edges

Write $`j=|V(J)|`$ and $`k=|V(K)|`$, interchanging the factors to have $`k\ge j`$. List $`d\le j-1`$ disjoint paths covering $`J`$, allowing singletons. Such a list exists since $`J`$ contains an edge. The minimum number of disjoint paths covering $`K`$ is at most $`j+1`$ by deleting $`J`$ from a Hamilton path, and at most $`k-1`$ since $`K`$ has an edge. Split paths of a minimum cover as necessary to give at least $`d`$ paths, still at most $`\min(j+1,k-1)`$. Some path contains an edge.

In the list of $`J`$ vertices insert these $`K`$ paths into distinct gaps, including the two ends among the $`j+1`$ options. Put a nontrivial path at the start and one path between each two successive $`J`$ paths. This gives a Hamilton path. Trim the inserted segments one endpoint at a time, keeping the first two vertices of the initial segment, one vertex in each mandatory gap and none in the other gaps. Every list remains a path covering $`J`$. Denote the final path by $`P`$ and its first vertex by $`k_0`$. Its first two vertices are in $`K`$ and its last is in $`J`$. The preceding formula gives every value from two through $`2+c(K-V(P))`$.

### Interpolation by growing a prefix

For each prefix $`Q`$ of $`P`$, including the empty and full ones, make $`Q`$ the core and direct all edges from the residual $`J'`$ to the residual $`K'`$. Let $`F(Q)`$ maximize $`g`$ over orientations inside $`J'`$ and $`K'`$. We claim that $`F(Q)`$ is the largest size of a set using at most two core vertices and inducing a graph with a transitive orientation respecting the prescribed arcs.

Necessity follows from the geodesic and transitivity. For a proper prefix, $`J'`$ is nonempty. Between different blocks among $`Q,J',K'`$ all finite distances are at most two. From a core vertex in $`J`$ to $`J'`$ use $`k_0`$, reached by a backward chord because the first two positions belong to $`K`$. From a core vertex in $`K`$ to $`K'`$ use any vertex of $`J'`$. The other forward pairs are adjacent.

For sufficiency orient the selected vertices in each residual block according to the prescribed transitive orientation. Direct their boundary outward within that block and fill the remaining arcs arbitrarily. No directed path can leave a block and return. On a geodesic crossing blocks, a selected internal vertex between selected endpoints would violate transitivity. For the full prefix, both maxima are $`2+c(K-V(P))`$ by the earlier construction and the upper bound on transitive sets in the remainder.

The prescribed arcs on all other vertices stay the same when adding one vertex to the prefix. Dropping that vertex from a feasible set in either optimization thus keeps it feasible in the other. Hence $`F(Q)`$ changes by at most one, connecting the maximum at the empty prefix to the previous interval.

## A singleton factor

Write $`G=K_1\vee H`$ with universal vertex $`z`$. Deleting $`z`$ from a Hamilton path leaves one or two paths covering $`H`$. If $`H`$ is traceable or the paths lie in separate components the [traceable-components argument](UNIVERSAL.md) applies. Assume $`H`$ is connected and nontraceable.

Take disjoint paths $`P=p_1,\ldots,p_m`$ and $`Q`$ covering $`H`$, maximizing $`m`$. Neither endpoint of $`P`$ has a neighbour on $`Q`$. Otherwise extend $`P`$ to that neighbour and along $`Q`$ to one of its ends. The unused vertices still form a path, or we have a Hamilton path. This applies to every such maximum cover. In particular $`m\ge3`$ by connectedness.

For any prefix $`Q'`$ of $`Q`$ let $`T`$ be the remaining vertices of $`Q`$. We will attain $`2+c(H[T])`$. For $`T=\varnothing`$ use a Hamilton geodesic. Otherwise take the full core $`Q',z,p_1,\ldots,p_m`$ with a maximum orientation on $`H[T]`$. This gives at most the target.

If $`p_1`$ is adjacent to some $`p_j`$ with $`j\ge3`$, replace $`P`$ temporarily by
```math
p_{j-1},p_{j-2},\ldots,p_1,p_j,\ldots,p_m.
```
Hence $`p_{j-1}`$ also has no neighbours on $`Q`$. In the original core both $`p_{j-1}`$ and $`p_m`$ point to $`z`$ by backward chords. Select them and a maximum set in $`H[T]`$. Every cross geodesic between selected vertices has length two with unselected middle vertex, as neither chosen core vertex is adjacent to any vertex of $`T`$.

### The leaf case

Otherwise $`p_1`$ has only two neighbours in $`G`$, namely $`z,p_2`$. Shorten the core to $`Q',z,p_2,\ldots,p_m`$ and make $`p_1`$ a source, overriding the boundary rule on its two edges. This changes only the edges $`zp_1,zp_2`$. The new number is at least the target. Select $`p_1,p_m`$ and a maximum set in $`H[T]`$. Both selected vertices outside $`T`$ reach every vertex of $`T`$ in two steps through $`z`$ and neither has any neighbour in $`T`$.

If the number exceeds the target, a maximum set uses $`p_1`$, two shortened core vertices and $`c(H[T])`$ vertices of $`T`$. It omits $`z`$ since $`p_1,z,t`$ is geodesic for every $`t\in T`$. Drop $`p_1`$ and restore the full core. The remaining set stays in general position.

- Only two selected vertices lie on the full core. Paths from $`T`$ cannot leave it and its orientation is unchanged.
- Geodesics from $`Q'`$ to $`T`$ are unchanged. Reaching the $`P`$ segment from $`Q'`$ within either core requires passing through $`z`$, which already points to every destination in $`T`$.
- Each $`p_i`$ with $`i\ge2`$ now reaches every vertex of $`T`$ in at most two steps via $`z`$. A selected middle vertex would give two consecutive arcs between selected vertices with no direct shortcut. None of the three vertices equals $`p_1`$ or $`z`$, so the same violation would have existed before restoration.

This gives every value from two through $`2+c(H[V(Q)])`$. Apply the [universal vertex transfer](UNIVERSAL.md#a-transfer-through-the-universal-vertex) starting with $`A=V(P)`$ oriented along its spanning geodesic and $`B=V(Q)`$. Its first maximum is at most $`3+c(H[V(Q)])`$ by the geodesic, $`z`$ and transitivity on $`Q`$. Successive deletions of path endpoints preserve the criterion of at most two selections within $`A`$, so the transfer reaches $`1+c(H)`$ without a gap. This proves the theorem.

## Finite checks

These tests support the written proof. From this directory run

```sh
python3 -I -B check_join_prefixes.py
python3 -I -B check_cone.py
```

The [prefix checker](check_join_prefixes.py) tests the optimization, unit changes and endpoints on 399 path and graph cases, 2,647 prefixes and 36,168 orientations. It takes the reduced path as given. The [singleton checker](check_cone.py) uses [check_universal.py](check_universal.py) and tests the local path conditions in 5,627 cases. It checks 12,883 full cores, 2,900 shortened cores and 939 restorations.
