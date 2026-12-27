# The first four possible scores for all traceable graphs

Every traceable graph of order at least six attains every value from two through five. More generally, the spectrum of a traceable graph contains all integers from two through $`\min(5,c(G))`$, where $`c(G)`$ is the maximum score. This statement also holds for smaller orders.

Indeed, every five-vertex graph except a five-cycle is a comparability graph. A triangle-free one is bipartite unless it is a five-cycle. If there is a triangle, call the other vertices $`u,v`$. A common neighbour of $`u,v`$ on the triangle would be universal, so it could be oriented as a source over a transitive orientation of the other four vertices. Every graph on four vertices is transitively orientable. It is bipartite or has a triangle, in which case make the fourth vertex a source and order the triangle with its neighbours last. If $`u,v`$ have disjoint neighbourhoods on the triangle, make $`u`$ a source and $`v`$ a sink, ordering the triangle with neighbours of $`v`$ first and neighbours of $`u`$ last. This is transitive.

By the [comparability suffix theorem](COMPARABILITY.md), only a terminal five-cycle remains. A five-cycle itself cannot have score five, since a transitive orientation would alternate sources and sinks on an odd cycle.

Suppose a Hamilton path on at least six vertices ends in an induced five-cycle. Orient the preceding nonempty path $`A`$ forward and its chords backward, so it is geodesic, with every boundary edge pointing to the cycle. No restriction on the edges within $`A`$ or across the boundary is needed.

For a cycle vertex $`y`$ let $`i(y)`$ be the index of its first neighbour along $`A`$, or infinity if it has none. Choose $`w`$ maximizing $`i(w)`$ with at least one cycle neighbour having finite index. Such a choice exists. If some cycle vertex has infinite index, take one next to a finite index, which exists by the Hamilton path. Label the cycle $`r,u,w,v,s,r`$ with $`i(u)\le i(v)\le i(w)`$. Let $`a`$ be the vertex at index $`i(u)`$. Use the arcs
```math
r\to u,\qquad w\to u,\qquad w\to v,\qquad v\to s,\qquad r\to s.
```

Then $`a,r,u,w,v`$ are in general position. The four cycle vertices induce a transitive orientation with boundary pointing to $`s`$. From $`a`$ the destination $`u`$ is direct, and $`r,w`$ have no in-arcs from the cycle. A geodesic from $`a`$ to $`v`$ cannot use $`w`$. If $`i(w)`$ is finite, reaching $`w`$ requires at least $`i(w)-i(u)+1`$ steps because no arc advances more than one position along $`A`$. Yet $`v`$ can be reached in $`i(v)-i(u)+1`$ steps. Otherwise $`w`$ is unreachable.

If the score exceeds five, a maximum set must select at least four cycle vertices. The geodesic $`w\to v\to s`$ forces one omission, so $`r`$ is selected. Make $`r`$ a sink. The score stays at least five by the [selected-vertex observation](README.md#remaining-obstacle). The geodesics
```math
w\to u\to r,\qquad v\to s\to r,\qquad w\to v\to s
```
have no common vertex. At least two cycle vertices must now be omitted, so the score is exactly five.

This proves the claim for all traceable graphs.

This is a written supplement to the [comparability argument](COMPARABILITY.md) for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878). From this directory run `python3 -I -B check_terminal_cycle.py`.

The [cycle checker](check_terminal_cycle.py) tests every Hamilton order of the stated form up to order eight with arbitrary optional prefix and boundary edges, fixing the order of the labels. It checks the displayed selection by shortest-path distances and the sink move on every six-vertex general position set. The 33,296 ordered graphs used 11,970 sink moves.
