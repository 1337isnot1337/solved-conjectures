# Which directions return around a square?

Let $`C`$ have cyclic vertices $`a_0,a_1,a_2,a_3`$ in a hypothetical Conway graph. Use subscripts modulo four and write $`t_i`$ for the third point of $`a_i a_{i+1}`$. The four points $`t_i`$ are distinct since an exterior point cannot see opposite corners. For $`i=0,1`$ test whether $`t_i`$ is adjacent to $`t_{i+2}`$. Write $`p(C)`$ for the number of positive tests. Each positive test completes a triangular prism on $`C`$ and the two third points.

Let $`q(C)`$ count induced cubes having $`C`$ as a face, where a cube means the graph on the eight binary triples with edges at Hamming distance one. Let $`f(C)`$ count fixed directions of [cyclic transport](primitive.md) round $`C`$. Then

```math
 f(C)=2p(C)+q(C).
```

At corner $`i`$ the four exceptional directions point to $`t_i,a_{i-1},a_{i+1},t_{i-1}`$. Starting with the first and travelling forward, the successive directions are

```math
 t_i \ \longmapsto\ a_i \ \longmapsto\ a_{i+3}
 \ \longmapsto\ t_{i+2}.
```

The last crossing returns to $`t_i`$ exactly when $`t_i`$ is adjacent to $`t_{i+2}`$. A fixed itinerary visiting any exceptional direction must contain such a sequence since the transports are invertible. Counting at all four corners, each positive test contributes two starting choices of this form, each giving a separate fixed itinerary. Each itinerary has just one direction of the form $`t_j`$ at corner $`j`$. We count cyclically marked itineraries with the starting corner fixed at $`a_0`$ by transporting back to that corner.

A remaining fixed itinerary picks $`b_i`$ adjacent to just $`a_i`$ among the corners. It satisfies $`b_i\sim b_{i+1}`$ by the square rule. The four points are distinct, and a diagonal among them would have two common neighbours on an edge. Thus the eight points induce a cube. Conversely every induced cube on this face determines one such itinerary. This also shows directly why there is no overcount. Compare the [boundary matching argument](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave165-general-cube-upper/derivation.md).

In either projective case of [the primitivity theorem](primitive.md#6-a-consequence-for-prisms) there are no triangular prisms. Thus the return has no exceptional fixed direction, is not the identity, and has at most two fixed directions. **Every square is then a face of at most two cubes, and there are at most 693 cubes in all.** Indeed every nonedge is one diagonal of exactly one square, giving $`99\cdot84/4=2079`$ squares. Every cube has six faces.

For the full group without any extra hypothesis, summing the formula counts six times the number of cubes plus six times the number of triangular prisms. A prism consists of two triangles joined by three matching edges and gives three of the positive tests over all squares. The cube bound is conditional, and this argument does not eliminate the projective cases.

[Checks and references](README.md)
