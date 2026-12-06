# Exact ternary boundaries on graphs with a spanning triangle-tree

Let $`T`$ be a triangle-tree on $`n\ge3`$ vertices. It starts with one triangle, and each step attaches a new vertex to both ends of an existing edge. The $`n-2`$ triangles index the columns of their vertex-incidence matrix $`B`$ over $`\mathbb F_3`$. A balanced demand is a vertex vector of sum zero. An orientation realizes it when outgoing minus incoming degrees give that vector modulo three.

**The balanced demands missed by $`T`$ are precisely $`B\varepsilon`$ with every triangle coefficient $`\varepsilon_F\in\{1,-1\}`$.** Each such demand has a unique coefficient vector. Adding chords between vertices of $`T`$ gives the complete response below. The resulting criterion also applies to independently reversible paths from an exterior flow. The recursive classifications of graphs with a spanning triangle-tree admitting a three-flow or realizing all demands are due to Li, Li and Wang. [Theorems 1.4 and 1.6 in *Spanning Triangle-Trees and Flows of Graphs*](https://www.lijiaao-dm-nk.com/pdf/pub/Jiaao23_Triangle-trees_GC20.pdf).

## The missing demands of the tree

Give the initial triangle the three distinct colors $`0,1,2\in\mathbb F_3`$, and extend the coloring $`c`$ uniquely across each new triangle. The columns of $`B`$ are independent. Reading a relation backwards in the construction, the newest vertex occurs in just its own new triangle. Both the all-ones row and the color row annihilate every column. These two rows are independent, so their common kernel, of dimension $`n-2`$, equals the image of $`B`$.

On a single triangle, cyclic orientations give zero and the six transitive orientations give the permutations of $`(0,1,-1)`$. The two missed demands are the constant vectors $`\pm(1,1,1)`$. Now remove the most recently added vertex $`x`$, whose neighbors are the ends $`u,v`$ of an old edge. If its demand is $`t\ne0`$, both incident edges must have divergence $`-t`$ at $`x`$. Their contributions at $`u,v`$ are each $`t`$. Thus a missed demand is obtained precisely by adding $`t`$ times the new triangle column to an old missed demand extended by zero at $`x`$.

If the demand at $`x`$ is zero, its two edges can run in either direction along $`uxv`$. The two residual demands on the old tree differ by a nonzero multiple of $`e_u-e_v`$. Their color moments differ because $`c(u)\ne c(v)`$. By induction every missed old demand has zero color moment, so one of these choices works. This proves the formula and yields exactly $`2^{n-2}`$ missed demands out of $`3^{n-1}`$.

## Chords as paths on the triangles

Write $`H=T+L`$ where $`L`$ is a multiset of additional edges, called chords. Loops may be discarded. If any chord has ends of different colors, then $`H`$ realizes every balanced demand. Orient the other chords arbitrarily and try both directions of this chord. The two demands left on $`T`$ have different color moments, so at least one is realized.

For each color $`i`$, form a bipartite tree $`D_i`$. One part consists of the vertices of color $`i`$ and the other of the edges of $`T`$ joining the other two colors. Each triangle supplies one edge between its color-$`i`$ vertex and its opposite edge. Initially $`D_i`$ is a single edge. Each triangle-tree step adds a leaf, either its new vertex of color $`i`$, or its new edge between the other colors. Thus the edges of each of the three trees are bijectively labelled by the same triangles.

For a chord $`uv`$ with both ends of color $`i`$, take the unique path between them in $`D_i`$ and denote its set of triangle labels by $`P_{uv}`$. Assign alternating signs to that even-length path, starting with $`+1`$ at $`u`$, and zero elsewhere. The resulting vector $`a_{uv}`$ satisfies $`Ba_{uv}=e_u-e_v`$. Adjacent terms cancel at each intermediate color-$`i`$ vertex and at both endpoints of each intermediate opposite edge. Independence of the triangle columns gives uniqueness.

If the paths of two chords share a triangle, even if the two chords have different colors, then $`H`$ realizes every balanced demand. Otherwise, writing $`U=\bigcup_{uv\in L}P_{uv}`$, its missed demands are precisely the $`Bz`$ with

```math
z_F=0\quad(F\in U),\qquad z_F=\pm1\quad(F\notin U).
```

Indeed, for a demand in the image written as $`Bz`$, independent chord orientations leave triangle coefficients $`z-\sum_{uv\in L}s_{uv}a_{uv}`$ with $`s_{uv}\in\{1,-1\}`$. At a face shared by two paths, the sum of two independently signed nonzero terms can take any ternary value. Some orientation makes that coefficient zero and hence gives a flow with the requested demand. With disjoint paths, a face on one path stays nonzero for both directions exactly when $`z_F=0`$. An uncovered face stays nonzero exactly when $`z_F\ne0`$. A demand outside the image already has nonzero color moment and all monochromatic chord orientations preserve it.

In the disjoint case the number of missed demands is $`2^{n-2-|U|}`$. In particular zero is missed exactly when the chord paths partition all the triangles. This gives the entire boundary response for arbitrary order and arbitrary chord multiplicities. [Exact finite replay](verify_triangle_tree_boundary_paths.py).

## Consequences for a minimum four-edge-connected obstruction

Suppose $`G`$ is a simple quintic globally minimum four-edge-connected graph without a three-flow. Let $`S`$ be any vertex set with a spanning triangle-tree $`T`$ in $`G[S]`$. If $`G[S]`$ realizes every balanced demand, then any flow on $`G/S`$ extends to $`G`$, contradicting minimum order. Contraction preserves four-edge connectivity and the spanning case uses the empty exterior. Hence every chord of $`G[S]`$ is monochromatic and the paths of all its chords have pairwise disjoint triangle labels.

A chord path of length two would join two triangle apexes on a common edge. The two triangles and the chord contain a four-clique. The [four-clique reduction](THREE-FLOWS-ON-FOUR-EDGE-CONNECTED-GRAPHS-OF-CARVING-WIDTH-NINE.md#two-vertices-can-replace-a-four-clique) excludes this in a minimum obstruction at every carving width. Each chord therefore consumes at least four different triangles. For $`n=|S|`$ the actual boundary satisfies

```math
|\delta_G(S)|=5n-2(2n-3+|L|)\ \ge\ n+6-2\left\lfloor\frac{n-2}{4}\right\rfloor\ \ge\ \frac{n}{2}+7.
```

There is also a restriction on every three-flow of $`G/S`$. Take any collection of edge-disjoint directed circuits through the contracted vertex, oriented using ternary currents so each arc has current one. On opening that vertex, a circuit has two terminal owners $`u,v\in S`$. Reversing any subset of the circuits preserves the exterior conservation equations, and every interior chord can be oriented independently. After omitting the circuits from the initial exterior, their possible contributions to the interior demand are precisely $`\pm(e_u-e_v)`$ per circuit. Apply the chord argument to these pairs together with the true chords. In a minimum failure every different-owner return must join equal colors, and its triangle path must avoid every true chord path and every other chosen return path. Returns with the same owner supply zero. A single return between different colors, or two independent paths with a common triangle label, gives an actual flow of the original graph. The theorem applies to every order and places no width bound on the exterior.

## A three-vertex replacement using only exterior cuts

For $`n>3`$, delete the internal edges of $`S`$ and identify the vertices of each triangle-tree color to one terminal. In this exterior graph write $`k_i`$ for the least width of a cut containing terminal $`i`$ on one side and both other terminals on the other. If all three $`k_i`$ are at least three and some $`k_j\ge4`$, insert one edge between the two terminals other than $`j`$. Every cut separating terminals has width at least four. Every nontrivial cut keeping the terminals together had width at least four in $`G`$. The resulting smaller graph is therefore four-edge-connected.

Any three-flow of the replacement extends to the original graph. The inserted edge has nonzero current and joins two different colors. The exterior's color moment on the old sites is therefore nonzero. In a putative minimum obstruction all original chords are monochromatic by the preceding result, so orient them arbitrarily without changing this moment and realize the remaining demand on the triangle-tree. If any original chord joins different colors, that bank already realizes every demand. Consequently, every triangle-tree of order greater than three in a minimum obstruction has some $`k_i\le2`$ or all three $`k_i\le3`$. The latter three cuts can be taken with pairwise disjoint terminal shores: choose inclusion-minimal shores separately and apply the cut difference inequality to each pair. The argument leaves open the existence of four-edge-connected graphs failing all such replacements and returns, including graphs with no triangles.

The boundary formula also gives a separator of at most four exterior edges between the uncovered triangle components. Every subgraph of the minimum with a spanning triangle-tree has a three-flow of its own. [Cut-averaging proof](FOUR-EXTERIOR-EDGES-SEPARATE-THE-UNCOVERED-TRIANGLE-COMPONENTS.md).
