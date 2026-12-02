# The unmarked interior of a minimum cyclic shore

Let $`G`$ be a smallest cubic five-flow counterexample whose cyclic edge connectivity is $`6\le p\le11`$. Among the shores of all cyclic cuts of size $`p`$, choose $`H`$ of minimum order. Its marked vertices are the owners of its $`p`$ cut edges. Deleting all marked vertices leaves a connected graph. After deleting any one ordinary edge of $`H`$, any two disjoint equally large sets of marks can still be linked to each other by edge-disjoint paths, with the pairing chosen by the routing.

If an eleven-edge cyclic cut is known and there are no cyclic cuts of size at most nine, then $`p`$ is ten or eleven.

## The geometry of the marked vertices

Both shores are connected. Otherwise a component containing a cycle has a smaller boundary than the full shore, and the opposite shore still contains a cycle. Both are bridgeless. An internal bridge splitting a shore into two cyclic pieces with $`a`$ and $`p-a`$ old ports would give boundary sizes $`1+a`$ and $`1+p-a`$, which cannot both be at least $`p`$. If one piece is a tree on $`t`$ vertices, it owns $`t+1\ge2`$ ports by the cubic degree sum. Its cyclic partner then has original boundary less than $`p`$. In particular the marks have separate owners of ordinary degree two, and all other shore vertices have degree three.

Both shores have order at least 108. The minimum graph has girth at least twelve, and a shore contains a cycle, so its order $`n`$ is at least twelve. In the two stationary nonbacktracking bounds for a girth-twelve graph of degrees two and three, the number of degree-two vertices is $`p\le11`$. For fixed $`n\ge12`$ both right sides decrease with this number. Thus the rational exclusions for eleven degree-two vertices apply down to twelve, before the final parity step, and exclude $`12\le n\le107`$. [Both inequalities and exact endpoint checks](ELEVEN-PORT-SHORE-ORDERS-AND-COMPULSORY-CAPS.md#two-rational-bounds-from-girth-twelve). [Korcsok, Theorem 2.10](https://dspace.cuni.cz/bitstream/handle/20.500.11956/62557/DPTX_2013_2_11320_0_392261_0_148932.pdf?isAllowed=y&sequence=1#page=20).

If a nonempty proper $`X\subset V(H)`$ has original boundary at most $`p`$, it induces a forest. Otherwise it and the opposite original shore contain cycles, contradicting cyclic edge connectivity or the choice of shore order. For a forest on $`v`$ vertices with $`c`$ components the cubic degree sum gives $`|\delta_G(X)|=v+2c`$, hence $`v\le p-2`$ in this case.

Two marks cannot be adjacent. Removing two adjacent marks from $`H`$ leaves a set with original boundary $`p`$. The two lost ports are replaced by the two remaining ordinary incidences. Its order exceeds $`p-2`$. Now suppose removing all the marks leaves disconnected vertex sets $`A,B`$ that partition the unmarked vertices, with both nonempty and no edge between them. Enlarge $`A`$ by the marks having both neighbors in $`A`$. Each mark with at least one neighbor in $`A`$ contributes one boundary edge to this enlarged set, so its original boundary is at most $`p`$. Its order is at most $`p-2`$. The same holds for $`B`$ enlarged by its own marks. At most $`p`$ marks remain unassigned. This would give $`|H|\le3p-4\le29`$. Thus the unmarked interior is connected, and every ordinary edge is incident to it.

For a proper nonempty $`X\subset V(H)`$, let $`a`$ of the marks lie inside and let $`s=|\delta_H(X)|`$. If $`X`$ contains a cycle, then $`s+a>p`$. If its complement in $`H`$ contains a cycle, then $`s+p-a>p`$. If both induce forests with component counts $`c_1,c_2`$, the degree sum gives $`2s=|H|+2(c_1+c_2)-p`$. In particular

```math
                       s\ge1+\min(a,p-a).
```

After deleting one arbitrary ordinary edge, every cut still has capacity at least $`\min(a,p-a)`$. The net demand of two disjoint equally large sets of marks, supplied and withdrawn one unit per mark, is at most this in absolute value. Integral max flow routes the units on edge-disjoint ordinary paths.

## The projective directions must be connected by physical vertex equations

Partition the cut into pairs if $`p`$ is even, or one triple and pairs if $`p`$ is odd, giving $`k=\lfloor p/2\rfloor`$ blocks. For each block prescribe nonzero field currents summing to zero, with zero on all other marked edges. A circulation $`f_j`$ on $`G`$ with these values and nonzero on every ordinary edge exists. On each bridgeless shore close the active ports by a wire or a tripod and suppress inactive degree-two owners. The result is smaller than $`G`$. Scaling prescribes the desired pair currents. The three-port extension count is constant on every ordered nonzero balanced triple by inclusion-exclusion. Join the two shore witnesses. [Block construction and the three-port calculation](COMPATIBLE-PARTIAL-FLOWS-ON-EVERY-MARKED-CUT-BLOCK.md#prescribing-currents-on-disjoint-pairs-and-triples).

Let $`N_H`$ consist of the distinct projective directions of $`(f_1(e),\ldots,f_k(e))`$ on ordinary edges of $`H`$. These points have all coordinates nonzero. At any mark in block $`j`$, the two ordinary directions are distinct and span the coordinate point $`e_j`$, by Kirchhoff conservation and the nonzero marked current. In particular $`N_H`$ spans all $`k`$ dimensions.

At an unmarked vertex, the three projective directions either coincide or are three distinct points on a common projective line, because their actual nonzero vector representatives sum to zero with incidence signs. Start with any ordinary direction on the connected unmarked interior and traverse its vertices, adding each newly encountered triple. Every ordinary direction is reached, including the edges to marked vertices. Each distinct triple used for growth already contains a point that was reached. An increase of one in vector-space rank therefore requires adding two points. If only one point is new it already lies in the previous span. Starting at rank one gives

```math
                          |N_H|\ge 2k-1.
```

More strongly, the matroid represented by $`N_H`$ is connected. Every two directions are joined by a chain of three-element circuits from unmarked vertices, with consecutive circuits sharing a direction. In particular after deleting any one direction the remaining ones still span the full space. For any nonempty subspace spanned by points of $`N_H`$, start the traversal at one of its points and take ranks in the quotient. Each rank increase still introduces two new points outside the subspace. Thus every such rank-$`s`$ subspace omits at least $`2(k-s)`$ ordinary directions. The opposite shore may contribute further directions to the covering.

## Nine directions cannot block all five-parameter sections

Suppose $`k=5`$ and the union of the ordinary directions on the two shores has at most nine points. The preceding bound forces it to be exactly $`N_H`$ with nine points of rank five. Equality in the traversal bound implies that every step which adds points adds two and increases the rank by one. Up to a change of basis, each such step at an old point $`u`$ adds the two points $`e_i`$ and $`e_i+u`$, with $`e_i`$ a fresh basis vector. Indeed on their projective line we may scale both new vector representatives to make their difference the chosen representative of $`u`$, and use one as the next basis vector. Thus the nine-point configurations are covered by $`1\cdot3\cdot5\cdot7=105`$ growth histories.

After this change of basis the five marked coordinate points are unknown. They must form a projective basis, and each lies on a secant between two ordinary directions. Every ordinary direction must have all five coordinates nonzero in that basis. Finally every nonzero dual functional must vanish on at least one ordinary direction or one coordinate point. Otherwise applying it to the original vector-valued circulation produces a nowhere-zero flow on every original edge.

These conditions are finite and incompatible for all 105 histories. The checker lists the 781 projective points of the five-dimensional vector space and uses exact dot products in characteristic five. For a given history let $`U`$ be the dual points nonzero on every ordinary direction. The five proposed axes must cover $`U`$ by their annihilating hyperplanes. For each chosen axis there must also be a witness in $`U`$ annihilating the four other axes and nonzero on its own axis. These witnesses certify independence because their evaluations on the selected axes give an invertible diagonal matrix. At full rank they are exactly the dual coordinate directions, so their membership in $`U`$ is equivalent to the requirement that all ordinary coordinates be nonzero. Branch on the possible secant axes annihilating a still-uncovered dual point, retaining all possible witnesses for each chosen and each future axis. None of the histories passes. [Exact enumeration and witness checks](verify_connected_normal_palette.py).

Consequently a cyclic cut of minimum size ten or eleven with a least-order shore needs **at least ten distinct nonpendant directions on its two shores**, for every choice of these physical partial flows. With four parameters the geometry used in this test permits eight. In a changed basis take the rows
```math
 1000,\ 0100,\ 1100,\ 0010,\ 1010,\ 0001,\ 0101,\ 1012 .
```
Each four-digit string gives its four field entries. The first seven form a growing collection of triangles. The last lies on one of their secants. The coordinate points $`1400,0104,1030,1013`$ are independent, are secant points of the first seven, and satisfy both dual conditions above. This example concerns the incidence requirements. Whether some choice of actual shore flows always admits a simultaneous nowhere-zero projection remains open.

## The interior and routing conclusions at arbitrary cyclic connectivity

Write $`g`$ for the girth of the minimum counterexample. The geometric argument above and the bound $`|N_H|\ge2k-1`$ extend to **every** $`p<g`$, without an upper bound on $`p`$. If $`p=g`$, a shortest cycle itself is a least-order shore.

In fact a shortest cycle is chordless and its $`g`$ external neighbors are distinct. A shared neighbor would close a cycle of length at most $`2+\lfloor g/2\rfloor<g`$ using the shorter arc, since $`g\ge12`$. Its complement has boundary $`g`$ and at least $`g`$ vertices and therefore cannot be a forest. This proves $`p\le g`$ and gives the least-order conclusion at equality.

For $`p<g`$ let $`h=\lfloor g/2\rfloor\ge6`$. Each cyclic shore of a minimum cut contains a cycle, so its order $`n`$ exceeds $`p`$. It is bridgeless with $`p`$ degree-two vertices as before. Put $`b=n-p>0`$. The two edge-rooted nonbacktracking trees through depth $`h-1`$ are disjoint by girth. At a stationary step the chance of branching is $`3b/(2p+3b)`$. If a continuation has $`J`$ branching decisions, then $`2^J\ge1+J`$. Summing in both directions for lengths zero through $`h-1`$ gives

```math
                n\ge 2h+\frac{3h(h-1)b}{2p+3b}.
```

If $`n\le3p-2`$, then $`2p+3b\le8p-6\le16h-6\le3h(h-1)`$, since $`p\le2h`$ and $`h\ge6`$. A strict denominator inequality gives $`n>2h+b\ge p+b=n`$. Equality throughout would require $`h=6,p=12,n=34,b=22`$. In a three-step continuation the expected number of branch points is $`3(3b)/(2p+3b)=11/5>1`$. A positive proportion of these continuations have at least two branches, making the inequality $`2^J\ge1+J`$ strict in the tree count. Thus each such shore has order greater than $`3p-2`$. This is the only large-order input needed for the two-mark deletion and the connected-interior argument. For the routing bound when both sides of an internal cut are forests, it gives $`2s=n+2(c_1+c_2)-p>2p`$. The partial-flow closures, the traversal of actual vertex triangles, and the quotient rank estimate now apply as before. At $`p=g`$ the cycle shore has a mark at every vertex.

When the cyclic connectivity is strictly below the girth, suppressing the marked degree-two vertices gives a cubic graph on the unmarked vertices. Color its $`p`$ edges that contain a suppressed mark. These edges form a forest. A cycle of $`t`$ colored edges would lift to an ordinary cycle on $`2t`$ vertices in $`H`$ alternating between marked and unmarked vertices. It uses $`t`$ external ports, and at most $`t`$ further ordinary edges leave it. Its complement in $`H`$ therefore has original boundary at most $`p`$ and order at least $`n-2p>p-2`$, contrary to minimality. The uncolored edges also form a connected spanning subgraph by the connected-interior result. Thus one spanning tree may be chosen to contain all colored edges, and another to avoid all of them.

## Ten directions also fail, and eleven is sharp for the incidence test

At $`k=5`$ a union of ten ordinary directions has only two possibilities. If the least shore uses nine, its set belongs to one of the 105 growth histories. The extra point may be any of the 772 other projective points, but all five physical coordinate axes must already be secants of the nine on the least shore. This gives $`105\cdot772=81{,}060`$ cases. If the least shore uses all ten, its connected traversal has four rank increases, adding eight points besides its starting point. The one remaining point must enter a triple with two old points and is therefore on their secant. This dependent step may occur at any stage and may itself supply a pivot later. Generate every such history and deduplicate its final point sets. There are 11,322 distinct normalized sets.

The same dual coverage and coordinate-witness tests exclude all cases of both kinds. The duals avoiding the ordinary points can be stored in 81 bits. Normalize a dual to have value one at the starting point. At a rank increase the old pivot has nonzero value, and the two new normals exclude exactly two distinct choices for the new scalar among the five possibilities. The dependent step or an external point can only decrease the count. [Complete ten-direction check](verify_ten_connected_normals.cpp).

Thus **at least eleven distinct ordinary directions** are necessary on the union of the two shores of the least-shore cut for $`p=10,11`$. The incidence conditions used in this enumeration permit eleven. Start with the seven normals $`A_{xy}=(1,x,y,1,1)`$ from the projective torus seven-cover, let $`A=A_{11}`$ and $`B=A_{33}`$, and add

```math
 C=(2,1,1,1,1),\qquad D=(2,1,1,2,1),\qquad C+A,\qquad D+A .
```

All eleven points have full support and the original seven already cover every parameter vector with all five coordinates nonzero. In the central grid the two triples with $`y=1`$ or $`y=3`$ are joined by the triple at $`x=2`$. The triples $`\{A,C,C+A\}`$ and $`\{A,D,D+A\}`$ connect the remaining four points. The grid supplies coordinate secants in directions two and three. Successive differences along $`A,C,D,2B`$ supply the other three. [The seven covering normals](COMPATIBLE-PARTIAL-FLOWS-ON-EVERY-MARKED-CUT-BLOCK.md#seven-unrestricted-hyperplanes-suffice-but-each-physical-cover-needs-at-least-eight).

There is a further limitation on testing a rule that is homogeneous on each used vector direction and additive on every indicated triple and secant. The grid secants force its values to equal $`c+xz_2+yz_3`$ on $`A_{xy}`$, where $`z_j`$ is the value on the $`j`$th coordinate vector. The path $`A,C,D,2B`$ gives $`2z(B)-z(A)=z_1+z_4+z_5`$. On the grid the left side is $`c`$ in characteristic five. The two added triples determine its values on $`C+A`$ and $`D+A`$. Hence every such rule on this abstract configuration is linear and its scalar values cannot all be nonzero. A physical shore need not impose all these abstract incidences. Establishing whether a choice of actual partial flows can always be changed into a nowhere-zero five-flow remains open.
