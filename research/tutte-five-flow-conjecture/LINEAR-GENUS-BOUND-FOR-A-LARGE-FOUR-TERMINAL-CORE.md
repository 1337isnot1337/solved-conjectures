# The larger four-terminal obstruction has Euler genus linear in the original order

Let $`G`$ be a smallest cubic five-flow counterexample on $`n`$ vertices. At any edge of $`G`$ choose the two four-terminal obstructions of the covering theorem. For **either** resulting core $`K`$ with $`e=|E(K)|\ge(3n-10)/4`$, its minimum Euler genus $`g`$ satisfies
```math
                 7n\le 1760g-1150.                 \tag{LG1}
```
Every such core has Euler genus at least two. Indeed the ball of depth five around a vertex in the cubic graph of girth at least eleven has $`1+3(2^5-1)=94`$ distinct vertices. Substituting $`n\ge94`$ excludes both the sphere and the projective plane. At least one of the two cores at every chosen original edge meets the edge-count hypothesis. A uniform bound on the minimum genus attained among cores meeting that hypothesis would give an explicit finite order test for the original conjecture. [Four-terminal construction and covering inequality FT2](TWO-FOUR-TERMINAL-OBSTRUCTIONS-COVER-THE-INTERIOR.md). [Degrees and density of the cores](FOUR-FLOW-AND-DENSITY-OBSTRUCTIONS-ON-THE-TWO-WIRE-CLOSURE.md).

## Lifting the short face boundaries to the original graph

Write $`v=|V(K)|`$. Each vertex of $`K`$ is the image of a connected component of untested edges in $`G`$ after the two original exterior vertices are removed. Call the component's vertex set its fibre. The $`v`$ fibres partition $`n-2`$ vertices. No tested edge lies inside a fibre since $`K`$ has no loop. Each of the four original exterior spokes meets a different marked fibre. The graph $`K`$ is simple and two-vertex-connected, has girth at least five, and only marks can have degree two. The original graph is cyclically six-edge-connected and has girth at least eleven. [Kochol, cyclic connectivity](https://doi.org/10.1016/S0095-8956(03)00080-7). [Kochol, girth](https://doi.org/10.1016/j.jctb.2009.12.001).

An unmarked fibre at a core vertex of degree $`j`$ has exactly $`j`$ exits in $`G`$. For $`j\le5`$ it must be a tree. If it contained a cycle, the complement would have to be a forest by cyclic connectivity. A nonempty induced forest with $`k`$ vertices and $`b`$ components in a cubic graph has $`k+2b`$ exits. The complement contains the two removed vertices and the four marked fibres, so it has at least six vertices. This is impossible with at most five exits. An unmarked tree fibre at degree $`j`$ has exactly $`j-2`$ vertices by the same count. A marked fibre at degree $`j\le4`$ has $`j+1\le5`$ exits and the complement contains the two removed vertices and the three other marked fibres. It too must be a tree, on $`j-1`$ vertices.

Let $`h_6`$ count the unmarked cyclic fibres with six exits. Each has at least **26 vertices**. Take a shortest cycle of length $`\ell\ge11`$ in the fibre, and let $`a\le6`$ count exits on that cycle. The cycle has no chord and has $`\ell-a`$ distinct first neighbours in the fibre outside the cycle, since two attachments to one neighbour would give a shorter cycle. Those first neighbours are pairwise nonadjacent for the same reason. Of their $`2(\ell-a)`$ remaining incidences, at most $`6-a`$ can leave the fibre. Their second-layer endpoints inside the fibre are distinct. Two first neighbours sharing one would give a cycle of length at most $`\lfloor\ell/2\rfloor+4<\ell`$, and repeated edges are excluded by simplicity. This counts at least $`4\ell-2a-6\ge26`$ vertices. Consequently
```math
                            25h_6\le n-2-v .                          \tag{LG2}
```

Take a cellular embedding of $`K`$ realizing its minimum Euler genus, and let $`F`$ count its faces. Capping the boundary of a regular neighbourhood of a minimum-genus embedding gives such a cellular embedding. At each corner the two edge ends are distinct since the minimum degree is two. A facial boundary of length $`l`$ is cyclically nonbacktracking and has $`l\ge5`$, also on a nonorientable surface. Put $`\delta_F=\sum_{\text{faces}}(11-l)_+`$. The total boundary length is $`2e`$, so
```math
                  F\le 2e/5,\qquad 11F\le 2e+\delta_F .
```

If a face of length below eleven meets a marked fibre of degree at least five, an unmarked cyclic fibre of degree six, or any fibre of degree at least seven, charge its whole deficit to one such corner. It costs at most six. All other short face boundaries lift through tree fibres. Between successive physical edges join their endpoints by the unique tree path in the intervening fibre. The resulting cyclic walk in $`G`$ has no immediate reversal. Distinct successive core edges prevent reversal across a zero-length tree passage, and tree edges and tested edges are disjoint. The walk therefore has length at least eleven. Its added tree paths have total length at least the face's deficit.

A core vertex of degree $`j`$ has $`j`$ corners counted with multiplicity. At unmarked tree fibres with $`3\le j\le6`$, each passage length is at most $`j-3`$, so the total charge is at most $`j(j-3)\le (21/2)(j-3)`$. At any $`j\ge7`$ use $`6j\le (21/2)(j-3)`$. An unmarked cyclic fibre at degree six costs at most $`36=(21/2)(6-3)+9/2`$. At a mark of degree two, three or four the tree passage costs at most $`j(j-2)`$ over all corners, giving respectively zero, three or eight. At marked degrees five or six the cost is at most $`6j`$. These bounds and the degree-seven-and-higher estimate give at most $`(21/2)(j-3)+21/2`$ at each of the four marks. Summing gives
```math
           \delta_F\le \tfrac{21}{2}(2e-3v)+\tfrac92 h_6+42 .          \tag{LG3}
```

The same counts exclude a planar embedding for **each** core, including the one with fewer tested edges. The charge at each unmarked vertex is at most $`12(j-3)`$, including the possible cost of $`36`$ at degree six. At a mark it is at most $`12(j-3)+12`$ by the tree calculation at small degrees. Hence $`\delta_F\le12(2e-3v)+48`$. Writing $`y=g-2`$ and using the two face bounds yields
```math
 v\ge 3e/5-y,\qquad 11y\ge 9e-11v-\delta_F
                      \ge25v-15e-48\ge -25y-48 .
```
Thus $`g\ge2/3`$ and integrality gives $`g\ge1`$ for both cores.

## Eliminating the number of core edges and vertices

Set $`y=g-2`$. Euler's formula gives $`y=e-v-F`$. The two face bounds and (LG3) imply
```math
             v\ge\tfrac35e-y,\qquad
             11y\ge\tfrac{41}{2}v-12e-\tfrac92 h_6-42 .
```
Use (LG2) in the second bound, then substitute the first bound for $`v`$. The result is
```math
              \tfrac{792}{25}y
                 \ge \tfrac{51}{125}e-\tfrac9{50}n-\tfrac{1041}{25}.
```
Now $`e\ge(3n-10)/4`$ gives $`g\ge 7n/1760+115/176`$, equivalent to (LG1). The bound applies to the contracted graph itself. Bounding its genus independently of $`n`$ remains open.
