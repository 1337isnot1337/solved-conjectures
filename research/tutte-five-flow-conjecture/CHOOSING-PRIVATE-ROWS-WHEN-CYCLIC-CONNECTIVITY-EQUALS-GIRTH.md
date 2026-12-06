# Choosing private rows when cyclic edge connectivity equals girth

Suppose a smallest cubic five-flow counterexample has cyclic edge connectivity equal to its girth $`g`$, with $`g\ge12`$. Fix an edge $`e`$ and any of its sixteen attained opposite-pair boundary words. One starting row with just this zero has both repeated magnitudes on every shore of every minimum cyclic cut except possibly a shore consisting of a shortest cycle. Every private row already has both types on the complement of each shortest cycle. At odd girth, three rows on a fixed matching of three nearby edges cover both banks of every minimum cut, including the cycle banks. [Private sectors and the magnitude-changing algorithm](CHOOSING-FIVE-FLOW-MAGNITUDES-ON-EVERY-MINIMUM-CYCLIC-CUT.md).

## Minimum cuts with at least two independent cycles on each side

Every shore is connected since a cyclic component of a disconnected shore would have smaller boundary. A unicyclic shore has order equal to its boundary by the cubic degree formula. As this is $`g`$, its shortest cycle fills the whole shore. Retain the family of minimum cuts on which both sides have cycle rank at least two. Every other minimum cut isolates a shortest cycle.

Each bank in the retained family has order exceeding $`3+(g+8)^2/4`$. Prune its leaves, preserving its cycle rank and only decreasing its effective boundary. Write $`s`$ for the core order, $`d`$ for the average degree and $`h=\lfloor g/2\rfloor`$. A bicycle in the core gives $`s\ge3g/2-1`$, so $`d-1\ge2-g/s\ge22/17`$. For $`h\ge7`$ the [irregular Moore bound](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf) gives
```math
  s\ge2\sum_{j=0}^{h-1}(22/17)^j > 4h+2\ge 2g .
```
The strict inequality holds at seven, and subsequent increments exceed four. Hence $`d>5/2`$. Iterating gives $`s>3g,5g`$ successively, using $`4((3/2)^h-1)>6h+3`$ and $`3((5/3)^h-1)>10h+5`$. Both hold at seven and by successive differences. Now $`d>14/5`$ and $`s>\tfrac52((9/5)^h-1)>3+(2h+9)^2/4`$ for $`h\ge7`$. The last comparison holds at seven with increasing margin. Another Moore step gives $`s\ge(2-o(1))2^h`$ uniformly since $`d-1\ge2-O(h(9/5)^{-h})`$.

For $`g=13`$ use the odd Moore bound $`s\ge1+d\sum_{j=0}^5(d-1)^j`$. Starting at $`d-1\ge22/17`$ gives $`s>26`$, and the next steps give $`s>39,65`$ and finally $`s>1+\tfrac72((9/5)^6-1)>3+21^2/4`$. For $`g=12`$ there are at most twelve degree-two sites in the pruned graph. The [two stationary nonbacktracking bounds](ELEVEN-PORT-SHORE-ORDERS-AND-COMPULSORY-CAPS.md#two-rational-bounds-from-girth-twelve) with twelve such sites are valid lower bounds even if there are fewer, since their right sides decrease with that number. They require both
```math
 (s-12)(3s-12)-90(s-12)\ge0,\qquad
 (s-126)(3s-12)+6192\ge0 .
```
The first quadratic is negative at 17 and 24, the second at 25 and 103. Convexity excludes the entire interval from 17 to 103. Thus $`s\ge104>3+(12+8)^2/4`$.

Call an inclusion-minimal bank among the retained cuts an atom for this family. For two crossing retained cuts, each corner has boundary at most $`2g`$. A nonempty corner of total cycle rank at most one has order at most its boundary by degree counting. Two adjacent such corners would constitute a bank of size at most $`4g`$, whereas $`3+(g+8)^2/4>4g`$. Hence two opposite corners each have rank at least two. Each separates a cycle from a cycle, so its boundary is at least $`g`$. Uncrossing shows their boundary sum is at most $`2g`$. Both are therefore width-$`g`$ banks whose complements contain at least two independent cycles. This gives retained, strictly smaller banks inside opposite original shores, preventing a retained cut from crossing an atom. As in the [minimum-bank argument](PRESERVING-THE-MINIMUM-CYCLIC-CUTS-OF-NEAR-FIVE-CORES.md#minimum-shores-that-no-other-minimum-cut-divides), atoms are disjoint and both banks of every retained cut contain one.

Apply the [local cycle shifts in each atom](CHOOSING-FIVE-FLOW-MAGNITUDES-ON-EVERY-MINIMUM-CYCLIC-CUT.md#one-private-row-meeting-all-minimum-cuts), preserving all incidences at the two private endpoints. The order bound just proved is the input used there. In each atom of order $`a`$ the resulting row has at least $`\max(1,\lfloor(2\sqrt{a}-g-4)/6\rfloor)`$ regular sites of each repeated magnitude, simultaneously for all retained cuts. This gives $`\Omega(2^{g/4})`$ sites of each type in every such bank as $`g`$ grows. When there are no retained cuts this step requires no changes.

## Packing odd cycles outside every shortest cycle

Let $`C`$ be a shortest cycle. It is induced and has $`g`$ spokes to its complement. Write $`\epsilon=1`$ for odd $`g`$ and zero for even $`g`$. Let $`\omega(G)`$ be the minimum number of odd cycles in a two-factor. For any physical edge $`e=uv`$, there is a two-factor containing at least
```math
                  \omega(G)-(g+4+\epsilon)/3
```
vertex-disjoint odd cycles completely outside $`C`$ and both $`u,v`$.

Indeed assign weight $`1/3`$ to each edge. This is a fractional perfect matching: the weights at each site sum to one, and an odd bank has an odd number of crossing edges, at least three by bridgelessness. Edmonds' perfect matching polytope expresses these weights as the marginals of a random perfect matching. Its complementary two-factor $`F`$ uses each edge with probability $`2/3`$. [Edmonds, *Maximum Matching and a Polyhedron with 0,1-Vertices*](https://doi.org/10.6028/jres.069B.013).

Every $`F`$-cycle visiting both $`C`$ and its complement uses at least two spokes, whose expected total in $`F`$ is $`2g/3`$. The only possible $`F`$-cycle contained in $`C`$ is $`C`$ itself. For this to occur, a fixed spoke must belong to the matching, of probability $`1/3`$. The expected number of odd $`F`$-cycles meeting $`C`$ is at most $`(g+\epsilon)/3`$. There are at most $`1+\mathbf1[e\notin F]`$ cycles meeting either private endpoint, because $`e\in F`$ puts both on one cycle. Their expected number is at most $`4/3`$. Subtraction from $`\omega(G)`$ gives the claim for some physical $`F`$.

By Steffen's theorem a nonflow at cyclic connectivity $`g`$ has $`\omega(G)>(2g+6)/5`$. Hence the packing above has size strictly greater than $`(g-2-5\epsilon)/15`$, positive for $`g\ge12`$. On any particular private row, the regular sites of either repeated magnitude induce a bipartite subgraph: the two signs of the repeated value alternate along every edge between them. Each of the packed odd cycles therefore contains at least one regular site of each magnitude. This holds for every private row and every shortest $`C`$, even if the family of two-factors witnessing it is chosen separately for each $`C`$. The complement of $`C`$ is mixed in the same row already selected for the retained cuts. [Steffen's cyclic-connectivity and oddness theorem](https://doi.org/10.1016/j.disc.2009.03.014).

## Three private rows at odd girth

Fix one site $`z`$. In each of the three branches at $`z`$, choose an edge from its neighbor to a site at distance two. These are three disjoint edges since the radius-two neighborhood is a tree. No shortest cycle can touch endpoints of all three. Otherwise between any two of the three touched endpoints, the tree path through $`z`$ has length at most four, less than $`g/2`$. It must be the shorter arc of the shortest cycle: combining it with a different arc of length at most $`g/2`$ would give a cycle of length less than $`g`$. Those paths from three branches put all three edges of $`z`$ on a simple cycle, impossible.

Choose a private row at each of these roots in any specified attained socket word, normalized on the atoms above. For odd $`g`$ each shortest cycle avoids both zero endpoints in at least one of the three rows. Its own oddness then supplies both types, and the complement is mixed in that same row. Thus every minimum cyclic cut has one of these three rows mixed on both banks. This statement does not assert a single row works on every odd cycle through its zero endpoints. An even shortest-cycle bank can be homogeneous, and mixing the banks has not yet produced the nonzero current on the original missing edge. [The remaining physical cut conditions](WHAT-THE-CUT-CORE-SEES-AT-THE-ORIGINAL-FOUR-PORT-SPLIT.md).
