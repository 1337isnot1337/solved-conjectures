# Perfect matchings with prescribed parity for all cubic five-flows

Every nowhere-zero $`\mathbb F_5`$-flow of a connected loopless cubic multigraph $`G`$ gives a partition of its vertices according to the magnitude of the repeated current at each vertex. For each prescribed partition, the following construction counts all physical flows using one perfect-matching graph with binary edge labels. It also removes whole families of matching components. If the residual label space has dimension $`r>0`$, at most $`r-1`$ components remain, and every collection of $`j`$ remaining components carries at least $`j+1`$ independent parity directions in the sense of (MP4) below. Parallel physical edges retain their identities throughout.

Matamala and Zamora characterized five-flow existence by a spanning factor of degrees one and two satisfying cycle parity conditions. In their factor of edges of magnitude one, vertices of degrees two and one are precisely the two parts used here. We fix that degree partition and determine all its lifts. Varying the partition includes flows missed by the [matching-circuit construction](MATCHING-CIRCUITS-AND-A-LINEAR-SIGNED-GRAPH-CORE.md), including the flows of the Petersen graph. [Matamala and Zamora, *Nowhere-Zero 5-Flows and Even (1,2)-Factors*](https://doi.org/10.1007/s00373-011-1119-x).

## The graph of tree components

The three outward currents at a vertex $`v`$ have the unique form $`(a_v,a_v,-2a_v)`$ up to order. Indeed three distinct nonzero residues cannot sum to zero, and three equal nonzero residues cannot do so either. Write $`a_v=2^{z_v}`$ with $`z_v\in\mathbb Z/4`$. Call the incidence of $`-2a_v`$ the exceptional incidence. If its indicator on edge $`e`$ at $`v`$ is $`s_v(e)`$, the outward exponent there is $`z_v-s_v(e)`$ since $`-2=2^{-1}`$ in $`\mathbb F_5`$. Opposite values at the two ends require
```math
 z_v-z_u=2+s_v(e)-s_u(e)\pmod 4. \tag{MP1}
```

Fix an ordered partition by the parity of $`z_v`$, allowing an empty part. Write $`D`$ for the spanning subgraph of edges crossing the partition and $`H`$ for the other edges. Each $`D`$-edge has one exceptional end. Direct it from that end to the other, so its exponent increases by one. Each $`H`$-edge has equal indicators at its ends and exponent difference two. In particular $`H`$ must be bipartite. The outdegree in $`D`$ is at most one. Each component is therefore a tree or has a unique cycle. In a tree all edges point toward its unique vertex of outdegree zero, called its root. In a unicyclic component the cycle is directed, its length is divisible by four, and all branches point toward it.

Every root still needs its exceptional incidence. It must share an $`H`$-edge with another root. Define $`J`$ to have one vertex for every tree component of $`D`$, including isolated vertices. For each $`H`$-edge joining different tree components put that physical edge into $`J`$. A perfect matching $`P`$ of $`J`$ specifies both the edges exceptional at both ends and the required root of every tree. If there are no tree components use the empty perfect matching. The only remaining orientation choices are the directions of the unicyclic components. We may reject immediately if the structural conditions on $`D,H`$ fail.

## One binary condition on the perfect matching

Choose reference roots in the trees and directions around the $`k`$ unicyclic components. Use the resulting $`D`$ orientations and prescribe exponent increases of one along their arcs and two on $`H`$. Choose a spanning tree of $`G`$ and orient its fundamental cycles $`C_1,\ldots,C_g`$. The signed sum of prescribed increases around each $`C_j`$ is even because $`D`$ is a cut. Let $`b_j\in\mathbb F_2`$ be half that sum modulo two. The increases integrate to a potential in $`\mathbb Z/4`$ exactly when $`b=0`$, by integration on the spanning tree followed by the chord checks. If so, exactly two potentials have the prescribed vertex parities, differing by the global addition of two.

For an edge set $`F`$ write $`s(F)_j=|F\cap C_j|\bmod 2`$. Reversing the directions of any $`D`$-edges $`F`$ changes the obstruction by $`s(F)`$. Let $`W`$ be the span of the $`k`$ vectors of the unique $`D`$-cycles. For each edge $`e=uv`$ of $`J`$, let $`\ell(e)`$ be the sum of $`s`$ on the two tree paths from the reference roots to $`u,v`$. Moving the roots to these endpoints reverses exactly those paths. Thus
```math
 P\ \text{lifts to a five-flow}\quad\Longleftrightarrow\quad
             \sum_{e\in P}\ell(e)=b\pmod W. \tag{MP2}
```

For every matching satisfying (MP2), the cycle directions solving the unquotiented system form a binary affine space of dimension $`k-\dim W`$. Each integral potential modulo four gives a physical flow by (MP1), using precisely one exceptional incidence at every vertex. Conversely the physical flow uniquely determines its roots, matching, cycle directions and potential. Consequently the exact number of flows with this ordered partition is
```math
 2^{1+k-\dim W}\,\#\{P:\ P\text{ is a perfect matching satisfying (MP2)}\}. \tag{MP3}
```
In particular, neither the root choices nor the unicyclic directions have to be enumerated separately.

## Independent alternating cycles remove whole components

Work in $`V=\mathbb F_2^g/W`$. Suppose $`J`$ has a perfect matching $`P_0`$ and center the target by subtracting its label sum. Delete all edges of $`J`$ that belong to no perfect matching. The remaining graph splits into components indexed by $`I`$. Perfect matchings can be chosen independently in them, since the restriction of $`P_0`$ to each component is perfect.

For $`i\in I`$, let $`V_i\subseteq V`$ be the span of the label sums on the $`P_0`$-alternating cycles in component $`i`$. A pair of parallel edges can be such a cycle. Every one of these sums is achieved by flipping that cycle. Conversely the symmetric difference of any two perfect matchings, one of them $`P_0`$, is a disjoint union of alternating cycles. Hence $`V_i`$ is precisely the span of achievable differences in component $`i`$. Reject a centered target outside $`V_I=\sum_{i\in I}V_i`$.

Write $`V_A=\sum_{i\in A}V_i`$ and choose a largest minimizer $`S\subseteq I`$ of $`\dim V_A-|A|`$. Then all of $`V_S`$ is achievable using just components in $`S`$. Indeed for every $`A\subseteq S`$ we have $`\dim V_A+|S\setminus A|\ge\dim V_S`$. The partial-transversal form of Rado's theorem therefore provides a basis of $`V_S`$ consisting of alternating-cycle label vectors from distinct components of $`S`$. Flip any subset of their mutually disjoint physical matching cycles to obtain its sum. [Rado, *A theorem on independence relations*](https://doi.org/10.1093/qmath/os-13.1.83). [Welsh, *Transversal Theory and Matroids*](https://doi.org/10.4153/CJM-1969-145-0).

Discard those components and project the centered target and all surviving label differences to $`V_I/V_S`$. The resulting matching condition is equivalent to the original one. Any lost difference can be supplied by the chosen cycles in $`S`$. For each nonempty $`T\subseteq I\setminus S`$, maximality among the minimizers gives
```math
        \dim\big((V_T+V_S)/V_S\big)\ \ge\ |T|+1 . \tag{MP4}
```
If the residual rank $`r=\dim(V_I/V_S)`$ is zero, the affine-span test already decides this partition. Otherwise there are at most $`r-1`$ remaining components. In particular an arbitrary number of components of rank at most one can be resolved entirely if all components have that property.

A target in the affine span can fail only if, for every reference matching, two alternating cycles with independent labels intersect in a matching edge. Otherwise choose a basis of the attainable span from alternating cycles. Every two members have independent labels and hence are vertex-disjoint under that assumption. Their independent flips realize the target. Whenever two alternating cycles share a vertex they share its reference matching edge. The same argument applies to the remaining components after (MP4), using the quotient labels. The bound concerns the number of components. Their orders and the number of partitions to be tested can grow with $`G`$.

## Computing the reduction

The allowed edges can be found by forcing each edge in turn and testing for a perfect matching. The actual subspaces $`V_i`$ are also accessible in deterministic polynomial time. Maintain a subspace generated by physical alternating cycles already found. For each basis covector of its annihilator, color the edges of $`J_i`$ red when that covector takes value one on their labels. Ask for a perfect matching with red-edge parity opposite to $`P_0`$. If one exists, its difference from $`P_0`$ contains an alternating cycle giving a new independent vector. If all queries fail, the maintained space contains all achievable differences. Repeat until equality. For a solver requiring simple input, replace each parallel edge by its own three-edge path, coloring only its first edge by the old color. A perfect matching selects both outer edges or the middle edge, preserving the red-edge count. Subspace-rank minimization above is submodular minimization with an explicit rank oracle. The largest minimum size is obtained by minimizing $`(|I|+1)(\dim V_A-|A|)-|A|`$. [El Maalouly, Steiner and Wulf, *Exact Matching: Correct Parity and FPT Parameterized by Independence Number*](https://doi.org/10.4230/LIPIcs.ISAAC.2023.28).

For an exact algebraic test on the residual graph, choose a linear projection of the original label space onto the $`r`$ coordinates of $`V_I/V_S`$ agreeing with the quotient there and killing $`V_S`$. In these coordinates restore the uncentered target $`t`$ by adding the label sum of the residual reference matching to the projected centered target. Fix an ordering of the residual vertices. For a character $`\chi`$ of $`\mathbb F_2^r`$ form the skew matrix whose upper entry at $`i,j`$ is the sum of $`\chi(\ell(e))X_e`$ over edges between them, using independent variables for the physical edges and the projected labels. In odd characteristic, the polynomial
```math
  2^{-r}\sum_\chi \chi(t)\mathop{\mathrm{Pf}}(K_\chi) \tag{MP5}
```
has a monomial with coefficient $`1`$ or $`-1`$ for each residual matching of the required parity, and no other monomials. This follows by the Pfaffian expansion and character orthogonality. Its nonvanishing tests exactly the remaining condition. Random evaluation over an odd prime field of size greater than twice the residual vertex count has one-sided error less than one half by the polynomial degree bound. This uses $`2^r`$ numerical Pfaffians and polynomial additional work per Pfaffian.

The [standalone checker](verify_magnitude_cut_matchings.py) compares (MP3) to direct circulation enumeration for each ordered partition on the triple-edge graph, the tetrahedron, the cube and the Petersen graph. It obtains respectively $`12,24,156,240`$ flows on $`2,6,38,120`$ ordered partitions with nonzero counts.
