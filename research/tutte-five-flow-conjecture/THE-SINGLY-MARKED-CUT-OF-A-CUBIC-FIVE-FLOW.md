# The singly marked cut of a cubic five-flow

In a nowhere-zero modular five-flow the three outgoing residues at a cubic vertex are $`a,a,3a`$ for a unique $`a\in\mathbb F_5^\times`$. Mark the edge supplying $`3a`$. Matamala and Zamora characterized five-flows by a $`(1,2)`$-factor and a parity condition on cycles. In their construction the edges of the factor have currents of magnitude one up to sign; their complement has magnitude two up to sign. The marked edge here is the unique minority edge of these two magnitude classes at the vertex. The results below fix the physical cut of edges marked at exactly one end and solve the resulting orientation and root constraints. [Matamala and Zamora, 2008](https://doi.org/10.1016/j.endm.2008.01.048) and [their even-factor characterization](https://doi.org/10.1007/s00373-011-1119-x).

## The mark orientations and one parity-labelled perfect matching

Write $`a_v=3^{t_v}`$ with $`t_v\in\mathbb Z/4`$. Let $`m_v(e)`$ indicate the mark. Opposite outgoing currents at the ends of an edge $`vw`$ require exactly
```math
          t_w-t_v=2+m_v(e)-m_w(e)\pmod4 .
```
Thus the singly marked edges form the cut $`D=\delta(S)`$, with $`S`$ the odd-exponent vertices. On all ordinary edges $`E\setminus D`$ the exponents differ by two. Both induced shores must be bipartite. Orient each edge of $`D`$ from its marked end. Each vertex has outdegree at most one in $`D`$, so its spanning components are trees or unicyclic graphs. A tree has one root of outdegree zero and is oriented toward that root, including a single isolated vertex. In a unicyclic component the cycle is directed in either direction and all other edges point toward it. The exponent decreases by one along every directed edge of $`D`$, so every such cycle must have length divisible by four.

The roots use their marks in pairs on ordinary edges. Form a multigraph $`J`$ on the tree components of $`D`$. Each ordinary edge joining two distinct trees gives a separate candidate edge of $`J`$ labelled by its original endpoints. A perfect matching of $`J`$ specifies exactly one root in each tree and pairs the roots through ordinary physical edges. Conversely all possible root pairings arise this way. Ordinary edges internal to a crossing tree cannot pair roots, since that tree has only one root.

The remaining consistency test is linear except for this matching choice. Put $`s_v=\mathbf1_{v\in S}`$, $`t_v=s_v+2c_v`$. The high bits $`c_v`$ must differ across every ordinary edge. On a directed crossing edge with tail $`v`$, they must differ exactly when $`s_v=0`$. Take a reference root in each tree and a reference cycle direction in each unicyclic component. Form the edge vector $`b`$ over $`\mathbb F_2`$ prescribing those high-bit differences. Existence of high bits is equivalent to this vector belonging to the binary cut space: equivalently it has even intersection with every cycle. Reversing a unicyclic direction toggles the indicator vector of its cycle; rerooting a tree toggles the indicator of the path from the reference root to its new root.

Use the vector space
```math
  W=\mathbb F_2^{E}/\bigl(\mathop{\mathrm{Cut}}(G)
       +\mathop{\mathrm{span}}\{\mathbf1_C:C\text{ a unicyclic component's cycle}\}\bigr).
```
Label each candidate edge of $`J`$ in $`W`$ by the sum of the two paths from its physical endpoints to their reference roots. A five-flow with the specified odd-exponent bank exists **if and only if** $`D`$ is a pseudoforest and $`J`$ has a perfect matching with label sum $`[b]`$. This criterion includes the ordinary bipartiteness and cycle-length requirements, which may be tested first. Indeed such a label sum leaves only a cut vector after suitable cycle reversals. Its vertex potential supplies the bits $`c_v`$. The chosen roots and cycle directions determine all marks, and the displayed congruence reconstructs opposite physical currents on every edge.

For example, start with a perfect matching of $`J`$ and any collection of vertex-disjoint alternating cycles. If their edge-label sums span the difference from the required target, toggle the corresponding cycles. Vertex disjointness preserves the matching and the cycle labels add over $`\mathbb F_2`$. This gives a simultaneous sufficient condition at arbitrarily large order.

There is an exact nonnegative coefficient. Let $`u`$ count the unicyclic components, $`q`$ be the rank of their cycle indicators modulo the cut space, and $`c(G)`$ count connected components of the physical graph. Each qualifying matching admits $`2^{u-q}`$ choices of unicyclic directions, since their reversal equations have this fixed kernel. Every resulting edge-difference vector in the cut space has $`2^{c(G)}`$ choices of its high vertex bits. Conversely the physical currents determine their marks, directed crossing edges, roots and bits uniquely. Thus
```math
 \#\{\text{five-flows with odd bank }S\}
   =2^{c(G)+u-q}\,
       \#\{M\text{ perfect in }J:\sum_{e\in M}\ell(e)=[b]\}.
```
Equivalently, in the semiring $`\mathbb N[W]`$ give each edge weight the basis element of its label, summing over parallel edges. The coefficient at $`[b]`$ in the hafnian of this symmetric matrix counts the stated perfect matchings, since the hafnian sums products over pair partitions.

## A prescribed two-factor cut

Suppose $`D=\delta(S)`$ is a spanning two-factor. Inside each bank $`s`$, retain its ordinary edges and join each pair of vertices two steps apart around each cycle of $`D`$; repeated edges can be retained. Call the resulting graph $`H_s`$. The number of physical five-flows with this specified odd-exponent bank equals
```math
  \begin{cases}
   2^{c(H_0)+c(H_1)},&H_0,H_1\text{ are bipartite},
   \\ 0,&\text{otherwise},
  \end{cases}
```
where $`c`$ counts connected components. Indeed each crossing cycle must have either direction everywhere, which requires $`t_{i+2}=t_i+2`$ around it. Conversely this two-step identity makes its odd increments constant, so exactly one incident cycle edge is marked at each vertex. The two-step identity and the ordinary edges both demand opposite high bits. The two independent proper two-colorings therefore determine all exponents, marks and currents, and every counted flow recovers them uniquely.

In particular every spanning cut consisting of squares is realized. On each bank the two-step edges of the squares, after duplicate edges are removed, are a perfect matching. The ordinary edges are another perfect matching. Their union is bipartite, including when they share edges. The assertion prescribes exactly which physical edges are singly marked.

A general five-flow must have sufficiently many vertices with at least two ordinary neighbors when the graph is far from three-edge-colorable. Let $`\nu_i`$ count vertices incident with $`i`$ ordinary edges, and let $`m`$ count doubly marked edges. Counting the single mark at every vertex gives $`|V|=|D|+2m`$, so
```math
                    \nu_2+2\nu_3-\nu_0=4m .
```
On the vertices with ordinary degree one, the retained ordinary edges are a matching and the retained crossing edges form a bipartite graph of maximum degree two. Color the former with a third color and the latter with two colors. Hence deleting at most $`\nu_0+\nu_2+\nu_3=2\nu_2+3\nu_3-4m`$ vertices makes the graph three-edge-colorable. In particular if both induced banks have maximum degree one, the identity forces $`\nu_0=0`$, so the ordinary edges form a perfect matching and the cut is a bipartite two-factor. Such a sector cannot contain a five-flow on a snark. The square-cut count above is a stronger prescription inside the three-edge-colorable class.

## Minimum color classes and independent banks

A global restriction on the four local exponent counts applies before imposing any cut. If $`n_i`$ vertices have repeated exponent $`i`$, then
```math
                         n_0=n_2,\qquad n_1=n_3 .
```
Use the odd representatives of the outgoing residues from $`\{-3,-1,1,3\}`$. At types zero and one their divergence is five, and at types two and three it is minus five. Summing all divergences gives $`n_0+n_1=n_2+n_3`$. Multiplying the flow by three rotates all four types and gives $`n_3+n_0=n_1+n_2`$, proving both identities.

In any three-colorable simple cubic graph take a proper coloring $`A,B,C`$ with $`|B|`$ smallest over all proper three-colorings and choice of color class. Each $`B`$ vertex sees both other colors; otherwise recolor that vertex to reduce $`B`$. In every component of $`G[A\cup B]`$ there are at least as many $`A`$ as $`B`$ vertices, since interchanging the two colors in that component cannot reduce $`B`$. The corresponding result holds for $`G[B\cup C]`$. For any component $`L`$ of the crossing graph $`\delta(B)`$, each of its intersections with $`A\cup B`$ or with $`B\cup C`$ is a union of entire two-color components. Hence $`|A\cap L|,|C\cap L|\ge |B\cap L|`$. There are exactly $`3|B\cap L|`$ crossing edges in $`L`$, at most its number of vertices. Thus the cut of a minimum color class is always a pseudoforest. This uses only the elementary interchange on a Kempe component. [Kempe equivalence of cubic colorings](https://doi.org/10.1016/j.ejc.2016.06.008).

Fix any independent proposed odd bank $`B`$ and any proper two-coloring $`A,C`$ of its exterior, with exponents zero and two respectively. A five-flow with these data exists precisely under the following conditions.

- Each $`B`$ vertex sees both exterior colors. Its marked edge must go to the unique neighbor of the minority color. The other two neighbors must mark their incidences of the corresponding crossing edges.
- No exterior vertex is hit twice by these majority requirements.
- After deleting all hit vertices from $`G[A\cup C]`$, the remaining graph has a perfect matching.

Indeed a $`B`$ vertex can mark only a crossing edge; the unique predecessor of its exponent among its neighbors therefore occurs exactly once. This determines its exponent and all crossing marks. The untouched exterior vertices must pair their remaining marks on ordinary edges, where any perfect matching gives the correct opposite endpoint residues. This test is for the specified exterior coloring; different components of the exterior may be recolored independently. Necessarily $`|A|=|C|`$, exactly half of the vertices of $`B`$ have each majority color, and $`|B|`$ is even and at most $`|V|/3`$. The first two claims follow from the opposite-type count identities, and the last bound follows from the two distinct hit vertices per member of $`B`$.

The Petersen graph admits no flow with an independent exponent-parity bank. Such a bank would have even size at most two and deleting it would leave a bipartite graph. But every pair of vertices belongs to a pentagon whose complementary five vertices are another pentagon. In the model on two-subsets of a five-set, with disjointness as adjacency, the cycle $`12,34,15,23,45`$ has this property and contains both an intersecting and a disjoint pair. Relabeling the five elements reaches any pair. The obstruction applies to this sector even though the Petersen graph has five-flows.

## Triangle expansions characterize the independent-bank sector exactly

Let $`H`$ be a connected simple cubic graph and replace each vertex by a triangle, attaching its three incidences to the three distinct triangle vertices. The expansion has a five-flow with an independent odd-exponent bank if and only if $`H`$ is bipartite. In the bipartite case the exact number of these flows is
```math
                  2\sum_{M\text{ perfect matching of }H}2^{c(H-M)} .
```
This is twice the number of proper three-edge-colorings with named colors.

Every triangle must contain one vertex of the bank $`B`$, because its exterior is bipartite and $`B`$ is independent. The other two triangle vertices have opposite exterior colors. The seam neighbor of its $`B`$ vertex belongs to the exterior and has the same color as one of the two inside neighbors. Call the latter $`y`$ and the other $`z`$. The two forced majority hits from this $`B`$ vertex land at $`y`$ and at the far end of its seam. Counting all triangles, every exterior vertex must be hit exactly once. Each $`z`$ must therefore be hit from an external $`B`$, and each $`y`$ is already hit internally. On contracting the triangles, the seams from a $`B`$ vertex to a $`z`$ form a directed two-factor of $`H`$ with one entrance and one exit at each base vertex. The remaining seams join $`y`$ vertices and form a perfect matching $`M`$. Along a directed seam from triangle $`i`$ to triangle $`j`$, $`y_i`$ has the same color as $`z_j`$, which is opposite to $`y_j`$. Along a remaining seam, $`y_i`$ and $`y_j`$ must also have opposite colors. The colors of the $`y`$ vertices therefore give a proper bipartition of $`H`$.

Conversely, choose a proper two-coloring of a bipartite $`H`$, a perfect matching $`M`$, and an orientation of each circuit of $`H-M`$. Every triangle uses the outgoing port as $`B`$, the incoming port as $`z`$, and the matching port as $`y`$. Give $`y`$ its base vertex color and $`z`$ the opposite color. The preceding hit rules now hold at all triangles with no residual unmatched vertices, producing a unique flow. The choices can all be recovered from the flow, which proves the count. A cubic bipartite graph has a perfect matching by Hall's theorem. Nonbipartite three-edge-colorable bases give unbounded flowable expansions with no independent parity bank, since a three-edge-coloring extends over each triangle. They have girth three; the fixed-sector obstruction does not resolve the five-flow conjecture.

The [exact checker](verify_singly_marked_cut.py) compares the root and parity test with direct flow enumeration on all ordered banks of the cube and Petersen graph. It also checks the prescribed-square count and the independent-bank obstruction on triangle expansions.
