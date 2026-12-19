# Commuting matrices on a sequence of graphs of growing girth

[Main argument](PROOF.md) · [Integer polynomial matrices](POLYNOMIALS.md)

Fix $`d\ge3`$, put $`z=d-1`$, and consider simple $`d`$-regular graphs with adjacency matrices $`A_n`$ and girth tending to infinity. The subscript denotes the number of vertices along a sequence. Let $`E_n`$ be symmetric nonnegative **integer** matrices commuting with $`A_n`$ and having row sums at most a fixed $`M`$. Loops in the second relation are allowed.

Write $`W_j`$ for the monic integer polynomials that count nonbacktracking walks of length $`j`$ on a $`d`$-regular graph. Thus $`W_0=1`$, $`W_1=X`$, $`W_2=X^2-d`$ and $`W_j=XW_{j-1}-zW_{j-2}`$ for $`j\ge3`$. On the regular tree $`W_j(A)`$ is the distance-$`j`$ matrix.

**Lemma.** Pass to a subsequence. There are symmetric matrix polynomials
```math
L_n(t)=\sum_{j=0}^R W_j(t)S_{j,n}
```
of order $`n`$, where $`R`$ is fixed and the $`S_{j,n}`$ are symmetric nonnegative integer matrices with uniformly bounded row sums. There are polynomials $`p_k`$ for all integers $`k\ge0`$ such that
```math
\frac1n\mathop{\mathrm{tr}}L_n(t)^k\longrightarrow p_k(t)
```
coefficientwise. For every polynomial $`f`$,
```math
\lim_n\frac1n\mathop{\mathrm{tr}} f(A_n)E_n^k
=\int f(t)p_k(t)\,d\rho(t),
```
where $`\rho`$ is the spectral probability measure of the infinite $`d`$-regular tree at a vertex. Thus each limiting conditional moment of the second matrix is modeled by a trace at the **scalar** parameter $`t`$.

## 1. A rooted limit

Give each graph both edge relations, with the second relation labeled by its positive entries. Use a uniform root. The union has bounded degree, with finitely many labels. For each fixed radius only finitely many rooted balls occur. A diagonal subsequence gives convergence of all their probabilities. These consistent laws define a random rooted locally finite graph, taking the connected component of the root in the union. For example, sample successive extensions using the conditional probabilities of the next ball. The adjacency relation alone has components that are infinite $`d`$-regular trees. Denote the two limiting matrices by $`A,E`$. The relation $`AE=EA`$ is local and holds throughout the limit.

We use the mass-transport identity. For a nonnegative measurable rule $`m(x,y)`$ determined by the graph with two specified vertices and invariant under isomorphism,
```math
\mathbb E\sum_y m(o,y)=\mathbb E\sum_x m(x,o)
```
at the random root $`o`$. For rules on bounded balls with vertices a bounded distance apart this follows by summing in each finite graph and passing to the limit. At bounded distance the two finite measures on doubly rooted graphs therefore agree on the generating cylinder sets. Uniqueness of measures and then monotone convergence give the assertion in general. In particular, a measurable vertex property holding almost surely at the root holds almost surely everywhere, by transporting the indicator of failure to all vertices at distance at most $`r`$, for each $`r`$.

Write $`T,T'`$ for adjacency trees and $`C=E_{T,T'}`$ for the block with rows in $`T`$, columns in $`T'`$. Then $`A_T C=C A_{T'}`$. Its row-sum function on $`T`$ is bounded, integer valued and harmonic, as follows by summing this identity over columns. It attains its maximum and hence is constant. The same holds for column sums. In particular each tree has at most $`M`$ trees with nonzero block, counting itself if appropriate. This is a symmetric relation. The tests below involving trees are measurable, since membership in the same tree is a countable union of finite path tests.

## 2. A bounded commuting kernel inside one tree

We first prove a radiality fact. On the tree containing the root suppose there is an equivariantly specified real kernel $`D`$ commuting with that tree's adjacency, with uniformly bounded row square sums. We can also mark a member of a finite nonempty set of choices attached to the **whole tree**, chosen uniformly and kept fixed on moving the root within the tree. Examples are a neighboring tree or a closed walk of prescribed length through the trees beginning at the root tree. If the set is empty, use a dummy mark and the zero kernel.

Start a random nonbacktracking path along adjacency edges at the root, choosing the first neighbor uniformly and each next step uniformly among the $`z`$ choices. This path is stationary under a shift of its initial vertex with the graph rerooted accordingly. In fact mass transport along one edge interchanges the two ends of a uniform directed edge, and the nonbacktracking transition preserves its law. The mark has the same conditional law at both ends. Given a segment of positive length, we can extend backwards uniformly among the $`z`$ permitted neighbors, independently of the forward extension. These assertions follow also by counting oriented paths, reversing those rooted at their terminal end.

On a path $`x_0,\ldots,x_{j+1}`$ put
```math
H_j=D(x_1,x_{j+1})-D(x_0,x_j).
```
Commutation at $`(x_0,x_{j+1})`$ gives
```math
H_j=z\,\mathbb E[H_{j+2}(x_{-1},x_0,\ldots,x_{j+1},x_{j+2})\mid
  \text{marked graph and original segment}].
```
Indeed the two extra sums are over neighbors of the endpoints outside this segment. Conditional Cauchy–Schwarz and stationarity give $`\mathbb E H_j^2\le z^{2s}\mathbb E H_{j+2s}^2`$ for each $`s\ge1`$. For $`l\ge1`$ we have
```math
\mathbb E H_l^2\le
\frac4{d z^{l-1}}\,\mathbb E\sum_{\mathrm{dist}_T(o,v)=l} |D(o,v)|^2.
```
The expected sum on the right tends to zero by dominated convergence. With $`l=j+2s`$ the exponential factors cancel. Therefore $`H_j=0`$ almost surely.

All finite choices of paths and marks have positive conditional probability, so by mass transport the shift equality holds on every such path for every mark, simultaneously for countably many $`j`$. It makes $`D`$ constant on ordered pairs at any one distance in a tree. For two length-$`j`$ paths starting at the same vertex, prepend a common length-$`j`$ path whose last edge avoids their two first edges. This is possible for $`d\ge3`$. Shifting $`j`$ times proves equality, and shifting once along an edge makes the value independent of the initial vertex. Distance zero follows directly. The constants may depend on the tree and mark.

## 3. A block is an integral distance polynomial times a tree isomorphism

For each nonzero block $`C=E_{T,T'}`$ mark $`T'`$ and apply Section 2 to $`CC^*`$ on $`T`$. It commutes with adjacency and has row sums at most $`M^2`$. Apply the same fact in reverse. Almost surely, simultaneously for all nonzero blocks,
```math
CC^*=a(A_T),\qquad C^* C=b(A_{T'})
```
for polynomials with nonnegative integral coefficients in the $`W_j`$ basis. Indeed a nonzero coefficient at positive distance $`j`$ would require $`d z^{j-1}\le M^2`$, so the range is uniformly bounded. The two polynomials coincide, since $`(a-b)(A_T)C=0`$. No nonzero finitely supported vector on the tree is killed by a nonzero polynomial in adjacency. Choose an outermost point of its support relative to a root and extend outwards by the degree of the polynomial. Only the leading term from that point contributes there.

Let $`l`$ be the common degree. It is the largest distance between two vertices in one column support, and also the analogous maximum for rows. Moreover **every** pair of vertices at distance $`l`$ occurs together in some column support, by nonnegativity and the nonzero coefficient of $`W_l`$. A finite subset of a tree with diameter $`l`$ has a unique center, the midpoint of any diametrical path. It lies in the closed ball of radius $`l/2`$ about that midpoint in the metric tree. This follows by projecting other vertices to the path. The midpoint is a vertex or the middle of an edge according to parity.

Fix $`l`$. Let $`q_l(T)`$ be the number of trees $`T'`$ with a nonzero block from $`T`$ of this degree. A tree can count itself. The relation on trees is symmetric by the equality of the two polynomials.

* If $`l`$ is odd, in each such block every edge of $`T`$ is the center of at least one full-diameter column, by extending the edge to a path of length $`l`$. From the two endpoints of its center edge send mass $`1/2`$ each to the column vertex in $`T'`$, for each full-diameter column. The root sends at least $`(d/2)q_l(T)`$ and receives at most $`q_l(T)`$. Since $`d>2`$, mass transport excludes these blocks.
* If $`l=2r`$, every vertex of $`T`$ is the center of at least one full-diameter column in each such block. Send one unit from its center to each such column vertex. The root sends at least $`q_l(T)`$ and receives at most $`q_l(T)`$. Equality in expectation gives equality almost surely at every vertex. Thus each column has full diameter and there is **exactly one** column per center, separately in every block.

Write $`s:T'\to T`$ for this bijection from column vertices to centers. The column at $`y`$ is supported within radius $`r`$ of $`s(y)`$ and is positive on that entire sphere. Indeed each sphere vertex is the end of a path of length $`2r`$ centered at $`s(y)`$, so it must lie in the unique column there. This also holds for $`r=0`$.

To check that $`s`$ preserves adjacency, the column at $`y`$ of $`A_T C`$ is supported within radius $`r+1`$ of $`s(y)`$. It equals the sum of the columns indexed by the neighbors of $`y`$. A center at distance at least two would contribute a positive entry beyond radius $`r+1`$ by extending away from $`s(y)`$. Thus the distinct neighboring columns have distinct neighboring centers. Both trees have degree $`d`$, so $`s`$ is an isomorphism.

Let $`S`$ be its permutation matrix. The kernel $`C S^*`$ commutes with $`A_T`$ and has finite range. It is radial by Section 2 with $`T'`$ marked, since the center rule is equivariant. Hence
```math
C=\left(\sum_{j=0}^R b_j(T,T') W_j(A_T)\right) S,
\qquad b_j(T,T')\in\mathbb Z_{\ge0}.
```
Here $`R`$ can be chosen uniformly from the bound on $`l`$. Applying the same reasoning to the transpose shows that the reverse isomorphism is the inverse and the coefficients are symmetric. Indeed the transpose already has this form with inverse isomorphism, identified uniquely by the centers.

The isomorphisms are consistent around every finite closed walk of trees with nonzero successive blocks. Mark such a walk of a specified length beginning at the root tree. The composite is a tree automorphism. Its permutation matrix is radial by Section 2 and must be the identity, since no sphere of positive radius has just one element. There are only countably many lengths. This includes loops.

## 4. Finite polynomial matrices

There is a bounded-radius rule that recovers the $`b_j`$ on the identified pairs of vertices, using only the two labeled edge relations. For each column vertex $`y`$, partition the vertices $`u`$ with $`E(u,y)>0`$ by adjacency-tree distance at most $`2R`$. On the limit graph this groups precisely the vertices in each individual tree, since each block column has diameter at most $`2R`$ and different trees have infinite adjacency distance. In each group find its center $`x`$, read the values on the spheres about $`x`$ within its radius (including zeros), and set $`S_j(x,y)=b_j`$. Use zero outside these pairs.

Use the same rule in the finite graphs. Discard a column if the relation fails to partition, or if the groups lack unique vertex centers of radius at most $`R`$ or fail the sphere description. Replace each pair of opposite entries by its minimum to ensure symmetry. All tests inspect a bounded ball, for $`R`$ fixed, and these conventions do not affect the limit. Column sums are bounded by $`M`$ before taking minima. The resulting $`S_{j,n}`$ have uniformly bounded row sums, and their joint local limit with adjacency is the one just described. An edge produced by the rule joins vertices a bounded distance apart in the original union.

On the limit graph, replace each identified pair in the block description by the scalar $`\sum b_j(T,T') W_j(t)`$. For a fixed root tree, multiply these scalar weights along walks of length $`k`$ that return to it and sum. Write the resulting polynomial as $`p_{k,o}(t)`$, taking value one for $`k=0`$. This sum has two descriptions.

1. It is the root diagonal of $`(\sum_j W_j(t)S_j)^k`$ because every closed walk of trees returns the identified vertex to itself.
2. The block of $`E^k`$ from the root tree to itself is $`p_{k,o}(A_T)`$. In each product of blocks the adjacency polynomials pass across the isomorphisms, whose composite cancels.

Taking expectations in the first description gives coefficientwise convergence of the finite normalized traces to $`p_k=\mathbb E p_{k,o}`$ by bounded local convergence. Multiply the second by $`f(A_T)`$ and take the expected root diagonal. The vertex spectral measure on every regular tree is $`\rho`$, so this gives exactly the mixed moment assertion. No assumption of a common finite quotient of the trees is needed.
