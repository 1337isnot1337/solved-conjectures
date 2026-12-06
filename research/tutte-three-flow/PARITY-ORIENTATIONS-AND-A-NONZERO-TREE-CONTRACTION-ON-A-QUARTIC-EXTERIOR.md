# Parity orientations and a nonzero tree contraction on a quartic exterior

Let $`H`$ be a connected loopless four-regular graph of even order with one socket at every vertex. Orient its ordinary edges so that every outdegree is odd. Such orientations exist: any prescribed outdegree parities on a connected graph are obtained by orienting a cotree arbitrarily and fixing the tree edges from the leaves inward, provided the parity sum agrees with the number of edges. Here both parities are even in total. Each vertex has outdegree one or three, and its ordinary integer divergence is $`2s_v`$ for $`s_v\in\{1,-1\}`$. Giving its outward socket the sign $`s_v`$ produces a physical ternary exterior flow.

Every resulting socket row is an equipartition, since the ordinary divergences sum to zero. Under the uniform distribution on these orientations the socket signs satisfy
```math
      \mathbb E\left(\sum_v a_v s_v\right)^2
         =\frac14\sum_{uv\in E(H)}(a_u-a_v)^2
```
for real coefficients $`a_v`$ when $`H`$ is three-edge-connected. The formula describes the induced distribution on socket rows, with multiplicities. It does not assert that every equipartition occurs. Over $`\mathbb F_3`$ the physical rows span the full balanced space as well. If $`S`$ is an independent set and $`H-S`$ is connected, the signs on $`S`$ are independent unbiased bits in this ensemble. Indeed, choose any odd local orientation on the four edges at each selected vertex. Their edge stars are disjoint. The prescribed parities on the remaining connected graph are consistent by the global parity condition, and every such choice has the same number of completions. This supplies all simultaneous sign prescriptions on $`S`$ by actual flows.

## Distinguishing the characters on edges

Fix one odd-outdegree orientation and use its directions as reference. All others reverse an even subgraph $`Y`$, that is, an element of the binary cycle space. The current on an ordinary edge $`e`$ in the fixed direction is the character $`\chi_e(Y)=(-1)^{\mathbf1_{e\in Y}}`$. More generally put $`\chi_D(Y)=(-1)^{|D\cap Y|}`$. Two edge sets give the same character precisely when their symmetric difference is a cut, by orthogonality of the binary cycle and cut spaces. Distinct characters are orthogonal both over the reals and over $`\mathbb F_3`$, since the order of the binary cycle space is a power of two. Three-edge-connectivity ensures all the single-edge characters are distinct and nonconstant.

The linear combination $`\sum_v a_v s_v`$ is half the sum of $`(a_u-a_v)\chi_e`$ over reference edges $`e`$ from $`u`$ to $`v`$. Orthogonality gives the second-moment formula. Over the ternary field the expression can vanish at every orientation only if $`a_u=a_v`$ on each edge. Connectedness leaves the constant functional, namely the total socket sum. This proves the span assertion.

## A certificate that restores the original tree

Let a tree of quintic vertices be reattached to these sockets. Its $`r`$ internal edges give bipartitions of the socket labels. Choose one side $`S_j`$ for each. Form a signed matrix with row $`j`$ and ordinary exterior edge $`e=uv`$ as column, in its reference direction:
```math
                   B_{j,e}=\mathbf1_{u\in S_j}-\mathbf1_{v\in S_j}.
```
Choose $`r`$ distinct exterior edges $`D`$. Suppose the square submatrix on these columns has nonzero permanent modulo three, and
```math
         |D\cap K|<|K|/2
```
for every nonempty cut $`K`$ of width at most $`2r`$. Then the original assembled graph has a nowhere-zero three-flow.

Indeed the original row restores when the product of its $`r`$ cut sums is nonzero over $`\mathbb F_3`$; the total sum is already zero. In the parity ensemble this product, multiplied by $`2^r`$, is the physical function
```math
                    \prod_j\sum_e B_{j,e}\chi_e .
```
Each term reduces to a character $`\chi_{D'}`$ with $`|D'|\le r`$ by removing even edge multiplicities. If its character agrees with $`\chi_D`$ and $`D'\ne D`$, the cut $`K=D\mathbin\triangle D'`$ has width at most $`2r`$ and at least half its edges in $`D`$. This contradicts the hypothesis. A term reducing to $`D`$ uses its $`r`$ distinct edges once each. The coefficient of this character is exactly the stated permanent. By orthogonality a nonzero coefficient implies a nonzero physical evaluation and hence an orientation restoring all original tree edges at once.

For example, if $`D`$ is a matching and every cyclic cut in $`H`$ has width greater than $`2r`$, it satisfies the cut condition. Each bond of width at most $`2r`$ has a tree shore on $`v`$ vertices, whose cut width in the quartic graph is $`2v+2`$ while at most $`v`$ chosen matching edges cross. Any cut is an edge-disjoint union of bonds: remove a bond contained in its support by symmetric difference and repeat. Another sufficient condition, independent of cyclic edge connectivity and $`r`$, is that the edges of $`D`$ lie one apiece on edge-disjoint cycles with a connected spanning graph left after deleting all those cycles. Each chosen crossing on a cycle has another crossing on that cycle and the spanning graph contributes one further edge on each nonempty cut. A permanent equal to $`\pm1`$ occurs in particular if each chosen edge joins sockets owned by the two incident vertices of its corresponding tree edge; its column then has just that one nonzero entry.

This tests an actual orientation of the specified exterior and tree. Finding such a set of columns, or another nonzero character, is not guaranteed by full linear span.

For instance, when the original tree has two vertices, its cut of the eight sockets is nontrivial. Any connected three-edge-connected quartic exterior has an edge across it, providing the one-column certificate. There are also simple four-edge-connected examples to which the criterion applies for arbitrarily long even-order paths. For a path on $`k\ge4`$ quintic vertices with $`k`$ even, choose a different socket for every incidence of an internal path edge. Each vertex has enough sockets to do this. Make each chosen pair for a path edge two vertices of an exterior triangle, adding one unused socket to complete that triangle. The remaining five sockets form a five-cycle. This gives a two-factor on all $`3k+2`$ exterior vertices. Add a Hamilton cycle that visits every two-factor component in the same order on three successive rounds, one new vertex per visit. Insert the remaining two vertices of the five-cycle into gaps between two different triangles in the first two rounds. This avoids all two-factor edges.

A cut splitting a two-factor component uses at least two edges of that component and at least two Hamilton edges. A cut respecting all components is traversed at least twice on each round of the Hamilton cycle, since every round visits every component and returns to the first component. This verifies four-edge-connectivity. Choosing the original specified edge in each triangle gives a diagonal matrix and edge-disjoint cycles, with the Hamilton cycle remaining connected. The certificate therefore restores this entire path at arbitrary order.
