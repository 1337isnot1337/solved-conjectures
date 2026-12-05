# Counting three-flows by odd orientations of a matching complement

Let $`H`$ be a connected loopless four-regular multigraph of even order $`n=2m`$, and obtain $`G`$ by adding an arbitrary perfect matching $`M`$. Parallel edges keep their identities. If the all-ones edge vector of $`H`$ lies in the binary span of its triangles and parallel-edge digons, then $`G`$ admits at least $`2^{m+2}`$ nowhere-zero ternary flows. In particular this holds for the line graph of any connected simple cubic graph with an even number of edges, with **any** perfect matching added. For an edge decomposition into triangles there is a linear-time construction below.

More generally, failure of the paired-sign construction from [the simultaneous contraction theorem](SIMULTANEOUS-MATCHING-CONTRACTIONS-AND-SMALL-BONDS.md#the-perfect-matching-specialization-and-its-limitation) forces four odd vertex sets partitioning $`G`$. Between these sets the matching alone supplies two opposite pairs of connections, ordinary edges alone supply the other four, and **all six edge counts are odd**. The count below distinguishes forced cancellation from a partition that merely permits it. Full flow counts may also include orientations with a different pattern at $`M`$.

## An exact formula with one term per union of matched pairs

Choose a uniformly random orientation of $`H`$ with odd outdegree at every vertex. There are $`2^{n+1}`$ such orientations. Starting from arbitrary directions, reversing an edge toggles the parity at both ends. The incidence matrix of a connected graph over $`\mathbb F_2`$ has rank $`n-1`$, and the total prescribed parity agrees with $`|E(H)|=2n`$ since $`n`$ is even. Write $`h_v=(d^+(v)-1)/2\in\{0,1\}`$. If $`h_u+h_v=1`$ for every $`uv\in M`$, direct each matching edge from the endpoint with $`h=1`$ to the endpoint with $`h=0`$. The resulting outdegrees four and one balance modulo three. Call these flows compatible with $`M`$, and distinguish simultaneous reversal.

For a union $`W`$ of matched pairs let $`c(W)`$ be the expectation of $`(-1)^{\sum_{v\in W}h_v-|W|/2}`$. Expanding the product of the $`m`$ indicators for opposite endpoint values gives the number of compatible flows

```math
                 N(H,M)=2^{m+1}\sum_W c(W).                    \tag{OF1}
```

Both constant shores have coefficient one, since exactly $`m`$ vertices have outdegree three. The coefficients of complementary shores agree. To calculate any other term, contract the individual connected components of $`H[W]`$ and $`H[V\setminus W]`$ to get a connected bipartite multigraph $`J`$ of boundary edges, discarding loops. Write $`p=|\partial_H W|`$ and $`k=|V(J)|`$. Let $`A`$ be its left-by-right biadjacency matrix reduced modulo two. Let $`a,b`$ give the parities of the original component orders on the left and right. All linear algebra on these data is binary. Then

```math
 c(W)=\begin{cases}
  2^{k-1-\mathrm{rk}_2 A-p/2}(-1)^{b^T y},
       &Ay=a,\quad A^Tx=b\text{ are solvable},
  \\ 0,   &\text{otherwise}.
 \end{cases}                                                   \tag{OF2}
```

Any solution $`y`$ gives the indicated sign, as $`b`$ belongs to the row space.

To prove the formula, encode a boundary edge by one if it is directed left to right, and write $`z`$ for the binary vector of boundary choices. For each vertex $`C`$ of $`J`$ its boundary degree $`d_C`$ is even. The number of internal edges of its physical component is $`2|C|-d_C/2`$. Thus $`z`$ has prescribed incidence parity $`\beta_C=|C|+d_C/2`$ at $`C`$. On the right, replacing outgoing by incoming incidences preserves parity since $`d_C`$ is even. These are all restrictions: each connected interior realizes any compatible vertex parity vector, with the same number of choices. Therefore the boundary vector is uniform on the $`2^{p-k+1}`$ solutions of these incidence equations.

The ordinary outdegree sum on $`W`$ is $`2|W|-p/2+|z|`$, where $`|z|`$ counts the ones. Consequently the sign being averaged equals $`\mathrm i^{|z|-p/2}`$. Insert the binary Fourier indicator for each incidence equation. For a set $`T`$ of component vertices each boundary factor is $`1+\mathrm i`$ or $`1-\mathrm i`$ according as its ends have equal or different membership in $`T`$. After dividing by $`2^{p-k+1}`$ and the $`2^k`$ indicator denominators, the resulting sum is

```math
     2^{-p/2-1}\sum_{T\subseteq V(J)}
               (-1)^{\beta(T)+|\partial_J T|/2}
      =2^{-p/2-1}\sum_{x,y}(-1)^{a^Tx+b^Ty+x^TAy}.            \tag{OF3}
```

Indeed $`|\partial_J T|/2=\sum_{C\in T}d_C/2-|E(J[T])|`$. Summing over $`x`$ first enforces $`Ay=a`$. The remaining linear character is constant on its solution coset precisely when $`A^Tx=b`$ is solvable, yielding (OF2). For a physical bond with both shores unions of matched pairs this gives $`c(W)=2^{1-p/2}>0`$, since both components have even order.

## A four-part obstruction and a sufficient width condition

If $`c(W)<0`$, take solutions $`x,y`$ from (OF2). Now $`a^Tx=x^TAy=b^Ty=1`$. Split the left and right component sets by their respective bits. Each of the four resulting vertex groups has odd physical order, since $`W`$ and its complement both have even order. Ordinary edges between groups go only left to right. The count from the two bit-one groups to one another is odd. Every component vertex of $`J`$ has even degree, forcing all four left-to-right bundle sizes to be odd. Matched edges remain on their own side, and the two parts of that side each have odd order. Hence the matching edges between those two parts also have odd multiplicity.

In particular exclusion of this partition makes every term nonnegative and yields $`N(H,M)\ge2^{m+2}`$. A sufficient condition independent of $`M`$ is that in each partition into two even-order shores at least one side has only even-order connected components. In this case, one of $`a,b`$ vanishes, so every nonzero coefficient in (OF2) is positive. If $`H`$ is four-edge-connected, $`2p\ge4k`$ for every nontrivial shore. A negative term also has $`\mathrm{rk}_2 A\ge1`$, so $`|c(W)|\le1/4`$. With both constant terms equal to one, a zero count requires at least four distinct negative partitions up to complementation.

There is a minor test when a side may have odd components. For each $`W`$ form the physical contraction $`L_W`$ whose bags are the connected components on the two sides in $`H`$. Keep ordinary crossing edges and matching edges between different bags. If $`c(W)<0`$, give its bags the four labels just obtained. Contract each connected same-label component of $`L_W`$, delete loops, and reduce each parallel multiplicity modulo two by deletions. Into each of the two opposite-side labels, the degree from a new bag has the parity of its original order: this holds for each of its old bags by $`Ay=a`$, $`A^Tx=b`$ and even total ordinary boundary degree, and survives summation. Into the same-side other label it has that parity too by the perfect matching, as all same-label matching neighbors were contracted. The four fibers each have an odd number of odd bags. Thus the projection of this simple minor to $`K_4`$ is an oddomorphism: at each vertex the three neighbor-fiber counts all have the same parity, and each fiber contains an odd number of vertices with odd counts. By Neuen's treewidth theorem, the minor has treewidth at least three. Hence $`N(H,M)\ge2^{m+2}`$ if every $`L_W`$ has treewidth at most two. The original four labels can each contain several disconnected bags. [Neuen, *Homomorphism-Distinguishing Closedness for Graphs of Bounded Tree-Width*, Definition 4 and Corollary 13](https://drops.dagstuhl.de/storage/00lipics/lipics-vol289-stacs2024/LIPIcs.STACS.2024.53/LIPIcs.STACS.2024.53.pdf#page=8).

## The cut-space rank and a weighted cancellation test

The same coefficient for a disconnected matching complement with even-order components was proved in the [trail formula (TL3)–(TL4)](THREE-INTEGRAL-LIFTS-AND-TRAILS-ON-THE-MAGNITUDE-TWO-EDGES.md#an-exact-count-with-a-prescribed-magnitude-two-set). In (OF2) keep isolated component vertices in $`J`$ and replace $`k-1`$ by $`k-c`$, where $`c=c(H)=c(J)`$. The number of odd orientations is then $`2^{n+c}`$. An odd-order component prevents this orientation because its even edge count cannot equal the sum of an odd number of odd outdegrees.

There is an intrinsic expression for the magnitude of every nonzero coefficient. For the binary incidence matrix $`D`$ of $`J`$, the radical of the edge dot product on its cycle space is $`\ker D\cap\mathop{\mathrm{im}}D^{\mathsf T}`$. Since all degrees of $`J`$ are even, $`DD^{\mathsf T}`$ has zero diagonal blocks and off-diagonal blocks $`A,A^{\mathsf T}`$. Its rank is $`2\mathrm{rk}_2 A`$. Subtracting the $`c`$-dimensional kernel of $`D^{\mathsf T}`$ from the dimension of $`\ker(DD^{\mathsf T})`$ gives radical dimension $`k-2\mathrm{rk}_2 A-c`$. Thus the restricted dot product has rank
```math
                      R(W)=p-2(k-c-\mathrm{rk}_2 A).
```
A surviving coefficient has magnitude $`2^{-R(W)/2}`$. On an ordinary bond of connected $`H`$, this rank is $`p-2`$.

For connected $`H`$ let $`\mathcal B`$ consist of nonempty proper unions of pairs with ordinary bond boundary. If the strict paired lift fails, its negative terms must pay for the two constant terms and every positive bond contribution. In particular
```math
              \sum_{W:\ c(W)<0} 2^{-R(W)/2}
                \ge 2+\sum_{W\in\mathcal B} 2^{1-|\partial_H W|/2}.
```
Both orientations of each cut are counted. A strict reverse inequality guarantees a full ternary flow on the original graph. Failure of the strict construction itself can occur even when allowing divergences of magnitude four gives a full lift on the same matching. [Physical example](CIRCULAR-MATCHING-CUTS-AND-THE-LIMIT-OF-STRICT-DIVERGENCE-TWO.md#a-matching-where-larger-divergences-are-necessary).

The [exact orientation replay](verify_matching_cut_fourier.py) compares the signed coefficients with enumeration on 120 quartic graphs, checks the local four-color quotient for all 130 negative coefficients, and separately tests disconnected ordinary graphs of even and odd component orders.

## An arbitrary matching on a graph generated by triangles

For fixed $`W`$, the parity of the contribution to each entry of $`A`$ is linear in the indicator vector of a subset of ordinary edges, keeping the components of the full $`H`$ fixed. A triangle crossing $`W`$ contributes two edges to the same component pair, since its two same-side vertices are adjacent. A crossing digon also contributes two edges to one pair. Therefore, if the indicator of all edges of $`H`$ lies in the binary linear span of these vectors, $`A=0`$ for every $`W`$ and every matching. Each coefficient is zero or positive. This proves the stated lower bound; span membership can be tested by binary elimination. Only the span membership of this single vector is required.

When the ordinary edges partition into triangles there is a direct construction. Each physical vertex lies on two triangles. Form a connected cubic multigraph $`F`$ with one vertex per triangle and one edge for each physical vertex, joining its two triangles. It has $`n`$ edges and $`2n/3`$ vertices. The triangles from the stars of any connected simple cubic $`F`$ give the converse construction of its line graph. Orient $`F`$ with odd indegrees by the binary incidence equations, for instance by correcting parities along a spanning tree. This is possible since $`n`$ and $`2n/3`$ are even. Each edge is designated at its head. At a vertex of indegree one, pair its two outgoing edges. These pairs form a perfect matching $`P`$ on the physical vertices since each edge of $`F`$ has one tail.

Mark opposite values zero and one alternately along each even cycle of $`P\cup M`$, counting parallel matching edges separately. At a vertex of indegree three, orient its physical triangle cyclically. At a vertex of indegree one, orient its triangle transitively with the incoming edge of $`F`$ as its middle physical vertex. Assign ordinary triangle outdegrees zero and two to the other two vertices according to their opposite values. Each physical vertex gets one outward edge from its head triangle and zero or two from its tail triangle. This gives the required odd outdegrees with opposite values on $`M`$. Finding the parity orientation, the two matchings' cycles and the triangle directions takes linear time given the decomposition.

There are $`2^{n/3+1}`$ parity orientations of $`F`$. Exactly $`n/6`$ triangle vertices have indegree three, by the indegree sum. Their cyclic orientations are independent, and $`P\cup M`$ contributes at least two sign choices. Different choices give different physical flows. The orientations of the triangles recover which physical vertices are middle at transitive triangles or neutral at cyclic triangles, hence recover the heads of the original $`F`$ edges. The ordinary outdegrees recover the bit choices. This gives the same $`2^{n/2+2}`$ lower bound directly. The result concerns matching augmentation; other triangle-based flow criteria include the theorem for four-edge-connected graphs with a spanning triangle-tree. [Li, Li and Wang, *Spanning Triangle-Trees and Flows of Graphs*](https://www.lijiaao-dm-nk.com/pdf/pub/Jiaao23_Triangle-trees_GC20.pdf).

## A positive example beyond the universal cut bound and a sharp sign obstruction

Take $`H=C_8^2`$, joining cyclic positions at distance one or two. If both shores are disconnected in $`H`$, each color of the underlying cycle must have at least two gaps of length at least two, since a one-vertex gap is crossed by a distance-two edge. This consumes all eight vertices. The cyclic runs consequently have lengths $`2,2,2,2`$, giving only even components. Thus every added perfect matching has at least 64 compatible flows. For $`M=\{03,15,26,47\}`$, the resulting graph is simple and five-edge-connected. Every nonsingleton cut with nonsingleton complement has ordinary width at least six: a contiguous interval has two unit and four distance-two crossings, and a cut with at least four unit crossings either has at least two distance-two crossings or consists of a whole parity class and has eight unit crossings. The transversal $`\{1,2,3,4\}`$ has six ordinary crossing edges while the all-sign criterion requires eight. Formula (OF2) here gives eight zero terms for one or three pairs, six terms equal to $`1/16`$ for two pairs, and the two constant terms. Thus the matching has **76** compatible flows.

For an opposite example take four copies of $`K_5`$ with one edge deleted in each. Use their two resulting degree-three owners for the attachments to preceding and succeeding blocks along a four-cycle. The ordinary graph $`H`$ is connected and four-regular. Add all five edges of a matching between the first and third blocks and another matching between the second and fourth. The resulting graph is simple, quintic and four-edge-connected. Splitting two blocks costs at least six ordinary edges. Splitting just one costs at least three ordinary edges and at least one matching edge to its intact partner. With all blocks intact, the quotient is a four-cycle with its two diagonals of multiplicity five and has minimum cut four. Take $`W`$ to be the first and third blocks. Each of the four component orders is odd, $`J=C_4`$ and $`A`$ is the two-by-two all-ones matrix. Its coefficient is exactly minus one by (OF2). Thus the corresponding parity test fails for *every* odd orientation of $`H`$. This graph obstructs lifting with the specified compatibility condition on its perfect matching.
