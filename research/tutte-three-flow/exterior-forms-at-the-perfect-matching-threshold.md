# Exterior forms at the perfect matching threshold

Let $`V`$ be a vector space of dimension $`n=kr`$ over the rationals or reals. For a subspace $`W\subseteq\bigwedge^k V`$, suppose that wedging any $`r`$ members of $`W`$ gives zero. Then
```math
             \dim W\le\binom{kr-1}{k}.
```
For $`r\ge3`$ equality holds precisely for the subspaces $`W=\bigwedge^k H`$ with $`H`$ a hyperplane of $`V`$. In particular, when the generators of $`W`$ are exterior products of groups of $`k`$ columns, equality and collective full column rank among the nonzero generators already ensure a nonvanishing product of $`r`$ physical groups. The ternary-flow repair has $`k=3`$, and the five-flow repair has $`k=5`$. The count concerns a fixed signed repair problem in which the imbalance $`r`$ may vary with the graph.

## Leading monomials and set partitions

Choose a basis $`e_1,\ldots,e_n`$ and order the degree-$`k`$ exterior monomials $`e_I`$ by the sum of distinct binary weights $`2^i`$ of their indices. Row reduction gives $`\dim W`$ distinct leading $`k`$-sets, with the leading term taken to be the greatest. If $`r`$ leading sets partition the coordinates, the corresponding $`r`$ forms have nonzero product. Their leading terms use every coordinate once. Replacing any of them by a lower term strictly decreases the total weight, so no other nonzero term can use every coordinate once. Therefore every partition into $`r`$ sets of size $`k`$ meets the family of missing leading sets. A random uniform partition contains on average $`r`$ times the fraction of all $`k`$-sets that are missing. At least $`\binom{n}{k}/r=\binom{n-1}{k-1}`$ must be missing, proving the bound.

At equality each partition contains exactly one missing set. For $`r\ge3`$ any two disjoint $`k`$-sets extend to a partition. Hence the missing sets are pairwise intersecting and have size $`\binom{n-1}{k-1}`$. As $`n>2k`$, the equality case of Erdős–Ko–Rado says that they are all the sets through a single coordinate, say $`v`$. [Erdős–Ko–Rado and its equality case](https://assets.cambridge.org/97811071/28446/excerpt/9781107128446_excerpt.pdf#page=1).

## Recovering the hyperplane from the coefficients

Write $`H_0`$ for the span of the remaining coordinates and $`u=e_v`$. Projection of $`W`$ onto $`\bigwedge^k H_0`$ is an isomorphism, since all the monomials there are pivots. For a linear map $`\Phi:\bigwedge^k H_0\longrightarrow\bigwedge^{k-1}H_0`$ the lift of $`a`$ to $`W`$ therefore has the form $`a+u\wedge\Phi(a)`$.

Fix a $`k`$-set $`I`$ and a $`(k-1)`$-set $`J`$ in the coordinates of $`H_0`$. If $`J\not\subset I`$, there are at least two elements of $`I\setminus J`$. Partition the complement of $`J`$ in $`H_0`$ into $`r-1`$ sets of size $`k`$, placing two of these elements in distinct parts. Wedge the lift of $`e_I`$ with the lifts of the parts. Every potentially nonzero top term must use $`u`$ exactly once. If $`u`$ comes from a part, an overlap of $`I`$ with another part persists, so that term vanishes. The only surviving coefficient, up to sign, is the coefficient of $`e_J`$ in $`\Phi(e_I)`$. It must be zero.

Write $`\iota_i`$ for contraction with the $`i`$-th coordinate functional. We have shown
```math
            \Phi(e_I)=\sum_{i\in I} f_{i,I}\,\iota_i(e_I).
```
For two $`k`$-sets $`I,I'`$ meeting just at $`i`$, partition the remaining coordinates into $`r-2`$ sets of size $`k`$. In the wedge of the lifts of these $`r`$ monomials only the terms removing $`i`$ from $`I`$ or $`I'`$ can survive. Their signs differ because replacing the common coordinate $`e_i`$ in both monomials by $`e_i+u`$ gives canceling terms, since the resulting wedges still repeat that vector. Thus $`f_{i,I}=f_{i,I'}`$. For fixed $`i`$ the graph on the $`(k-1)`$-sets omitting $`i`$, joining disjoint sets, is connected. Indeed sets differing in one coordinate have a common disjoint $`(k-1)`$-set because the available ground set has $`kr-2>2(k-1)`$ elements. Single-coordinate replacements connect all sets. The case $`k=1`$ follows directly since a codimension-one subspace of $`V`$ is a hyperplane.

It follows that $`\Phi`$ is contraction with one functional $`f\in H_0^*`$. The image of $`\bigwedge^k H_0`$ under the exterior power of $`x\mapsto x+f(x)u`$ is exactly the graph of $`u\wedge\Phi`$, by multilinearity and $`u\wedge u=0`$. This is $`\bigwedge^k H`$ for the image hyperplane $`H`$. Conversely every such space has the stated dimension and its top products vanish.

A nonzero product of $`k`$ columns in $`\bigwedge^k H`$ has all its columns in $`H`$, as contraction with a functional defining $`H`$ shows by independence of the columns. Thus failure at equality in the flow applications leaves a single hyperplane containing every individually viable group of columns. Above the bound, or at equality with full collective rank, multilinearity extracts a nonzero product of original groups. This last extraction does not require the row-reduced forms themselves to be decomposable.

## Finitely many decision problems at fixed imbalance

In a one-sided flow repair let $`q=kr`$, and start with one fixed choice of $`k`$ quota slots at every candidate vertex. Within a vertex all slots see exactly the same physical edges, so any particular set of the correct size gives the same flow-existence decision. Keep a basis from the family of candidate $`k`$-fold exterior products in dimension $`q`$. It uses at most $`h=\binom{q}{k}`$ physical vertices. Multilinearity preserves whether $`r`$ of them have nonzero product. If the candidate span is zero the decision is immediate for $`r\ge1`$.

For the single repair decision one can now discard all scalar matrix entries, including entries in a rational function field. Label the retained vertices and keep the truth value for each $`r`$-subset according to whether its $`q`$ slots form a basis of the dual quota matroid. Each entry can be recovered by a physical bipartite matching test after deleting the named slots. Padding with unusable vertices gives at most
```math
                          2^{\binom{h}{r}}
```
different tables at fixed $`k,r`$. These are finite combinatorial data for the repair problem, and each successful entry specifies actual vertices of the original graph. This bound leaves open whether a conjectural counterexample can always be addressed with bounded imbalance and one-sided corrections. [Three-flow quota slots](A-SUM-OF-SQUARES-FOR-THREE-FLOWS-AND-BOUNDED-ONE-SIDED-CORRECTIONS.md). [Representative five-slot groups in five-flow PR #1236](https://github.com/1337isnot1337/solved-conjectures/pull/1236/files#diff-caa4b12119898e357308f7f239353f65f17c7653f92219f2f5c9b319bea8eec8).
