# Wall subdivisions far from all nontrivial four- and five-edge cuts

Choose a loopless four-edge-connected multigraph without a nowhere-zero three-flow, first minimizing its vertex count and then its edge count. Write $`n`$ for its order. Let $`B`$ consist of the endpoints of the edges in all its nontrivial four- and five-edge cuts. A cut is nontrivial when each shore contains at least two vertices.

For integers $`r\ge0`$ and $`t\ge2`$, put

```math
s_r=352(4^{r+1}-1)/3,\qquad N(r,t)=2^{L_3(5(s_r+f(t)))}.
```

Here $`f(t)`$ is any integer treewidth threshold for the $`t\times t`$ grid minor and $`L_3`$ is the support-signature count below. If $`n>N(r,t)`$, a single component induced outside the closed radius-$`r`$ neighborhood of $`B`$ contains a $`t\times t`$ grid minor. It contains a subdivision of each subcubic wall that fits in this grid. When $`B`$ is empty the neighborhood is empty. Excluding one fixed wall subdivision from all such interiors at one fixed radius would therefore bound the order of the minimum counterexample. [Excluded grid theorem](https://arxiv.org/abs/1901.07944).

## Choosing the minimum graph

The original minimum is simple and has minimum degree at least five. If a vertex $`v`$ has degree at least six, Mader's theorem supplies two incident edges whose splitting preserves all local edge connectivities between vertices other than $`v`$. Four-edge connectivity excludes bridges and the degree exceeds three. Every proper cut except the cut isolating $`v`$ separates two vertices other than $`v`$. The remaining degree at $`v`$ is at least four. The split graph is therefore still four-edge-connected. A nonzero flow on it would lift by sending the replacement edge's value along the two-edge path through $`v`$. The graph has the same order and one fewer edge, contradicting the tie-break. Simplicity guarantees distinct endpoints for the split, and the source class permits any parallel edge created. Thus the chosen minimum is five-regular. [Original simplicity and minimum degree](UNIFORM-BOUND-ON-ORIGINAL-FIVE-CUTS.md). [Mader splitting, Theorem 2.3](https://cs.uwaterloo.ca/~lapchi/papers/ori.pdf).

## Tree decompositions supply distinct small-cut shore sizes

The boundary-support replacement theorem bounds the number of distinct proper shore sizes admitting an edge boundary of size at most $`w`$ by

```math
L_3(w)=\sum_{p=1}^{w}5^{2^{p-1}-1}\,2^{(2^p+2(-1)^p)/6}.
```

This bound applies to the original vertex minimum. Each application below counts cuts in that graph. [Support-signature theorem OI1](ISOPERIMETRIC-PROFILE-OF-A-MINIMUM-COUNTEREXAMPLE.md).

A carving decomposition is a subcubic tree with precisely the vertices of the graph as its leaves. Each tree edge partitions the leaves and its width is the number of graph edges crossing that partition. Suppose all widths are at most $`w`$. Suppress degree-two nodes, subdivide one edge to root the tree, and descend each time to a child with the most leaves. Each step retains at least half the current leaves and drops at least one. On reaching one leaf after $`h`$ steps, $`h\ge\lceil\log_2 n\rceil`$. The $`h`$ child sets have distinct proper sizes, each of boundary at most $`w`$. OI1 gives $`n\le 2^{L_3(w)}`$.

For a graph of maximum degree $`\Delta`$ and treewidth $`k`$, a carving decomposition of width at most $`\Delta(k+1)`$ follows directly from a width-$`k`$ tree decomposition. Choose a home bag for each vertex and attach its labelled leaf there. Resolve each bag node into a tree of maximum degree three with one attachment for each old incident edge and each home leaf. Prune unlabelled leaves and suppress degree-two nodes. At a cut through the replacement for bag $`D`$, an edge $`xy`$ whose endpoints both avoid $`D`$ cannot cross. The two bag subtrees for $`x,y`$ intersect at a bag containing $`xy`$, and their union is connected and avoids $`D`$. Both home bags lie in the same component of the original decomposition tree minus $`D`$. The same argument with either endpoint bag applies to a link between adjacent bag replacements. A cut at a labelled leaf has width at most $`\Delta`$. All other cuts have width at most $`\Delta |D|`$. Hence our five-regular minimum satisfies

```math
n\le 2^{L_3(5(\mathop{\mathrm{tw}}(G)+1))}.
```

## Locating the wall in one region

There are at most four nontrivial four-edge cuts and thirty-two nontrivial five-edge cuts. Their union has at most $`4\cdot4+32\cdot5=176`$ edges. For one such edge, the distance-zero layer around its endpoints has size two. Each endpoint has at most four other neighbors, and each vertex first reached at positive distance has at most four neighbors in the next layer. Its closed radius-$`r`$ neighborhood therefore contains at most $`2(1+4+\cdots+4^r)`$ vertices. Taking the union gives $`|X|\le s_r`$ for $`X=N_r[B]`$. [Original small-cut bounds](UNIFORM-BOUND-ON-ORIGINAL-FIVE-CUTS.md).

If every component of $`G-X`$ had treewidth at most $`f(t)-1`$, join their decomposition trees and insert $`X`$ into every bag. This decomposes $`G`$ with width at most $`s_r+f(t)-1`$. When $`G-X`$ is empty, a single bag $`X`$ suffices. The order bound then gives $`n\le N(r,t)`$. Its contrapositive gives a component of treewidth at least $`f(t)`$, hence a grid minor in that component. No edge in the small-cut union meets this component, so it lies in one of the regions obtained by removing the interface edges.

For a subcubic wall contained in the grid, keep its branch sets and one joining edge for each wall edge. Within each branch set, join the at most three attachment vertices by a tree. Pick their median in the three-attachment case, counting repeated attachments with multiplicity. The paths from that median to the attachments meet only at their common start. With two attachments choose either endpoint as the start, and with one use the attachment itself. These paths and the joining edges give a subdivision in the same component. For example, the square grid of side $`2h+2`$ accommodates the standard elementary wall of height $`h`$.

A wall subdivision can have additional edges incident with its vertices. A reduction that handles those incidences and uses the wall to extend a boundary flow or to reduce the counterexample is still needed. The argument leaves this exclusion and the conjecture open.
